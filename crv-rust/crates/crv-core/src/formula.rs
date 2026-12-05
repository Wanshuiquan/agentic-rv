//! Two-sided Extended MFOLTL formulas, `PastOnly`, `guaranteed_bound_vars`,
//! `EventGuardedAdom`, finite two-sided `horizon`, and `tighten_real_scopes`.
//!
//! Extracted from `crv-lean/CrvBase.lean`, `CrvBlock1/HorizonLocality.lean`, and
//! `CrvBlock3/ScopeTightening.lean`.

use std::collections::BTreeSet;
use vstd::prelude::*;

use crate::interval::{Interval, RightBound};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_le, rat_zero};
use crate::rqc::CmpOp;

/// Variable reference using de Bruijn indices (`0` is innermost bound variable).
pub type VarId = usize;

/// Arithmetic polynomial over real-valued variables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Poly {
    Const(ExactRat),
    Var(VarId),
    Add(Box<Poly>, Box<Poly>),
    Sub(Box<Poly>, Box<Poly>),
    Mul(Box<Poly>, Box<Poly>),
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

    pub fn eval_rat(&self, env: &[ExactRat]) -> ExactRat {
        match self {
            Poly::Const(q) => q.clone(),
            Poly::Var(v) => env.get(*v).cloned().unwrap_or_else(ExactRat::zero),
            Poly::Add(a, b) => a.eval_rat(env).add(&b.eval_rat(env)),
            Poly::Sub(a, b) => a.eval_rat(env).sub(&b.eval_rat(env)),
            Poly::Mul(a, b) => a.eval_rat(env).mul(&b.eval_rat(env)),
        }
    }

    pub fn rename(&self, f: &dyn Fn(VarId) -> VarId) -> Self {
        match self {
            Poly::Const(q) => Poly::Const(q.clone()),
            Poly::Var(v) => Poly::Var(f(*v)),
            Poly::Add(a, b) => Poly::Add(Box::new(a.rename(f)), Box::new(b.rename(f))),
            Poly::Sub(a, b) => Poly::Sub(Box::new(a.rename(f)), Box::new(b.rename(f))),
            Poly::Mul(a, b) => Poly::Mul(Box::new(a.rename(f)), Box::new(b.rename(f))),
        }
    }

    /// Decrement variables > bound_idx if variable `bound_idx` does not appear (`lowerPoly`).
    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        match self {
            Poly::Const(q) => Some(Poly::Const(q.clone())),
            Poly::Var(v) => {
                if *v == bound_idx {
                    None
                } else if *v > bound_idx {
                    Some(Poly::Var(*v - 1))
                } else {
                    Some(Poly::Var(*v))
                }
            }
            Poly::Add(a, b) => Some(Poly::Add(
                Box::new(a.lower_at(bound_idx)?),
                Box::new(b.lower_at(bound_idx)?),
            )),
            Poly::Sub(a, b) => Some(Poly::Sub(
                Box::new(a.lower_at(bound_idx)?),
                Box::new(b.lower_at(bound_idx)?),
            )),
            Poly::Mul(a, b) => Some(Poly::Mul(
                Box::new(a.lower_at(bound_idx)?),
                Box::new(b.lower_at(bound_idx)?),
            )),
        }
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn poly_constant(&self) -> Option<ExactRat> {
        match self {
            Poly::Const(q) => Some(q.clone()),
            Poly::Var(_) => None,
            Poly::Add(a, b) => Some(a.poly_constant()?.add(&b.poly_constant()?)),
            Poly::Sub(a, b) => Some(a.poly_constant()?.sub(&b.poly_constant()?)),
            Poly::Mul(a, b) => Some(a.poly_constant()?.mul(&b.poly_constant()?)),
        }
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

    pub fn eval_rat(&self, env: &[ExactRat]) -> bool {
        self.op.eval_rat(&self.lhs.eval_rat(env), &self.rhs.eval_rat(env))
    }

    pub fn rename(&self, f: &dyn Fn(VarId) -> VarId) -> Self {
        Self {
            op: self.op,
            lhs: self.lhs.rename(f),
            rhs: self.rhs.rename(f),
        }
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
#[derive(Debug, Clone, PartialEq, Eq)]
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

impl CoreFormula {
    /// Syntactic `PastOnly` predicate (`CRV.CoreFormula.PastOnly`).
    pub fn is_past_only(&self) -> bool {
        match self {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => true,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::ExAdom(p)
            | CoreFormula::ExR(p) => p.is_past_only(),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) | CoreFormula::Since(_, p, q) => {
                p.is_past_only() && q.is_past_only()
            }
            CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => false,
        }
    }

    /// Every metric interval satisfies `Interval.WellFormed` (`CRV.wellFormedQ`).
    pub fn all_intervals_well_formed(&self) -> bool {
        match self {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => true,
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                p.all_intervals_well_formed()
            }
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                p.all_intervals_well_formed() && q.all_intervals_well_formed()
            }
            CoreFormula::Prev(i, p)
            | CoreFormula::Once(i, p)
            | CoreFormula::Next(i, p)
            | CoreFormula::Eventually(i, p) => {
                i.is_well_formed() && p.all_intervals_well_formed()
            }
            CoreFormula::Since(i, p, q) | CoreFormula::Until(i, p, q) => {
                i.is_well_formed()
                    && p.all_intervals_well_formed()
                    && q.all_intervals_well_formed()
            }
        }
    }

    /// Inductive set of variables strictly guaranteed to come from trace events (`CRV.guaranteedBoundVars`).
    pub fn guaranteed_bound_vars(&self) -> BTreeSet<VarId> {
        match self {
            CoreFormula::Atom(_) | CoreFormula::Tp(_) | CoreFormula::Neg(_) => BTreeSet::new(),
            CoreFormula::Rel { args, .. } => args.iter().copied().collect(),
            CoreFormula::Conj(p, q) => p
                .guaranteed_bound_vars()
                .union(&q.guaranteed_bound_vars())
                .copied()
                .collect(),
            CoreFormula::Disj(p, q) => p
                .guaranteed_bound_vars()
                .intersection(&q.guaranteed_bound_vars())
                .copied()
                .collect(),
            CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => p.guaranteed_bound_vars(),
            CoreFormula::Since(_, _, q) | CoreFormula::Until(_, _, q) => {
                q.guaranteed_bound_vars()
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => p
                .guaranteed_bound_vars()
                .into_iter()
                .filter_map(|v| v.checked_sub(1))
                .collect(),
        }
    }

    /// Static check that every `ExAdom` binder appears in a guaranteed event relation position (`CRV.EventGuardedAdom`).
    pub fn event_guarded_adom(&self) -> bool {
        match self {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => true,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExR(p) => p.event_guarded_adom(),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                p.event_guarded_adom() && q.event_guarded_adom()
            }
            CoreFormula::ExAdom(p) => {
                p.event_guarded_adom() && p.guaranteed_bound_vars().contains(&0)
            }
        }
    }

    /// Two-sided computable horizon `(Δ⁻, Δ⁺)` (`CRV.horizon`).
    pub fn horizon(&self) -> HorizonPair {
        match self {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => HorizonPair {
                past: Some(ExactRat::zero()),
                future: Some(ExactRat::zero()),
            },
            CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => p.horizon(),
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                let a = p.horizon();
                let b = q.horizon();
                HorizonPair {
                    past: horizon_max(&a.past, &b.past),
                    future: horizon_max(&a.future, &b.future),
                }
            }
            CoreFormula::Prev(i, p) | CoreFormula::Once(i, p) => {
                let h = p.horizon();
                HorizonPair {
                    past: horizon_add(&interval_upper_span(i), &h.past),
                    future: h.future,
                }
            }
            CoreFormula::Since(i, p, q) => {
                let a = p.horizon();
                let b = q.horizon();
                HorizonPair {
                    past: horizon_add(&interval_upper_span(i), &horizon_max(&a.past, &b.past)),
                    future: horizon_max(&a.future, &b.future),
                }
            }
            CoreFormula::Next(i, p) | CoreFormula::Eventually(i, p) => {
                let h = p.horizon();
                HorizonPair {
                    past: h.past,
                    future: horizon_add(&interval_upper_span(i), &h.future),
                }
            }
            CoreFormula::Until(i, p, q) => {
                let a = p.horizon();
                let b = q.horizon();
                HorizonPair {
                    past: horizon_max(&a.past, &b.past),
                    future: horizon_add(
                        &interval_upper_span(i),
                        &horizon_max(&a.future, &b.future),
                    ),
                }
            }
        }
    }

    pub fn rename(&self, f: &dyn Fn(VarId) -> VarId) -> Self {
        match self {
            CoreFormula::Atom(a) => CoreFormula::Atom(a.rename(f)),
            CoreFormula::Rel { rel, args } => CoreFormula::Rel {
                rel: rel.clone(),
                args: args.iter().map(|v| f(*v)).collect(),
            },
            CoreFormula::Tp(v) => CoreFormula::Tp(f(*v)),
            CoreFormula::Neg(p) => CoreFormula::Neg(Box::new(p.rename(f))),
            CoreFormula::Conj(p, q) => {
                CoreFormula::Conj(Box::new(p.rename(f)), Box::new(q.rename(f)))
            }
            CoreFormula::Disj(p, q) => {
                CoreFormula::Disj(Box::new(p.rename(f)), Box::new(q.rename(f)))
            }
            CoreFormula::Prev(i, p) => CoreFormula::Prev(i.clone(), Box::new(p.rename(f))),
            CoreFormula::Once(i, p) => CoreFormula::Once(i.clone(), Box::new(p.rename(f))),
            CoreFormula::Since(i, p, q) => CoreFormula::Since(
                i.clone(),
                Box::new(p.rename(f)),
                Box::new(q.rename(f)),
            ),
            CoreFormula::Next(i, p) => CoreFormula::Next(i.clone(), Box::new(p.rename(f))),
            CoreFormula::Eventually(i, p) => {
                CoreFormula::Eventually(i.clone(), Box::new(p.rename(f)))
            }
            CoreFormula::Until(i, p, q) => CoreFormula::Until(
                i.clone(),
                Box::new(p.rename(f)),
                Box::new(q.rename(f)),
            ),
            CoreFormula::ExAdom(p) => {
                CoreFormula::ExAdom(Box::new(p.rename(&|v| if v == 0 { 0 } else { f(v - 1) + 1 })))
            }
            CoreFormula::ExR(p) => {
                CoreFormula::ExR(Box::new(p.rename(&|v| if v == 0 { 0 } else { f(v - 1) + 1 })))
            }
        }
    }

    fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        match self {
            CoreFormula::Atom(a) => Some(CoreFormula::Atom(a.lower_at(bound_idx)?)),
            CoreFormula::Rel { rel, args } => {
                let mut new_args = Vec::with_capacity(args.len());
                for &v in args {
                    if v == bound_idx {
                        return None;
                    } else if v > bound_idx {
                        new_args.push(v - 1);
                    } else {
                        new_args.push(v);
                    }
                }
                Some(CoreFormula::Rel {
                    rel: rel.clone(),
                    args: new_args,
                })
            }
            CoreFormula::Tp(v) => {
                if *v == bound_idx {
                    None
                } else if *v > bound_idx {
                    Some(CoreFormula::Tp(*v - 1))
                } else {
                    Some(CoreFormula::Tp(*v))
                }
            }
            CoreFormula::Neg(p) => Some(CoreFormula::Neg(Box::new(p.lower_at(bound_idx)?))),
            CoreFormula::Conj(p, q) => Some(CoreFormula::Conj(
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            CoreFormula::Disj(p, q) => Some(CoreFormula::Disj(
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            CoreFormula::Prev(i, p) => {
                Some(CoreFormula::Prev(i.clone(), Box::new(p.lower_at(bound_idx)?)))
            }
            CoreFormula::Once(i, p) => {
                Some(CoreFormula::Once(i.clone(), Box::new(p.lower_at(bound_idx)?)))
            }
            CoreFormula::Since(i, p, q) => Some(CoreFormula::Since(
                i.clone(),
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            CoreFormula::Next(i, p) => {
                Some(CoreFormula::Next(i.clone(), Box::new(p.lower_at(bound_idx)?)))
            }
            CoreFormula::Eventually(i, p) => Some(CoreFormula::Eventually(
                i.clone(),
                Box::new(p.lower_at(bound_idx)?),
            )),
            CoreFormula::Until(i, p, q) => Some(CoreFormula::Until(
                i.clone(),
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            CoreFormula::ExAdom(p) => {
                Some(CoreFormula::ExAdom(Box::new(p.lower_at(bound_idx + 1)?)))
            }
            CoreFormula::ExR(p) => Some(CoreFormula::ExR(Box::new(p.lower_at(bound_idx + 1)?))),
        }
    }

    fn push_real(&self) -> Self {
        match self {
            CoreFormula::Disj(p, q) => CoreFormula::Disj(
                Box::new(p.push_real()),
                Box::new(q.push_real()),
            ),
            CoreFormula::Conj(p, q) => {
                if let Some(p_lower) = p.lower_at(0) {
                    CoreFormula::Conj(Box::new(p_lower), Box::new(q.push_real()))
                } else {
                    CoreFormula::ExR(Box::new(CoreFormula::Conj(p.clone(), q.clone())))
                }
            }
            CoreFormula::Once(i, p) => CoreFormula::Once(i.clone(), Box::new(p.push_real())),
            CoreFormula::Eventually(i, p) => {
                CoreFormula::Eventually(i.clone(), Box::new(p.push_real()))
            }
            CoreFormula::Prev(i, p) => CoreFormula::Prev(i.clone(), Box::new(p.push_real())),
            CoreFormula::Next(i, p) => CoreFormula::Next(i.clone(), Box::new(p.push_real())),
            other => CoreFormula::ExR(Box::new(other.clone())),
        }
    }

    /// Sound real-quantifier scope tightening (`CRV.CoreFormula.tightenRealScopes`).
    pub fn tighten_real_scopes(&self) -> Self {
        match self {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => self.clone(),
            CoreFormula::Neg(p) => CoreFormula::Neg(Box::new(p.tighten_real_scopes())),
            CoreFormula::Conj(p, q) => CoreFormula::Conj(
                Box::new(p.tighten_real_scopes()),
                Box::new(q.tighten_real_scopes()),
            ),
            CoreFormula::Disj(p, q) => CoreFormula::Disj(
                Box::new(p.tighten_real_scopes()),
                Box::new(q.tighten_real_scopes()),
            ),
            CoreFormula::Prev(i, p) => {
                CoreFormula::Prev(i.clone(), Box::new(p.tighten_real_scopes()))
            }
            CoreFormula::Once(i, p) => {
                CoreFormula::Once(i.clone(), Box::new(p.tighten_real_scopes()))
            }
            CoreFormula::Since(i, p, q) => CoreFormula::Since(
                i.clone(),
                Box::new(p.tighten_real_scopes()),
                Box::new(q.tighten_real_scopes()),
            ),
            CoreFormula::Next(i, p) => {
                CoreFormula::Next(i.clone(), Box::new(p.tighten_real_scopes()))
            }
            CoreFormula::Eventually(i, p) => {
                CoreFormula::Eventually(i.clone(), Box::new(p.tighten_real_scopes()))
            }
            CoreFormula::Until(i, p, q) => CoreFormula::Until(
                i.clone(),
                Box::new(p.tighten_real_scopes()),
                Box::new(q.tighten_real_scopes()),
            ),
            CoreFormula::ExAdom(p) => CoreFormula::ExAdom(Box::new(p.tighten_real_scopes())),
            CoreFormula::ExR(p) => p.tighten_real_scopes().push_real(),
        }
    }
}
