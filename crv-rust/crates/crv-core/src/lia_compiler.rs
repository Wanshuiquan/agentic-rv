//! Trace-independent Presburger (`IntFormula`) RQC compiler (`compile_lia`) and
//! window-local evaluator (`eval_lia_plan`), corresponding 1-to-1 to
//! `formalization/crv-lean/CrvBlock5/{LiaSymbolicElim,LiaCompiler}.lean`.

use std::collections::BTreeSet;

use vstd::prelude::*;

use crate::formula::{HorizonPair, VarId, horizon_add, horizon_max, interval_upper_span};
use crate::int_num::{ExactInt, lcm_checked_usize};
use crate::interval::Interval;
use crate::lia_rqc::{
    BoolLIA, CongrIntAtom1D, LiaRqcTierUsed, LinearIntAtom1D, cmp_eval_int, tiered_lia_decide_1,
};
use crate::num::ExactRat;
use crate::rqc::CmpOp;

/// Integer arithmetic polynomial over integer-valued variables (`CRV.IntPoly`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntPoly {
    Const(ExactInt),
    Var(VarId),
    Add(Box<IntPoly>, Box<IntPoly>),
    Sub(Box<IntPoly>, Box<IntPoly>),
    Mul(Box<IntPoly>, Box<IntPoly>),
}

impl IntPoly {
    pub fn constant(v: ExactInt) -> Self {
        IntPoly::Const(v)
    }

    pub fn var(v: VarId) -> Self {
        IntPoly::Var(v)
    }

    pub fn add(self, rhs: Self) -> Self {
        IntPoly::Add(Box::new(self), Box::new(rhs))
    }

    pub fn sub(self, rhs: Self) -> Self {
        IntPoly::Sub(Box::new(self), Box::new(rhs))
    }

    pub fn mul(self, rhs: Self) -> Self {
        IntPoly::Mul(Box::new(self), Box::new(rhs))
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> ExactInt {
        match self {
            IntPoly::Const(c) => c.clone(),
            IntPoly::Var(v) => env.get(*v).cloned().unwrap_or_else(ExactInt::zero),
            IntPoly::Add(a, b) => a.eval_int(env).add(&b.eval_int(env)),
            IntPoly::Sub(a, b) => a.eval_int(env).sub(&b.eval_int(env)),
            IntPoly::Mul(a, b) => a.eval_int(env).mul(&b.eval_int(env)),
        }
    }

    pub fn rename(&self, f: &dyn Fn(VarId) -> VarId) -> Self {
        match self {
            IntPoly::Const(c) => IntPoly::Const(c.clone()),
            IntPoly::Var(v) => IntPoly::Var(f(*v)),
            IntPoly::Add(a, b) => IntPoly::Add(Box::new(a.rename(f)), Box::new(b.rename(f))),
            IntPoly::Sub(a, b) => IntPoly::Sub(Box::new(a.rename(f)), Box::new(b.rename(f))),
            IntPoly::Mul(a, b) => IntPoly::Mul(Box::new(a.rename(f)), Box::new(b.rename(f))),
        }
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        match self {
            IntPoly::Const(c) => Some(IntPoly::Const(c.clone())),
            IntPoly::Var(v) => {
                if *v == bound_idx {
                    None
                } else if *v > bound_idx {
                    Some(IntPoly::Var(*v - 1))
                } else {
                    Some(IntPoly::Var(*v))
                }
            }
            IntPoly::Add(a, b) => Some(IntPoly::Add(
                Box::new(a.lower_at(bound_idx)?),
                Box::new(b.lower_at(bound_idx)?),
            )),
            IntPoly::Sub(a, b) => Some(IntPoly::Sub(
                Box::new(a.lower_at(bound_idx)?),
                Box::new(b.lower_at(bound_idx)?),
            )),
            IntPoly::Mul(a, b) => Some(IntPoly::Mul(
                Box::new(a.lower_at(bound_idx)?),
                Box::new(b.lower_at(bound_idx)?),
            )),
        }
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn poly_constant(&self) -> Option<ExactInt> {
        match self {
            IntPoly::Const(c) => Some(c.clone()),
            IntPoly::Var(_) => None,
            IntPoly::Add(a, b) => Some(a.poly_constant()?.add(&b.poly_constant()?)),
            IntPoly::Sub(a, b) => Some(a.poly_constant()?.sub(&b.poly_constant()?)),
            IntPoly::Mul(a, b) => Some(a.poly_constant()?.mul(&b.poly_constant()?)),
        }
    }
}

/// Integer comparison or modulo-congruence atom over `IntPoly` (`CRV.IntArithAtom`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntArithAtom {
    Cmp {
        op: CmpOp,
        lhs: IntPoly,
        rhs: IntPoly,
    },
    Congr {
        expr: IntPoly,
        modulus: usize,
        rem: ExactInt,
    },
}

impl IntArithAtom {
    pub fn cmp(op: CmpOp, lhs: IntPoly, rhs: IntPoly) -> Self {
        IntArithAtom::Cmp { op, lhs, rhs }
    }

    pub fn congr(expr: IntPoly, modulus: usize, rem: ExactInt) -> Self {
        IntArithAtom::Congr { expr, modulus, rem }
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> Option<bool> {
        match self {
            IntArithAtom::Cmp { op, lhs, rhs } => {
                Some(cmp_eval_int(*op, &lhs.eval_int(env), &rhs.eval_int(env)))
            }
            IntArithAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return None;
                }
                let m = ExactInt::from_usize(*modulus);
                let (_, r1) = expr.eval_int(env).div_rem_euclid_pos(&m);
                let (_, r2) = rem.div_rem_euclid_pos(&m);
                Some(r1.eq_int(&r2))
            }
        }
    }

    pub fn rename(&self, f: &dyn Fn(VarId) -> VarId) -> Self {
        match self {
            IntArithAtom::Cmp { op, lhs, rhs } => IntArithAtom::Cmp {
                op: *op,
                lhs: lhs.rename(f),
                rhs: rhs.rename(f),
            },
            IntArithAtom::Congr { expr, modulus, rem } => IntArithAtom::Congr {
                expr: expr.rename(f),
                modulus: *modulus,
                rem: rem.clone(),
            },
        }
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        match self {
            IntArithAtom::Cmp { op, lhs, rhs } => Some(IntArithAtom::Cmp {
                op: *op,
                lhs: lhs.lower_at(bound_idx)?,
                rhs: rhs.lower_at(bound_idx)?,
            }),
            IntArithAtom::Congr { expr, modulus, rem } => Some(IntArithAtom::Congr {
                expr: expr.lower_at(bound_idx)?,
                modulus: *modulus,
                rem: rem.clone(),
            }),
        }
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }
}

/// Integer snapshot at one timepoint (`IntIndexedTrace` row store).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct IntSnapshot {
    pub relations: Vec<(String, Vec<Vec<ExactInt>>)>,
}

impl IntSnapshot {
    pub fn new() -> Self {
        Self {
            relations: Vec::new(),
        }
    }

    pub fn insert(&mut self, rel: impl Into<String>, tuples: Vec<Vec<ExactInt>>) {
        let name = rel.into();
        for (existing, slot) in &mut self.relations {
            if *existing == name {
                *slot = tuples;
                return;
            }
        }
        self.relations.push((name, tuples));
    }

    pub fn tuples_for(&self, rel: &str) -> &[Vec<ExactInt>] {
        for (name, tuples) in &self.relations {
            if name == rel {
                return tuples.as_slice();
            }
        }
        &[]
    }

    pub fn holds(&self, rel: &str, tuple: &[ExactInt]) -> bool {
        self.tuples_for(rel).iter().any(|candidate| {
            candidate.len() == tuple.len()
                && candidate
                    .iter()
                    .zip(tuple.iter())
                    .all(|(a, b)| a.eq_int(b))
        })
    }

    pub fn active_domain_values(&self) -> Vec<ExactInt> {
        let mut out = Vec::new();
        for (_, tuples) in &self.relations {
            for t in tuples {
                for v in t {
                    if !out.iter().any(|existing: &ExactInt| existing.eq_int(v)) {
                        out.push(v.clone());
                    }
                }
            }
        }
        out
    }
}

/// Finite monotone-timestamp trace with exact integer data tuples (`CRV.IntIndexedTrace`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntIndexedTrace {
    pub ts: Vec<ExactRat>,
    pub snapshots: Vec<IntSnapshot>,
    pub base_idx: usize,
}

impl IntIndexedTrace {
    pub fn try_new(ts: Vec<ExactRat>, snapshots: Vec<IntSnapshot>, base_idx: usize) -> Option<Self> {
        if ts.is_empty() || ts.len() != snapshots.len() {
            return None;
        }
        if base_idx.checked_add(ts.len()).is_none() {
            return None;
        }
        for i in 1..ts.len() {
            if ts[i] < ts[i - 1] {
                return None;
            }
        }
        Some(Self {
            ts,
            snapshots,
            base_idx,
        })
    }

    pub fn len(&self) -> usize {
        self.ts.len()
    }

    pub fn global_idx(&self, local_idx: usize) -> usize {
        self.base_idx + local_idx
    }

    pub fn slice_trace(&self, anchor: usize, dm: &ExactRat, dp: &ExactRat) -> (Self, usize) {
        let anchor_t = &self.ts[anchor];
        let min_t = anchor_t.sub(dm);
        let max_t = anchor_t.add(dp);

        let mut lo = anchor;
        while lo > 0 && min_t.le_rat(&self.ts[lo - 1]) {
            lo -= 1;
        }
        let mut hi = anchor;
        while hi + 1 < self.ts.len() && self.ts[hi + 1].le_rat(&max_t) {
            hi += 1;
        }
        (
            Self {
                ts: self.ts[lo..=hi].to_vec(),
                snapshots: self.snapshots[lo..=hi].to_vec(),
                base_idx: self.base_idx + lo,
            },
            anchor - lo,
        )
    }

    pub fn active_domain_values(&self) -> Vec<ExactInt> {
        let mut out = Vec::new();
        for snap in &self.snapshots {
            for v in snap.active_domain_values() {
                if !out.iter().any(|existing: &ExactInt| existing.eq_int(&v)) {
                    out.push(v);
                }
            }
        }
        out
    }
}

/// Two-sided Extended Integer MFOLTL formula matching `CRV.IntFormula`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntFormula {
    Atom(IntArithAtom),
    Rel { rel: String, args: Vec<VarId> },
    Tp(VarId),
    Neg(Box<IntFormula>),
    Conj(Box<IntFormula>, Box<IntFormula>),
    Disj(Box<IntFormula>, Box<IntFormula>),
    Prev(Interval, Box<IntFormula>),
    Once(Interval, Box<IntFormula>),
    Since(Interval, Box<IntFormula>, Box<IntFormula>),
    Next(Interval, Box<IntFormula>),
    Eventually(Interval, Box<IntFormula>),
    Until(Interval, Box<IntFormula>, Box<IntFormula>),
    ExAdom(Box<IntFormula>),
    ExZ(Box<IntFormula>),
}

impl IntFormula {
    pub fn is_past_only(&self) -> bool {
        match self {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => p.is_past_only(),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) | IntFormula::Since(_, p, q) => {
                p.is_past_only() && q.is_past_only()
            }
            IntFormula::Next(_, _) | IntFormula::Eventually(_, _) | IntFormula::Until(_, _, _) => {
                false
            }
        }
    }

    pub fn all_intervals_well_formed(&self) -> bool {
        match self {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
            IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                p.all_intervals_well_formed()
            }
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                p.all_intervals_well_formed() && q.all_intervals_well_formed()
            }
            IntFormula::Prev(i, p)
            | IntFormula::Once(i, p)
            | IntFormula::Next(i, p)
            | IntFormula::Eventually(i, p) => i.is_well_formed() && p.all_intervals_well_formed(),
            IntFormula::Since(i, p, q) | IntFormula::Until(i, p, q) => {
                i.is_well_formed()
                    && p.all_intervals_well_formed()
                    && q.all_intervals_well_formed()
            }
        }
    }

    pub fn all_moduli_valid(&self) -> bool {
        match self {
            IntFormula::Atom(IntArithAtom::Congr { modulus, .. }) => *modulus > 0,
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => p.all_moduli_valid(),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => p.all_moduli_valid() && q.all_moduli_valid(),
        }
    }

    pub fn guaranteed_bound_vars(&self) -> BTreeSet<VarId> {
        match self {
            IntFormula::Atom(_) | IntFormula::Tp(_) | IntFormula::Neg(_) => BTreeSet::new(),
            IntFormula::Rel { args, .. } => args.iter().copied().collect(),
            IntFormula::Conj(p, q) => {
                let mut set = p.guaranteed_bound_vars();
                set.extend(q.guaranteed_bound_vars());
                set
            }
            IntFormula::Disj(p, q) => {
                let left = p.guaranteed_bound_vars();
                let right = q.guaranteed_bound_vars();
                left.intersection(&right).copied().collect()
            }
            IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => p.guaranteed_bound_vars(),
            IntFormula::Since(_, _, q) | IntFormula::Until(_, _, q) => q.guaranteed_bound_vars(),
            IntFormula::ExAdom(p) | IntFormula::ExZ(p) => p
                .guaranteed_bound_vars()
                .into_iter()
                .filter_map(|v| if v == 0 { None } else { Some(v - 1) })
                .collect(),
        }
    }

    pub fn event_guarded_adom(&self) -> bool {
        match self {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExZ(p) => p.event_guarded_adom(),
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => p.event_guarded_adom() && q.event_guarded_adom(),
            IntFormula::ExAdom(p) => {
                p.event_guarded_adom() && p.guaranteed_bound_vars().contains(&0)
            }
        }
    }

    pub fn horizon(&self) -> HorizonPair {
        let zero = Some(ExactRat::zero());
        match self {
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => HorizonPair {
                past: zero.clone(),
                future: zero,
            },
            IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => p.horizon(),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                let hp = p.horizon();
                let hq = q.horizon();
                HorizonPair {
                    past: horizon_max(&hp.past, &hq.past),
                    future: horizon_max(&hp.future, &hq.future),
                }
            }
            IntFormula::Prev(i, p) | IntFormula::Once(i, p) => {
                let hp = p.horizon();
                let u = interval_upper_span(i);
                HorizonPair {
                    past: horizon_add(&u, &hp.past),
                    future: hp.future,
                }
            }
            IntFormula::Since(i, p, q) => {
                let hp = p.horizon();
                let hq = q.horizon();
                let u = interval_upper_span(i);
                HorizonPair {
                    past: horizon_add(&u, &horizon_max(&hp.past, &hq.past)),
                    future: horizon_max(&hp.future, &hq.future),
                }
            }
            IntFormula::Next(i, p) | IntFormula::Eventually(i, p) => {
                let hp = p.horizon();
                let u = interval_upper_span(i);
                HorizonPair {
                    past: hp.past,
                    future: horizon_add(&u, &hp.future),
                }
            }
            IntFormula::Until(i, p, q) => {
                let hp = p.horizon();
                let hq = q.horizon();
                let u = interval_upper_span(i);
                HorizonPair {
                    past: horizon_max(&hp.past, &hq.past),
                    future: horizon_add(&u, &horizon_max(&hp.future, &hq.future)),
                }
            }
        }
    }

    pub fn rename(&self, f: &dyn Fn(VarId) -> VarId) -> Self {
        match self {
            IntFormula::Atom(a) => IntFormula::Atom(a.rename(f)),
            IntFormula::Rel { rel, args } => IntFormula::Rel {
                rel: rel.clone(),
                args: args.iter().map(|v| f(*v)).collect(),
            },
            IntFormula::Tp(v) => IntFormula::Tp(f(*v)),
            IntFormula::Neg(p) => IntFormula::Neg(Box::new(p.rename(f))),
            IntFormula::Conj(p, q) => {
                IntFormula::Conj(Box::new(p.rename(f)), Box::new(q.rename(f)))
            }
            IntFormula::Disj(p, q) => {
                IntFormula::Disj(Box::new(p.rename(f)), Box::new(q.rename(f)))
            }
            IntFormula::Prev(i, p) => IntFormula::Prev(i.clone(), Box::new(p.rename(f))),
            IntFormula::Once(i, p) => IntFormula::Once(i.clone(), Box::new(p.rename(f))),
            IntFormula::Since(i, p, q) => {
                IntFormula::Since(i.clone(), Box::new(p.rename(f)), Box::new(q.rename(f)))
            }
            IntFormula::Next(i, p) => IntFormula::Next(i.clone(), Box::new(p.rename(f))),
            IntFormula::Eventually(i, p) => {
                IntFormula::Eventually(i.clone(), Box::new(p.rename(f)))
            }
            IntFormula::Until(i, p, q) => {
                IntFormula::Until(i.clone(), Box::new(p.rename(f)), Box::new(q.rename(f)))
            }
            IntFormula::ExAdom(p) => IntFormula::ExAdom(Box::new(p.rename(&|v| {
                if v == 0 { 0 } else { f(v - 1) + 1 }
            }))),
            IntFormula::ExZ(p) => IntFormula::ExZ(Box::new(p.rename(&|v| {
                if v == 0 { 0 } else { f(v - 1) + 1 }
            }))),
        }
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        match self {
            IntFormula::Atom(a) => Some(IntFormula::Atom(a.lower_at(bound_idx)?)),
            IntFormula::Rel { rel, args } => {
                let mut lowered = Vec::with_capacity(args.len());
                for &v in args {
                    if v == bound_idx {
                        return None;
                    } else if v > bound_idx {
                        lowered.push(v - 1);
                    } else {
                        lowered.push(v);
                    }
                }
                Some(IntFormula::Rel {
                    rel: rel.clone(),
                    args: lowered,
                })
            }
            IntFormula::Tp(v) => {
                if *v == bound_idx {
                    None
                } else if *v > bound_idx {
                    Some(IntFormula::Tp(*v - 1))
                } else {
                    Some(IntFormula::Tp(*v))
                }
            }
            IntFormula::Neg(p) => Some(IntFormula::Neg(Box::new(p.lower_at(bound_idx)?))),
            IntFormula::Conj(p, q) => Some(IntFormula::Conj(
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            IntFormula::Disj(p, q) => Some(IntFormula::Disj(
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            IntFormula::Prev(i, p) => {
                Some(IntFormula::Prev(i.clone(), Box::new(p.lower_at(bound_idx)?)))
            }
            IntFormula::Once(i, p) => {
                Some(IntFormula::Once(i.clone(), Box::new(p.lower_at(bound_idx)?)))
            }
            IntFormula::Since(i, p, q) => Some(IntFormula::Since(
                i.clone(),
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            IntFormula::Next(i, p) => {
                Some(IntFormula::Next(i.clone(), Box::new(p.lower_at(bound_idx)?)))
            }
            IntFormula::Eventually(i, p) => Some(IntFormula::Eventually(
                i.clone(),
                Box::new(p.lower_at(bound_idx)?),
            )),
            IntFormula::Until(i, p, q) => Some(IntFormula::Until(
                i.clone(),
                Box::new(p.lower_at(bound_idx)?),
                Box::new(q.lower_at(bound_idx)?),
            )),
            IntFormula::ExAdom(p) => Some(IntFormula::ExAdom(Box::new(p.lower_at(bound_idx + 1)?))),
            IntFormula::ExZ(p) => Some(IntFormula::ExZ(Box::new(p.lower_at(bound_idx + 1)?))),
        }
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn push_int_exists(inner: &IntFormula) -> IntFormula {
        match inner {
            IntFormula::Disj(p, q) => IntFormula::Disj(
                Box::new(Self::push_int_exists(p)),
                Box::new(Self::push_int_exists(q)),
            ),
            IntFormula::Conj(p, q) => {
                if let Some(p_low) = p.lower_zero() {
                    IntFormula::Conj(Box::new(p_low), Box::new(Self::push_int_exists(q)))
                } else {
                    IntFormula::ExZ(Box::new(inner.clone()))
                }
            }
            IntFormula::Once(i, p) => {
                IntFormula::Once(i.clone(), Box::new(Self::push_int_exists(p)))
            }
            IntFormula::Eventually(i, p) => {
                IntFormula::Eventually(i.clone(), Box::new(Self::push_int_exists(p)))
            }
            IntFormula::Prev(i, p) => {
                IntFormula::Prev(i.clone(), Box::new(Self::push_int_exists(p)))
            }
            IntFormula::Next(i, p) => {
                IntFormula::Next(i.clone(), Box::new(Self::push_int_exists(p)))
            }
            _ => IntFormula::ExZ(Box::new(inner.clone())),
        }
    }

    pub fn tighten_int_scopes(&self) -> Self {
        match self {
            IntFormula::Atom(a) => IntFormula::Atom(a.clone()),
            IntFormula::Rel { rel, args } => IntFormula::Rel {
                rel: rel.clone(),
                args: args.clone(),
            },
            IntFormula::Tp(v) => IntFormula::Tp(*v),
            IntFormula::Neg(p) => IntFormula::Neg(Box::new(p.tighten_int_scopes())),
            IntFormula::Conj(p, q) => IntFormula::Conj(
                Box::new(p.tighten_int_scopes()),
                Box::new(q.tighten_int_scopes()),
            ),
            IntFormula::Disj(p, q) => IntFormula::Disj(
                Box::new(p.tighten_int_scopes()),
                Box::new(q.tighten_int_scopes()),
            ),
            IntFormula::Prev(i, p) => {
                IntFormula::Prev(i.clone(), Box::new(p.tighten_int_scopes()))
            }
            IntFormula::Once(i, p) => {
                IntFormula::Once(i.clone(), Box::new(p.tighten_int_scopes()))
            }
            IntFormula::Since(i, p, q) => IntFormula::Since(
                i.clone(),
                Box::new(p.tighten_int_scopes()),
                Box::new(q.tighten_int_scopes()),
            ),
            IntFormula::Next(i, p) => {
                IntFormula::Next(i.clone(), Box::new(p.tighten_int_scopes()))
            }
            IntFormula::Eventually(i, p) => {
                IntFormula::Eventually(i.clone(), Box::new(p.tighten_int_scopes()))
            }
            IntFormula::Until(i, p, q) => IntFormula::Until(
                i.clone(),
                Box::new(p.tighten_int_scopes()),
                Box::new(q.tighten_int_scopes()),
            ),
            IntFormula::ExAdom(p) => IntFormula::ExAdom(Box::new(p.tighten_int_scopes())),
            IntFormula::ExZ(p) => Self::push_int_exists(&p.tighten_int_scopes()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstIntAffineExpr {
    Const(ExactInt),
    Var(VarId),
    Add(Box<ConstIntAffineExpr>, Box<ConstIntAffineExpr>),
    Sub(Box<ConstIntAffineExpr>, Box<ConstIntAffineExpr>),
    Smul(ExactInt, Box<ConstIntAffineExpr>),
}

impl ConstIntAffineExpr {
    pub fn from_int_poly(p: &IntPoly) -> Option<Self> {
        match p {
            IntPoly::Const(c) => Some(ConstIntAffineExpr::Const(c.clone())),
            IntPoly::Var(v) => Some(ConstIntAffineExpr::Var(*v)),
            IntPoly::Add(a, b) => Some(ConstIntAffineExpr::Add(
                Box::new(Self::from_int_poly(a)?),
                Box::new(Self::from_int_poly(b)?),
            )),
            IntPoly::Sub(a, b) => Some(ConstIntAffineExpr::Sub(
                Box::new(Self::from_int_poly(a)?),
                Box::new(Self::from_int_poly(b)?),
            )),
            IntPoly::Mul(a, b) => {
                if let Some(c) = a.poly_constant() {
                    Some(ConstIntAffineExpr::Smul(c, Box::new(Self::from_int_poly(b)?)))
                } else if let Some(c) = b.poly_constant() {
                    Some(ConstIntAffineExpr::Smul(c, Box::new(Self::from_int_poly(a)?)))
                } else {
                    None
                }
            }
        }
    }

    fn add_s(a: Self, b: Self) -> Self {
        match (a, b) {
            (ConstIntAffineExpr::Const(x), ConstIntAffineExpr::Const(y)) => {
                ConstIntAffineExpr::Const(x.add(&y))
            }
            (ConstIntAffineExpr::Const(x), e) if x.is_zero() => e,
            (e, ConstIntAffineExpr::Const(y)) if y.is_zero() => e,
            (a, b) => ConstIntAffineExpr::Add(Box::new(a), Box::new(b)),
        }
    }

    fn sub_s(a: Self, b: Self) -> Self {
        match (a, b) {
            (ConstIntAffineExpr::Const(x), ConstIntAffineExpr::Const(y)) => {
                ConstIntAffineExpr::Const(x.sub(&y))
            }
            (e, ConstIntAffineExpr::Const(y)) if y.is_zero() => e,
            (ConstIntAffineExpr::Const(x), b) if x.is_zero() => {
                Self::smul_s(ExactInt::from_i64(-1), b)
            }
            (a, b) => ConstIntAffineExpr::Sub(Box::new(a), Box::new(b)),
        }
    }

    fn smul_s(c: ExactInt, a: Self) -> Self {
        if c.is_zero() {
            return ConstIntAffineExpr::Const(ExactInt::zero());
        }
        if c.eq_int(&ExactInt::one()) {
            return a;
        }
        match a {
            ConstIntAffineExpr::Const(x) => ConstIntAffineExpr::Const(c.mul(&x)),
            ConstIntAffineExpr::Smul(d, inner) => Self::smul_s(c.mul(&d), *inner),
            other => ConstIntAffineExpr::Smul(c, Box::new(other)),
        }
    }

    pub fn try_eval_const(&self) -> Option<ExactInt> {
        match self {
            ConstIntAffineExpr::Const(c) => Some(c.clone()),
            ConstIntAffineExpr::Var(_) => None,
            ConstIntAffineExpr::Add(a, b) => Some(a.try_eval_const()?.add(&b.try_eval_const()?)),
            ConstIntAffineExpr::Sub(a, b) => Some(a.try_eval_const()?.sub(&b.try_eval_const()?)),
            ConstIntAffineExpr::Smul(c, a) => {
                if c.is_zero() {
                    Some(ExactInt::zero())
                } else {
                    Some(c.mul(&a.try_eval_const()?))
                }
            }
        }
    }

    fn has_var0(&self) -> bool {
        match self {
            ConstIntAffineExpr::Const(_) => false,
            ConstIntAffineExpr::Var(v) => *v == 0,
            ConstIntAffineExpr::Add(a, b) | ConstIntAffineExpr::Sub(a, b) => {
                a.has_var0() || b.has_var0()
            }
            ConstIntAffineExpr::Smul(c, a) => !c.is_zero() && a.has_var0(),
        }
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> ExactInt {
        match self {
            ConstIntAffineExpr::Const(c) => c.clone(),
            ConstIntAffineExpr::Var(v) => env.get(*v).cloned().unwrap_or_else(ExactInt::zero),
            ConstIntAffineExpr::Add(a, b) => a.eval_int(env).add(&b.eval_int(env)),
            ConstIntAffineExpr::Sub(a, b) => a.eval_int(env).sub(&b.eval_int(env)),
            ConstIntAffineExpr::Smul(c, a) => c.mul(&a.eval_int(env)),
        }
    }

    pub fn subst_zero(&self, z: &ConstIntAffineExpr) -> Self {
        match self {
            ConstIntAffineExpr::Const(c) => ConstIntAffineExpr::Const(c.clone()),
            ConstIntAffineExpr::Var(0) => z.clone(),
            ConstIntAffineExpr::Var(k) => ConstIntAffineExpr::Var(*k - 1),
            ConstIntAffineExpr::Add(a, b) => Self::add_s(a.subst_zero(z), b.subst_zero(z)),
            ConstIntAffineExpr::Sub(a, b) => Self::sub_s(a.subst_zero(z), b.subst_zero(z)),
            ConstIntAffineExpr::Smul(c, a) => Self::smul_s(c.clone(), a.subst_zero(z)),
        }
    }

    pub fn split_zero(&self) -> (ExactInt, ConstIntAffineExpr) {
        match self {
            ConstIntAffineExpr::Const(c) => {
                (ExactInt::zero(), ConstIntAffineExpr::Const(c.clone()))
            }
            ConstIntAffineExpr::Var(0) => {
                (ExactInt::one(), ConstIntAffineExpr::Const(ExactInt::zero()))
            }
            ConstIntAffineExpr::Var(k) => (ExactInt::zero(), ConstIntAffineExpr::Var(*k - 1)),
            ConstIntAffineExpr::Add(a, b) => {
                let (ca, ra) = a.split_zero();
                let (cb, rb) = b.split_zero();
                (ca.add(&cb), Self::add_s(ra, rb))
            }
            ConstIntAffineExpr::Sub(a, b) => {
                let (ca, ra) = a.split_zero();
                let (cb, rb) = b.split_zero();
                (ca.sub(&cb), Self::sub_s(ra, rb))
            }
            ConstIntAffineExpr::Smul(c, a) => {
                let (ca, r) = a.split_zero();
                (c.mul(&ca), Self::smul_s(c.clone(), r))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstIntAtom {
    Cmp {
        op: CmpOp,
        lhs: ConstIntAffineExpr,
        rhs: ConstIntAffineExpr,
    },
    Congr {
        expr: ConstIntAffineExpr,
        modulus: usize,
        rem: ExactInt,
    },
}

impl ConstIntAtom {
    pub fn from_int_atom(a: &IntArithAtom) -> Result<Option<Self>, LiaCompileError> {
        match a {
            IntArithAtom::Cmp { op, lhs, rhs } => {
                let Some(l) = ConstIntAffineExpr::from_int_poly(lhs) else {
                    return Ok(None);
                };
                let Some(r) = ConstIntAffineExpr::from_int_poly(rhs) else {
                    return Ok(None);
                };
                Ok(Some(ConstIntAtom::Cmp {
                    op: *op,
                    lhs: l,
                    rhs: r,
                }))
            }
            IntArithAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return Err(LiaCompileError::InvalidModulus);
                }
                let Some(e) = ConstIntAffineExpr::from_int_poly(expr) else {
                    return Ok(None);
                };
                Ok(Some(ConstIntAtom::Congr {
                    expr: e,
                    modulus: *modulus,
                    rem: rem.clone(),
                }))
            }
        }
    }

    pub fn try_eval_const(&self) -> Option<bool> {
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                Some(cmp_eval_int(*op, &lhs.try_eval_const()?, &rhs.try_eval_const()?))
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return None;
                }
                let v = expr.try_eval_const()?;
                let m = ExactInt::from_usize(*modulus);
                let (_, r1) = v.div_rem_euclid_pos(&m);
                let (_, r2) = rem.div_rem_euclid_pos(&m);
                Some(r1.eq_int(&r2))
            }
        }
    }

    fn has_var0(&self) -> bool {
        match self {
            ConstIntAtom::Cmp { lhs, rhs, .. } => lhs.has_var0() || rhs.has_var0(),
            ConstIntAtom::Congr { expr, .. } => expr.has_var0(),
        }
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> bool {
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                cmp_eval_int(*op, &lhs.eval_int(env), &rhs.eval_int(env))
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let m = ExactInt::from_usize(*modulus);
                let (_, r1) = expr.eval_int(env).div_rem_euclid_pos(&m);
                let (_, r2) = rem.div_rem_euclid_pos(&m);
                r1.eq_int(&r2)
            }
        }
    }

    pub fn subst_zero(&self, z: &ConstIntAffineExpr) -> Self {
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => ConstIntAtom::Cmp {
                op: *op,
                lhs: lhs.subst_zero(z),
                rhs: rhs.subst_zero(z),
            },
            ConstIntAtom::Congr { expr, modulus, rem } => ConstIntAtom::Congr {
                expr: expr.subst_zero(z),
                modulus: *modulus,
                rem: rem.clone(),
            },
        }
    }

    pub fn linearize(&self, env: &[ExactInt]) -> BoolLIA {
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let (la, lb) = lhs.split_zero();
                let (ra, rb) = rhs.split_zero();
                BoolLIA::Cmp(LinearIntAtom1D {
                    a: la.sub(&ra),
                    b: rb.eval_int(env).sub(&lb.eval_int(env)),
                    op: *op,
                })
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let (ea, eb) = expr.split_zero();
                BoolLIA::Congr(CongrIntAtom1D {
                    a: ea,
                    b: eb.eval_int(env),
                    modulus: *modulus,
                    rem: rem.clone(),
                })
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QFIntFormula {
    Atom(ConstIntAtom),
    Neg(Box<QFIntFormula>),
    Conj(Box<QFIntFormula>, Box<QFIntFormula>),
    Disj(Box<QFIntFormula>, Box<QFIntFormula>),
}

#[derive(Debug, Clone)]
enum UnitIntAtom {
    UnitCmp {
        op: CmpOp,
        g: ConstIntAffineExpr,
    },
    FreeCmp {
        op: CmpOp,
        g: ConstIntAffineExpr,
    },
    UnitCongr {
        g: ConstIntAffineExpr,
        m: usize,
        rem: ExactInt,
    },
    FreeCongr {
        g: ConstIntAffineExpr,
        m: usize,
        rem: ExactInt,
    },
}

#[derive(Debug, Clone)]
enum UnitIntFormula {
    Atom(UnitIntAtom),
    Neg(Box<UnitIntFormula>),
    Conj(Box<UnitIntFormula>, Box<UnitIntFormula>),
    Disj(Box<UnitIntFormula>, Box<UnitIntFormula>),
}

fn rev_cmp_op(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

impl UnitIntAtom {
    fn subst(&self, t: &ConstIntAffineExpr) -> ConstIntAtom {
        let zero = ConstIntAffineExpr::Const(ExactInt::zero());
        match self {
            UnitIntAtom::UnitCmp { op, g } => ConstIntAtom::Cmp {
                op: *op,
                lhs: ConstIntAffineExpr::add_s(t.clone(), g.clone()),
                rhs: zero,
            },
            UnitIntAtom::FreeCmp { op, g } => ConstIntAtom::Cmp {
                op: *op,
                lhs: g.clone(),
                rhs: zero,
            },
            UnitIntAtom::UnitCongr { g, m, rem } => ConstIntAtom::Congr {
                expr: ConstIntAffineExpr::add_s(t.clone(), g.clone()),
                modulus: *m,
                rem: rem.clone(),
            },
            UnitIntAtom::FreeCongr { g, m, rem } => ConstIntAtom::Congr {
                expr: g.clone(),
                modulus: *m,
                rem: rem.clone(),
            },
        }
    }

    fn scale(lcm_coeff: usize, a: &ConstIntAtom) -> Result<Self, LiaCompileError> {
        let lcm_ex = ExactInt::from_usize(lcm_coeff);
        match a {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let (la, lb) = lhs.split_zero();
                let (ra, rb) = rhs.split_zero();
                let c = la.sub(&ra);
                let rest = ConstIntAffineExpr::sub_s(lb, rb);
                if c.is_zero() {
                    Ok(UnitIntAtom::FreeCmp { op: *op, g: rest })
                } else if c.is_positive() {
                    let (q, _) = lcm_ex.div_rem_euclid_pos(&c);
                    Ok(UnitIntAtom::UnitCmp {
                        op: *op,
                        g: ConstIntAffineExpr::smul_s(q, rest),
                    })
                } else {
                    let abs_c = c.neg();
                    let (q, _) = lcm_ex.div_rem_euclid_pos(&abs_c);
                    Ok(UnitIntAtom::UnitCmp {
                        op: rev_cmp_op(*op),
                        g: ConstIntAffineExpr::smul_s(q.neg(), rest),
                    })
                }
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let (c, rest) = expr.split_zero();
                if c.is_zero() {
                    Ok(UnitIntAtom::FreeCongr {
                        g: rest,
                        m: *modulus,
                        rem: rem.clone(),
                    })
                } else if c.is_positive() {
                    let (q_ex, _) = lcm_ex.div_rem_euclid_pos(&c);
                    let q = q_ex
                        .try_to_usize()
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    let scaled_m = q
                        .checked_mul(*modulus)
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    Ok(UnitIntAtom::UnitCongr {
                        g: ConstIntAffineExpr::smul_s(q_ex.clone(), rest),
                        m: scaled_m,
                        rem: q_ex.mul(rem),
                    })
                } else {
                    let abs_c = c.neg();
                    let (q_ex, _) = lcm_ex.div_rem_euclid_pos(&abs_c);
                    let q = q_ex
                        .try_to_usize()
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    let scaled_m = q
                        .checked_mul(*modulus)
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    let neg_q = q_ex.neg();
                    Ok(UnitIntAtom::UnitCongr {
                        g: ConstIntAffineExpr::smul_s(neg_q.clone(), rest),
                        m: scaled_m,
                        rem: neg_q.mul(rem),
                    })
                }
            }
        }
    }
}

impl UnitIntFormula {
    fn scale_formula(lcm_coeff: usize, f: &QFIntFormula) -> Result<Self, LiaCompileError> {
        match f {
            QFIntFormula::Atom(a) => Ok(UnitIntFormula::Atom(UnitIntAtom::scale(lcm_coeff, a)?)),
            QFIntFormula::Neg(p) => Ok(UnitIntFormula::Neg(Box::new(Self::scale_formula(
                lcm_coeff, p,
            )?))),
            QFIntFormula::Conj(p, q) => Ok(UnitIntFormula::Conj(
                Box::new(Self::scale_formula(lcm_coeff, p)?),
                Box::new(Self::scale_formula(lcm_coeff, q)?),
            )),
            QFIntFormula::Disj(p, q) => Ok(UnitIntFormula::Disj(
                Box::new(Self::scale_formula(lcm_coeff, p)?),
                Box::new(Self::scale_formula(lcm_coeff, q)?),
            )),
        }
    }

    fn subst(&self, t: &ConstIntAffineExpr) -> QFIntFormula {
        match self {
            UnitIntFormula::Atom(u) => {
                let a = u.subst(t);
                if let Some(b) = a.try_eval_const() {
                    QFIntFormula::from_bool(b)
                } else {
                    QFIntFormula::Atom(a)
                }
            }
            UnitIntFormula::Neg(p) => qf_neg(p.subst(t)),
            UnitIntFormula::Conj(p, q) => {
                let ps = p.subst(t);
                if ps.as_const_bool() == Some(false) {
                    QFIntFormula::falsum()
                } else {
                    qf_conj(ps, q.subst(t))
                }
            }
            UnitIntFormula::Disj(p, q) => {
                let ps = p.subst(t);
                if ps.as_const_bool() == Some(true) {
                    QFIntFormula::verum()
                } else {
                    qf_disj(ps, q.subst(t))
                }
            }
        }
    }

    fn collect_cuts(&self, out: &mut Vec<ConstIntAffineExpr>) {
        match self {
            UnitIntFormula::Atom(UnitIntAtom::UnitCmp { g, .. }) => {
                out.push(ConstIntAffineExpr::sub_s(
                    ConstIntAffineExpr::Const(ExactInt::zero()),
                    g.clone(),
                ));
            }
            UnitIntFormula::Atom(_) => {}
            UnitIntFormula::Neg(p) => p.collect_cuts(out),
            UnitIntFormula::Conj(p, q) | UnitIntFormula::Disj(p, q) => {
                p.collect_cuts(out);
                q.collect_cuts(out);
            }
        }
    }

    fn period(&self) -> Option<usize> {
        match self {
            UnitIntFormula::Atom(UnitIntAtom::UnitCongr { m, .. }) => Some(*m),
            UnitIntFormula::Atom(_) => Some(1),
            UnitIntFormula::Neg(p) => p.period(),
            UnitIntFormula::Conj(p, q) | UnitIntFormula::Disj(p, q) => {
                let a = p.period()?;
                let b = q.period()?;
                lcm_checked_usize(a, b)
            }
        }
    }
}

fn qf_neg(p: QFIntFormula) -> QFIntFormula {
    match p.as_const_bool() {
        Some(b) => QFIntFormula::from_bool(!b),
        None => match p {
            QFIntFormula::Neg(inner) => *inner,
            other => QFIntFormula::Neg(Box::new(other)),
        },
    }
}

fn qf_conj(p: QFIntFormula, q: QFIntFormula) -> QFIntFormula {
    match p.as_const_bool() {
        Some(false) => return QFIntFormula::falsum(),
        Some(true) => {
            return match q.as_const_bool() {
                Some(b) => QFIntFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool() {
        Some(false) => QFIntFormula::falsum(),
        Some(true) => p,
        None => QFIntFormula::Conj(Box::new(p), Box::new(q)),
    }
}

fn qf_disj(p: QFIntFormula, q: QFIntFormula) -> QFIntFormula {
    match p.as_const_bool() {
        Some(true) => return QFIntFormula::verum(),
        Some(false) => {
            return match q.as_const_bool() {
                Some(b) => QFIntFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool() {
        Some(true) => QFIntFormula::verum(),
        Some(false) => p,
        None => QFIntFormula::Disj(Box::new(p), Box::new(q)),
    }
}

fn reduce_balanced<F>(mut items: Vec<QFIntFormula>, combine: F) -> QFIntFormula
where
    F: Fn(QFIntFormula, QFIntFormula) -> QFIntFormula,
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

fn or_all_int(iter: impl Iterator<Item = QFIntFormula>) -> QFIntFormula {
    let mut items = Vec::new();
    for f in iter {
        match f.as_const_bool() {
            Some(true) => return QFIntFormula::verum(),
            Some(false) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFIntFormula::falsum()
    } else {
        reduce_balanced(items, qf_disj)
    }
}

fn and_all_int(iter: impl Iterator<Item = QFIntFormula>) -> QFIntFormula {
    let mut items = Vec::new();
    for f in iter {
        match f.as_const_bool() {
            Some(false) => return QFIntFormula::falsum(),
            Some(true) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFIntFormula::verum()
    } else {
        reduce_balanced(items, qf_conj)
    }
}

impl QFIntFormula {
    pub fn falsum() -> Self {
        QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Const(ExactInt::zero()),
            rhs: ConstIntAffineExpr::Const(ExactInt::one()),
        })
    }

    pub fn verum() -> Self {
        QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Const(ExactInt::zero()),
            rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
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
            QFIntFormula::Atom(a) => a.try_eval_const(),
            QFIntFormula::Neg(p) => Some(!p.as_const_bool()?),
            QFIntFormula::Conj(p, q) => match p.as_const_bool() {
                Some(false) => Some(false),
                Some(true) => q.as_const_bool(),
                None => match q.as_const_bool() {
                    Some(false) => Some(false),
                    _ => None,
                },
            },
            QFIntFormula::Disj(p, q) => match p.as_const_bool() {
                Some(true) => Some(true),
                Some(false) => q.as_const_bool(),
                None => match q.as_const_bool() {
                    Some(true) => Some(true),
                    _ => None,
                },
            },
        }
    }

    fn has_var0(&self) -> bool {
        match self {
            QFIntFormula::Atom(a) => a.has_var0(),
            QFIntFormula::Neg(p) => p.has_var0(),
            QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => p.has_var0() || q.has_var0(),
        }
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> bool {
        match self {
            QFIntFormula::Atom(a) => a.eval_int(env),
            QFIntFormula::Neg(p) => !p.eval_int(env),
            QFIntFormula::Conj(p, q) => p.eval_int(env) && q.eval_int(env),
            QFIntFormula::Disj(p, q) => p.eval_int(env) || q.eval_int(env),
        }
    }

    pub fn subst_zero(&self, z: &ConstIntAffineExpr) -> Self {
        match self {
            QFIntFormula::Atom(a) => {
                let s = a.subst_zero(z);
                if let Some(b) = s.try_eval_const() {
                    QFIntFormula::from_bool(b)
                } else {
                    QFIntFormula::Atom(s)
                }
            }
            QFIntFormula::Neg(p) => qf_neg(p.subst_zero(z)),
            QFIntFormula::Conj(p, q) => {
                let ps = p.subst_zero(z);
                if ps.as_const_bool() == Some(false) {
                    QFIntFormula::falsum()
                } else {
                    qf_conj(ps, q.subst_zero(z))
                }
            }
            QFIntFormula::Disj(p, q) => {
                let ps = p.subst_zero(z);
                if ps.as_const_bool() == Some(true) {
                    QFIntFormula::verum()
                } else {
                    qf_disj(ps, q.subst_zero(z))
                }
            }
        }
    }

    fn coeff_lcm(&self) -> Result<usize, LiaCompileError> {
        match self {
            QFIntFormula::Atom(a) => {
                let c = match a {
                    ConstIntAtom::Cmp { lhs, rhs, .. } => lhs.split_zero().0.sub(&rhs.split_zero().0),
                    ConstIntAtom::Congr { expr, .. } => expr.split_zero().0,
                };
                if c.is_zero() {
                    Ok(1)
                } else {
                    c.abs_int()
                        .try_to_usize()
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)
                }
            }
            QFIntFormula::Neg(p) => p.coeff_lcm(),
            QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => {
                let a = p.coeff_lcm()?;
                let b = q.coeff_lcm()?;
                lcm_checked_usize(a, b).ok_or(LiaCompileError::ModulusPeriodOverflow)
            }
        }
    }

    fn collect_conj_spine<'a>(&'a self, out: &mut Vec<&'a QFIntFormula>) {
        match self {
            QFIntFormula::Conj(p, q) => {
                p.collect_conj_spine(out);
                q.collect_conj_spine(out);
            }
            other => out.push(other),
        }
    }

    fn symbolic_elim_1_core(&self) -> Result<QFIntFormula, LiaCompileError> {
        let lcm_coeff = self.coeff_lcm()?;
        let scaled = UnitIntFormula::scale_formula(lcm_coeff, self)?;
        let div_cond = UnitIntFormula::Atom(UnitIntAtom::UnitCongr {
            g: ConstIntAffineExpr::Const(ExactInt::zero()),
            m: lcm_coeff,
            rem: ExactInt::zero(),
        });
        let psi = UnitIntFormula::Conj(Box::new(div_cond), Box::new(scaled));
        let period = psi
            .period()
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let mut raw_cuts = Vec::new();
        psi.collect_cuts(&mut raw_cuts);
        let mut cuts = Vec::with_capacity(raw_cuts.len());
        for c in raw_cuts {
            if !cuts.contains(&c) {
                cuts.push(c);
            }
        }

        let mut disjuncts = Vec::with_capacity(period + cuts.len().saturating_mul(2 * period + 1));
        for r in 0..period {
            let t = ConstIntAffineExpr::Const(ExactInt::from_usize(r));
            let sub = psi.subst(&t);
            match sub.as_const_bool() {
                Some(true) => return Ok(QFIntFormula::verum()),
                Some(false) => {}
                None => disjuncts.push(sub),
            }
        }
        let m_int = ExactInt::from_usize(period);
        for g in &cuts {
            for k in 0..=(2 * period) {
                let delta = ExactInt::from_usize(k).sub(&m_int);
                let t = ConstIntAffineExpr::add_s(g.clone(), ConstIntAffineExpr::Const(delta));
                let sub = psi.subst(&t);
                match sub.as_const_bool() {
                    Some(true) => return Ok(QFIntFormula::verum()),
                    Some(false) => {}
                    None => disjuncts.push(sub),
                }
            }
        }
        Ok(or_all_int(disjuncts.into_iter()))
    }

    /// Symbolic single-variable Presburger elimination (`CRV.QFIntFormula.symbolicElimLia1`):
    /// distributes over exposed disjunctions, flattens & factors `Var(0)`-free conjuncts once,
    /// applies coefficient-LCM unit scaling, and substitutes `±M` cut neighborhoods without
    /// exponential CNF-to-DNF distribution.
    pub fn symbolic_elim_1(&self) -> Result<QFIntFormula, LiaCompileError> {
        if let Some(b) = self.as_const_bool() {
            return Ok(QFIntFormula::from_bool(b));
        }
        if !self.has_var0() {
            return Ok(self.subst_zero(&ConstIntAffineExpr::Const(ExactInt::zero())));
        }
        match self {
            QFIntFormula::Disj(p, q) => {
                let ep = p.symbolic_elim_1()?;
                if ep.as_const_bool() == Some(true) {
                    return Ok(QFIntFormula::verum());
                }
                let eq = q.symbolic_elim_1()?;
                Ok(qf_disj(ep, eq))
            }
            QFIntFormula::Conj(_, _) => {
                let mut factors = Vec::new();
                self.collect_conj_spine(&mut factors);
                let zero = ConstIntAffineExpr::Const(ExactInt::zero());
                let mut free_qfs = Vec::new();
                let mut dep_factors = Vec::new();
                for f in factors {
                    if !f.has_var0() {
                        let shifted = f.subst_zero(&zero);
                        match shifted.as_const_bool() {
                            Some(false) => return Ok(QFIntFormula::falsum()),
                            Some(true) => {}
                            None => free_qfs.push(shifted),
                        }
                    } else {
                        dep_factors.push(f.clone());
                    }
                }
                let free_guard = and_all_int(free_qfs.into_iter());
                if free_guard.as_const_bool() == Some(false) {
                    return Ok(QFIntFormula::falsum());
                }
                if dep_factors.is_empty() {
                    return Ok(free_guard);
                }
                let dep_elim = if dep_factors.len() == 1 {
                    let only = dep_factors.pop().unwrap();
                    match only {
                        QFIntFormula::Disj(_, _) => only.symbolic_elim_1()?,
                        other => other.symbolic_elim_1_core()?,
                    }
                } else {
                    let core = and_all_int(dep_factors.into_iter());
                    core.symbolic_elim_1_core()?
                };
                Ok(qf_conj(free_guard, dep_elim))
            }
            QFIntFormula::Atom(_) | QFIntFormula::Neg(_) => self.symbolic_elim_1_core(),
        }
    }

    pub fn symbolic_elim_many(&self, count: usize) -> Result<QFIntFormula, LiaCompileError> {
        let mut cur = self.clone();
        for _ in 0..count {
            cur = cur.symbolic_elim_1()?;
        }
        Ok(cur)
    }

    pub fn linearize(&self, env: &[ExactInt]) -> BoolLIA {
        match self {
            QFIntFormula::Atom(a) => a.linearize(env),
            QFIntFormula::Neg(p) => BoolLIA::Neg(Box::new(p.linearize(env))),
            QFIntFormula::Conj(p, q) => {
                BoolLIA::Conj(Box::new(p.linearize(env)), Box::new(q.linearize(env)))
            }
            QFIntFormula::Disj(p, q) => {
                BoolLIA::Disj(Box::new(p.linearize(env)), Box::new(q.linearize(env)))
            }
        }
    }
}

#[derive(Debug, Clone)]
struct ParamIntSplit {
    slope: Option<IntPoly>,
    intercept: IntPoly,
}

impl ParamIntSplit {
    fn decompose(p: &IntPoly) -> Option<Self> {
        match p {
            IntPoly::Const(c) => Some(ParamIntSplit {
                slope: None,
                intercept: IntPoly::Const(c.clone()),
            }),
            IntPoly::Var(0) => Some(ParamIntSplit {
                slope: Some(IntPoly::Const(ExactInt::one())),
                intercept: IntPoly::Const(ExactInt::zero()),
            }),
            IntPoly::Var(k) => Some(ParamIntSplit {
                slope: None,
                intercept: IntPoly::Var(*k - 1),
            }),
            IntPoly::Add(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                let slope = match (sa.slope, sb.slope) {
                    (None, None) => None,
                    (Some(p), None) | (None, Some(p)) => Some(p),
                    (Some(p), Some(q)) => Some(IntPoly::Add(Box::new(p), Box::new(q))),
                };
                Some(ParamIntSplit {
                    slope,
                    intercept: IntPoly::Add(Box::new(sa.intercept), Box::new(sb.intercept)),
                })
            }
            IntPoly::Sub(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                let slope = match (sa.slope, sb.slope) {
                    (None, None) => None,
                    (Some(p), None) => Some(p),
                    (None, Some(q)) => Some(IntPoly::Sub(
                        Box::new(IntPoly::Const(ExactInt::zero())),
                        Box::new(q),
                    )),
                    (Some(p), Some(q)) => Some(IntPoly::Sub(Box::new(p), Box::new(q))),
                };
                Some(ParamIntSplit {
                    slope,
                    intercept: IntPoly::Sub(Box::new(sa.intercept), Box::new(sb.intercept)),
                })
            }
            IntPoly::Mul(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                match (sa.slope, sb.slope) {
                    (Some(_), Some(_)) => None,
                    (None, Some(qb)) => Some(ParamIntSplit {
                        slope: Some(IntPoly::Mul(Box::new(sa.intercept.clone()), Box::new(qb))),
                        intercept: IntPoly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                    }),
                    (None, None) => Some(ParamIntSplit {
                        slope: None,
                        intercept: IntPoly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                    }),
                    (Some(qa), None) => Some(ParamIntSplit {
                        slope: Some(IntPoly::Mul(Box::new(sb.intercept.clone()), Box::new(qa))),
                        intercept: IntPoly::Mul(Box::new(sb.intercept), Box::new(sa.intercept)),
                    }),
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParametricLiaAtom {
    Cmp {
        slope: Option<IntPoly>,
        bound: IntPoly,
        op: CmpOp,
    },
    Congr {
        slope: Option<IntPoly>,
        intercept: IntPoly,
        modulus: usize,
        rem: ExactInt,
    },
}

impl ParametricLiaAtom {
    pub fn compile(atom: &IntArithAtom) -> Result<Option<Self>, LiaCompileError> {
        match atom {
            IntArithAtom::Cmp { op, lhs, rhs } => {
                let diff = IntPoly::Sub(Box::new(lhs.clone()), Box::new(rhs.clone()));
                let Some(split) = ParamIntSplit::decompose(&diff) else {
                    return Ok(None);
                };
                Ok(Some(ParametricLiaAtom::Cmp {
                    slope: split.slope,
                    bound: IntPoly::Sub(
                        Box::new(IntPoly::Const(ExactInt::zero())),
                        Box::new(split.intercept),
                    ),
                    op: *op,
                }))
            }
            IntArithAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return Err(LiaCompileError::InvalidModulus);
                }
                let Some(split) = ParamIntSplit::decompose(expr) else {
                    return Ok(None);
                };
                Ok(Some(ParametricLiaAtom::Congr {
                    slope: split.slope,
                    intercept: split.intercept,
                    modulus: *modulus,
                    rem: rem.clone(),
                }))
            }
        }
    }

    pub fn instantiate(&self, env: &[ExactInt]) -> BoolLIA {
        match self {
            ParametricLiaAtom::Cmp { slope, bound, op } => BoolLIA::Cmp(LinearIntAtom1D {
                a: slope
                    .as_ref()
                    .map_or_else(ExactInt::zero, |p| p.eval_int(env)),
                b: bound.eval_int(env),
                op: *op,
            }),
            ParametricLiaAtom::Congr {
                slope,
                intercept,
                modulus,
                rem,
            } => BoolLIA::Congr(CongrIntAtom1D {
                a: slope
                    .as_ref()
                    .map_or_else(ExactInt::zero, |p| p.eval_int(env)),
                b: intercept.eval_int(env),
                modulus: *modulus,
                rem: rem.clone(),
            }),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParametricLiaMatrix {
    Atom(ParametricLiaAtom),
    Neg(Box<ParametricLiaMatrix>),
    Conj(Box<ParametricLiaMatrix>, Box<ParametricLiaMatrix>),
    Disj(Box<ParametricLiaMatrix>, Box<ParametricLiaMatrix>),
}

impl ParametricLiaMatrix {
    pub fn compile(f: &IntFormula) -> Result<Option<Self>, LiaCompileError> {
        match f {
            IntFormula::Atom(a) => Ok(ParametricLiaAtom::compile(a)?.map(ParametricLiaMatrix::Atom)),
            IntFormula::Neg(p) => {
                Ok(Self::compile(p)?.map(|inner| ParametricLiaMatrix::Neg(Box::new(inner))))
            }
            IntFormula::Conj(p, q) => {
                let Some(l) = Self::compile(p)? else {
                    return Ok(None);
                };
                let Some(r) = Self::compile(q)? else {
                    return Ok(None);
                };
                Ok(Some(ParametricLiaMatrix::Conj(Box::new(l), Box::new(r))))
            }
            IntFormula::Disj(p, q) => {
                let Some(l) = Self::compile(p)? else {
                    return Ok(None);
                };
                let Some(r) = Self::compile(q)? else {
                    return Ok(None);
                };
                Ok(Some(ParametricLiaMatrix::Disj(Box::new(l), Box::new(r))))
            }
            _ => Ok(None),
        }
    }

    pub fn instantiate(&self, env: &[ExactInt]) -> BoolLIA {
        match self {
            ParametricLiaMatrix::Atom(a) => a.instantiate(env),
            ParametricLiaMatrix::Neg(p) => BoolLIA::Neg(Box::new(p.instantiate(env))),
            ParametricLiaMatrix::Conj(p, q) => BoolLIA::Conj(
                Box::new(p.instantiate(env)),
                Box::new(q.instantiate(env)),
            ),
            ParametricLiaMatrix::Disj(p, q) => BoolLIA::Disj(
                Box::new(p.instantiate(env)),
                Box::new(q.instantiate(env)),
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiaQueryPlan {
    Atom(ConstIntAtom),
    Rel { rel: String, args: Vec<ConstIntAffineExpr> },
    Tp(VarId),
    Neg(Box<LiaQueryPlan>),
    Conj(Box<LiaQueryPlan>, Box<LiaQueryPlan>),
    Disj(Box<LiaQueryPlan>, Box<LiaQueryPlan>),
    Adom(Box<LiaQueryPlan>),
    Project(Box<LiaQueryPlan>),
    Prev(Interval, Box<LiaQueryPlan>),
    Once(Interval, Box<LiaQueryPlan>),
    Since(Interval, Box<LiaQueryPlan>, Box<LiaQueryPlan>),
    Next(Interval, Box<LiaQueryPlan>),
    Eventually(Interval, Box<LiaQueryPlan>),
    Until(Interval, Box<LiaQueryPlan>, Box<LiaQueryPlan>),
}

pub fn instantiate_int_rel(
    trace: &IntIndexedTrace,
    i: usize,
    positive: bool,
    rel: &str,
    args: &[ConstIntAffineExpr],
) -> QFIntFormula {
    let tuples = trace.snapshots[i].tuples_for(rel);
    let disj = or_all_int(tuples.iter().filter(|t| t.len() == args.len()).map(|tuple| {
        and_all_int(args.iter().zip(tuple.iter()).map(|(expr, val)| {
            QFIntFormula::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: expr.clone(),
                rhs: ConstIntAffineExpr::Const(val.clone()),
            })
        }))
    }));
    if positive {
        disj
    } else {
        QFIntFormula::Neg(Box::new(disj))
    }
}

impl LiaQueryPlan {
    pub fn instantiate(
        &self,
        trace: &IntIndexedTrace,
        i: usize,
    ) -> Result<QFIntFormula, LiaCompileError> {
        match self {
            LiaQueryPlan::Atom(a) => Ok(QFIntFormula::Atom(a.clone())),
            LiaQueryPlan::Rel { rel, args } => Ok(instantiate_int_rel(trace, i, true, rel, args)),
            LiaQueryPlan::Tp(v) => Ok(QFIntFormula::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: ConstIntAffineExpr::Var(*v),
                rhs: ConstIntAffineExpr::Const(ExactInt::from_usize(trace.base_idx + i)),
            })),
            LiaQueryPlan::Neg(p) => Ok(QFIntFormula::Neg(Box::new(p.instantiate(trace, i)?))),
            LiaQueryPlan::Conj(p, q) => Ok(QFIntFormula::Conj(
                Box::new(p.instantiate(trace, i)?),
                Box::new(q.instantiate(trace, i)?),
            )),
            LiaQueryPlan::Disj(p, q) => Ok(QFIntFormula::Disj(
                Box::new(p.instantiate(trace, i)?),
                Box::new(q.instantiate(trace, i)?),
            )),
            LiaQueryPlan::Adom(p) => {
                let inner = p.instantiate(trace, i)?;
                let vals = trace.active_domain_values();
                Ok(or_all_int(vals.into_iter().map(|v| {
                    inner.subst_zero(&ConstIntAffineExpr::Const(v))
                })))
            }
            LiaQueryPlan::Project(p) => p.instantiate(trace, i)?.symbolic_elim_1(),
            LiaQueryPlan::Prev(interval, p) => {
                if i > 0 {
                    let delta = trace.ts[i].sub(&trace.ts[i - 1]);
                    if interval.contains(&delta) {
                        p.instantiate(trace, i - 1)
                    } else {
                        Ok(QFIntFormula::falsum())
                    }
                } else {
                    Ok(QFIntFormula::falsum())
                }
            }
            LiaQueryPlan::Next(interval, p) => {
                if i + 1 < trace.ts.len() {
                    let delta = trace.ts[i + 1].sub(&trace.ts[i]);
                    if interval.contains(&delta) {
                        p.instantiate(trace, i + 1)
                    } else {
                        Ok(QFIntFormula::falsum())
                    }
                } else {
                    Ok(QFIntFormula::falsum())
                }
            }
            LiaQueryPlan::Once(interval, p) => {
                let mut terms = Vec::new();
                for j in 0..=i {
                    let delta = trace.ts[i].sub(&trace.ts[j]);
                    if interval.contains(&delta) {
                        terms.push(p.instantiate(trace, j)?);
                    }
                }
                Ok(or_all_int(terms.into_iter()))
            }
            LiaQueryPlan::Eventually(interval, p) => {
                let mut terms = Vec::new();
                for j in i..trace.ts.len() {
                    let delta = trace.ts[j].sub(&trace.ts[i]);
                    if interval.contains(&delta) {
                        terms.push(p.instantiate(trace, j)?);
                    }
                }
                Ok(or_all_int(terms.into_iter()))
            }
            LiaQueryPlan::Since(interval, p, q) => {
                let mut terms = Vec::new();
                for j in 0..=i {
                    let delta = trace.ts[i].sub(&trace.ts[j]);
                    if interval.contains(&delta) {
                        let right = q.instantiate(trace, j)?;
                        let mut mid_vec = Vec::new();
                        for k in (j + 1)..=i {
                            mid_vec.push(p.instantiate(trace, k)?);
                        }
                        let mids = and_all_int(mid_vec.into_iter());
                        terms.push(QFIntFormula::Conj(Box::new(right), Box::new(mids)));
                    }
                }
                Ok(or_all_int(terms.into_iter()))
            }
            LiaQueryPlan::Until(interval, p, q) => {
                let mut terms = Vec::new();
                for j in i..trace.ts.len() {
                    let delta = trace.ts[j].sub(&trace.ts[i]);
                    if interval.contains(&delta) {
                        let right = q.instantiate(trace, j)?;
                        let mut mid_vec = Vec::new();
                        for k in i..j {
                            mid_vec.push(p.instantiate(trace, k)?);
                        }
                        let mids = and_all_int(mid_vec.into_iter());
                        terms.push(QFIntFormula::Conj(Box::new(right), Box::new(mids)));
                    }
                }
                Ok(or_all_int(terms.into_iter()))
            }
        }
    }

    pub fn eval_local(
        &self,
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
    ) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        match self {
            LiaQueryPlan::Project(inner) => {
                let lra = inner.instantiate(trace, i)?.linearize(env);
                Ok(tiered_lia_decide_1(&lra))
            }
            _ => {
                let qf = self.instantiate(trace, i)?;
                Ok((
                    qf.eval_int(env),
                    LiaRqcTierUsed::Helly {
                        probed_excl: false,
                    },
                ))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiaExecutableQuery {
    Affine(LiaQueryPlan),
    Parametric(ParametricLiaMatrix),
    Neg(Box<LiaExecutableQuery>),
    Conj(Box<LiaExecutableQuery>, Box<LiaExecutableQuery>),
    Disj(Box<LiaExecutableQuery>, Box<LiaExecutableQuery>),
    Adom(Box<LiaExecutableQuery>),
    Prev(Interval, Box<LiaExecutableQuery>),
    Next(Interval, Box<LiaExecutableQuery>),
    Once(Interval, Box<LiaExecutableQuery>),
    Eventually(Interval, Box<LiaExecutableQuery>),
    Since(Interval, Box<LiaExecutableQuery>, Box<LiaExecutableQuery>),
    Until(Interval, Box<LiaExecutableQuery>, Box<LiaExecutableQuery>),
}

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiaCompileError {
    NonAffineProduct,
    MalformedInterval,
    UnboundedHorizon,
    UnguardedAdom,
    InvalidModulus,
    ModulusPeriodOverflow,
}

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLiaExecutableQuery(LiaExecutableQuery);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIntFormula(IntFormula);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIntIndexedTrace(IntIndexedTrace);

/// Trace-independent Presburger CTRA plan with certified finite horizon (`CRV.LiaCTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct LiaCTRAPlan {
    pub body: LiaExecutableQuery,
    pub past: ExactRat,
    pub future: ExactRat,
}

impl LiaCTRAPlan {
    pub open spec fn wf(&self) -> bool {
        self.past.wf()
            && self.future.wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past.view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future.view_rat())
    }
}

pub uninterp spec fn eval_lia_spec(f: IntFormula, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool;

pub uninterp spec fn eval_lia_plan_spec(plan: LiaCTRAPlan, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool;

pub uninterp spec fn int_trace_wf_spec(trace: IntIndexedTrace) -> bool;

pub uninterp spec fn int_trace_len_spec(trace: IntIndexedTrace) -> nat;

/// Trace-independent Presburger CTRA compilation (`CRV.compileLIA`, `CRV.compileLIA_sound`).
#[verifier::external_body]
pub fn compile_lia(f: &IntFormula) -> (res: Result<LiaCTRAPlan, LiaCompileError>)
    ensures
        match res {
            Ok(plan) => plan.wf() && (forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
                int_trace_wf_spec(t) && (i as nat) < int_trace_len_spec(t)
                ==> #[trigger] eval_lia_plan_spec(plan, t, i, env) == eval_lia_spec(*f, t, i, env)),
            Err(_) => true,
        },
{
    compile_lia_impl(f)
}

/// Evaluate a certified Presburger CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalLiaPlan`, `CRV.compileLIA_sound`, `CRV.IntFormula.int_horizon_locality`).
#[verifier::external_body]
pub fn eval_lia_plan(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> (ans: bool)
    requires
        plan.wf(),
        int_trace_wf_spec(*trace),
        (anchor as nat) < int_trace_len_spec(*trace),
    ensures
        ans == eval_lia_plan_spec(*plan, *trace, anchor, env@),
{
    eval_lia_plan_impl(plan, trace, anchor, env)
}

} // verus!

fn compile_lia_body(f: &IntFormula) -> Result<Option<LiaQueryPlan>, LiaCompileError> {
    match f {
        IntFormula::Atom(a) => Ok(ConstIntAtom::from_int_atom(a)?.map(LiaQueryPlan::Atom)),
        IntFormula::Rel { rel, args } => Ok(Some(LiaQueryPlan::Rel {
            rel: rel.clone(),
            args: args.iter().map(|&v| ConstIntAffineExpr::Var(v)).collect(),
        })),
        IntFormula::Tp(v) => Ok(Some(LiaQueryPlan::Tp(*v))),
        IntFormula::Neg(p) => Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Neg(Box::new(b)))),
        IntFormula::Conj(p, q) => {
            let Some(lp) = compile_lia_body(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_body(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaQueryPlan::Conj(Box::new(lp), Box::new(rp))))
        }
        IntFormula::Disj(p, q) => {
            let Some(lp) = compile_lia_body(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_body(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaQueryPlan::Disj(Box::new(lp), Box::new(rp))))
        }
        IntFormula::Prev(i, p) => {
            Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Prev(i.clone(), Box::new(b))))
        }
        IntFormula::Once(i, p) => {
            Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Once(i.clone(), Box::new(b))))
        }
        IntFormula::Since(i, p, q) => {
            let Some(lp) = compile_lia_body(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_body(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaQueryPlan::Since(i.clone(), Box::new(lp), Box::new(rp))))
        }
        IntFormula::Next(i, p) => {
            Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Next(i.clone(), Box::new(b))))
        }
        IntFormula::Eventually(i, p) => {
            Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Eventually(i.clone(), Box::new(b))))
        }
        IntFormula::Until(i, p, q) => {
            let Some(lp) = compile_lia_body(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_body(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaQueryPlan::Until(i.clone(), Box::new(lp), Box::new(rp))))
        }
        IntFormula::ExAdom(p) => Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Adom(Box::new(b)))),
        IntFormula::ExZ(p) => Ok(compile_lia_body(p)?.map(|b| LiaQueryPlan::Project(Box::new(b)))),
    }
}

fn compile_lia_program(f: &IntFormula) -> Result<Option<LiaExecutableQuery>, LiaCompileError> {
    let tightened = f.tighten_int_scopes();
    if let Some(plan) = compile_lia_body(&tightened)? {
        return Ok(Some(LiaExecutableQuery::Affine(plan)));
    }
    match f {
        IntFormula::ExZ(body) => {
            Ok(ParametricLiaMatrix::compile(body)?.map(LiaExecutableQuery::Parametric))
        }
        IntFormula::ExAdom(body) => {
            Ok(compile_lia_program(body)?.map(|b| LiaExecutableQuery::Adom(Box::new(b))))
        }
        IntFormula::Neg(body) => {
            Ok(compile_lia_program(body)?.map(|b| LiaExecutableQuery::Neg(Box::new(b))))
        }
        IntFormula::Conj(p, q) => {
            let Some(lp) = compile_lia_program(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_program(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaExecutableQuery::Conj(Box::new(lp), Box::new(rp))))
        }
        IntFormula::Disj(p, q) => {
            let Some(lp) = compile_lia_program(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_program(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaExecutableQuery::Disj(Box::new(lp), Box::new(rp))))
        }
        IntFormula::Prev(i, p) => {
            Ok(compile_lia_program(p)?.map(|b| LiaExecutableQuery::Prev(i.clone(), Box::new(b))))
        }
        IntFormula::Next(i, p) => {
            Ok(compile_lia_program(p)?.map(|b| LiaExecutableQuery::Next(i.clone(), Box::new(b))))
        }
        IntFormula::Once(i, p) => {
            Ok(compile_lia_program(p)?.map(|b| LiaExecutableQuery::Once(i.clone(), Box::new(b))))
        }
        IntFormula::Eventually(i, p) => Ok(
            compile_lia_program(p)?.map(|b| LiaExecutableQuery::Eventually(i.clone(), Box::new(b))),
        ),
        IntFormula::Since(i, p, q) => {
            let Some(lp) = compile_lia_program(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_program(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaExecutableQuery::Since(
                i.clone(),
                Box::new(lp),
                Box::new(rp),
            )))
        }
        IntFormula::Until(i, p, q) => {
            let Some(lp) = compile_lia_program(p)? else {
                return Ok(None);
            };
            let Some(rp) = compile_lia_program(q)? else {
                return Ok(None);
            };
            Ok(Some(LiaExecutableQuery::Until(
                i.clone(),
                Box::new(lp),
                Box::new(rp),
            )))
        }
        _ => Ok(None),
    }
}

fn compile_lia_impl(f: &IntFormula) -> Result<LiaCTRAPlan, LiaCompileError> {
    if !f.all_intervals_well_formed() {
        return Err(LiaCompileError::MalformedInterval);
    }
    if !f.all_moduli_valid() {
        return Err(LiaCompileError::InvalidModulus);
    }
    if !f.event_guarded_adom() {
        return Err(LiaCompileError::UnguardedAdom);
    }
    let h = f.horizon();
    let (Some(dm), Some(dp)) = (h.past, h.future) else {
        return Err(LiaCompileError::UnboundedHorizon);
    };
    let zero = ExactRat::zero();
    if dm.lt_rat(&zero) || dp.lt_rat(&zero) {
        return Err(LiaCompileError::MalformedInterval);
    }
    let body = compile_lia_program(f)?.ok_or(LiaCompileError::NonAffineProduct)?;
    Ok(LiaCTRAPlan {
        body,
        past: dm,
        future: dp,
    })
}

fn eval_lia_program(
    exec: &LiaExecutableQuery,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[ExactInt],
) -> bool {
    match exec {
        LiaExecutableQuery::Affine(plan) => plan
            .eval_local(trace, i, env)
            .expect("verified plan must stay within runtime bounds")
            .0,
        LiaExecutableQuery::Parametric(matrix) => {
            let bool_lia = matrix.instantiate(env);
            tiered_lia_decide_1(&bool_lia).0
        }
        LiaExecutableQuery::Neg(p) => !eval_lia_program(p, trace, i, env),
        LiaExecutableQuery::Conj(p, q) => {
            eval_lia_program(p, trace, i, env) && eval_lia_program(q, trace, i, env)
        }
        LiaExecutableQuery::Disj(p, q) => {
            eval_lia_program(p, trace, i, env) || eval_lia_program(q, trace, i, env)
        }
        LiaExecutableQuery::Adom(p) => {
            let vals = trace.active_domain_values();
            vals.into_iter().any(|v| {
                let mut extended = Vec::with_capacity(env.len() + 1);
                extended.push(v);
                extended.extend_from_slice(env);
                eval_lia_program(p, trace, i, &extended)
            })
        }
        LiaExecutableQuery::Prev(interval, p) => {
            if i > 0 {
                let delta = trace.ts[i].sub(&trace.ts[i - 1]);
                interval.contains(&delta) && eval_lia_program(p, trace, i - 1, env)
            } else {
                false
            }
        }
        LiaExecutableQuery::Next(interval, p) => {
            if i + 1 < trace.ts.len() {
                let delta = trace.ts[i + 1].sub(&trace.ts[i]);
                interval.contains(&delta) && eval_lia_program(p, trace, i + 1, env)
            } else {
                false
            }
        }
        LiaExecutableQuery::Once(interval, p) => (0..=i).any(|j| {
            let delta = trace.ts[i].sub(&trace.ts[j]);
            interval.contains(&delta) && eval_lia_program(p, trace, j, env)
        }),
        LiaExecutableQuery::Eventually(interval, p) => (i..trace.ts.len()).any(|j| {
            let delta = trace.ts[j].sub(&trace.ts[i]);
            interval.contains(&delta) && eval_lia_program(p, trace, j, env)
        }),
        LiaExecutableQuery::Since(interval, p, q) => (0..=i).any(|j| {
            let delta = trace.ts[i].sub(&trace.ts[j]);
            interval.contains(&delta)
                && eval_lia_program(q, trace, j, env)
                && ((j + 1)..=i).all(|k| eval_lia_program(p, trace, k, env))
        }),
        LiaExecutableQuery::Until(interval, p, q) => (i..trace.ts.len()).any(|j| {
            let delta = trace.ts[j].sub(&trace.ts[i]);
            interval.contains(&delta)
                && eval_lia_program(q, trace, j, env)
                && (i..j).all(|k| eval_lia_program(p, trace, k, env))
        }),
    }
}

fn eval_lia_plan_impl(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> bool {
    let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
    eval_lia_program(&plan.body, &window, local_idx, env)
}
