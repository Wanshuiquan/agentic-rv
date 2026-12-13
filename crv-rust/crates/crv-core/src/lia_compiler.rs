//! Trace-independent Presburger (`IntFormula`) RQC compiler (`compile_lia`) and
//! window-local evaluator (`eval_lia_plan`), corresponding 1-to-1 to
//! `formalization/crv-lean/CrvBlock5/{LiaSymbolicElim,LiaCompiler}.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use vstd::prelude::*;

use crate::formula::{
    HorizonPair, VarId, VarRenameError, horizon_add, horizon_max, interval_upper_span,
    var_req_at_depth,
};
use crate::int_num::{ExactInt, lcm_checked_usize};
use crate::interval::Interval;
#[cfg(test)]
use crate::interval::RightBound;
use crate::lia_rqc::{
    BoolLIA, CongrIntAtom1D, LiaRqcTierUsed, LinearIntAtom1D, MAX_LIA_ENUM_PERIOD, cmp_eval_int,
    tiered_lia_decide_1,
};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_eq, rat_le, rat_lt, rat_sub, rat_zero};
use crate::rqc::CmpOp;
use crate::trace::exact_rat_is_wf;
#[cfg(verus_keep_ghost)]
use crate::lia_rqc::cmp_eval_int_spec;
#[cfg(verus_keep_ghost)]
use crate::lia_rqc_philly::int_snapshot_contains_spec;
#[cfg(verus_keep_ghost)]
use crate::trace::window_bounds;
#[cfg(verus_keep_ghost)]
use crate::trace::{
    lemma_rat_add_window_bounds, lemma_rat_sub_window_bounds, monotone_times_spec,
};

verus! {

/// Integer arithmetic polynomial over integer-valued variables (`CRV.IntPoly`).
pub enum IntPoly {
    Const(ExactInt),
    Var(VarId),
    Add(Box<IntPoly>, Box<IntPoly>),
    Sub(Box<IntPoly>, Box<IntPoly>),
    Mul(Box<IntPoly>, Box<IntPoly>),
}

} // verus!

impl_iter_ast! {
    ty: IntPoly,
    eq: true,
    dummy: IntPoly::Var(0),
    leaves_tuple: [Const, Var],
    leaves_struct: [],
    unary: [],
    unary_scalar: [],
    binary: [Add, Sub, Mul],
    binary_scalar: [],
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

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                IntPoly::Const(_) => {}
                IntPoly::Var(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => {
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

    pub fn eval_int(&self, env: &[ExactInt]) -> Option<ExactInt> {
        lia_eval_poly_checked(self, env)
    }

    pub(crate) fn try_rename_with(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, VarRenameError>,
    ) -> Result<Self, VarRenameError> {
        enum Op<'a> {
            Enter(&'a IntPoly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IntPoly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntPoly::Const(c) => vals.push(IntPoly::Const(c.clone())),
                    IntPoly::Var(v) => vals.push(IntPoly::Var(f(*v)?)),
                    IntPoly::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Mul(a, b) => {
                        ops.push(Op::ExitMul);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(IntPoly::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(IntPoly::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(IntPoly::Mul(Box::new(a), Box::new(b)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    pub fn try_rename(&self, f: &dyn Fn(VarId) -> VarId) -> Result<Self, VarRenameError> {
        self.try_rename_with(&|v| Ok(f(v)))
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a IntPoly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IntPoly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntPoly::Const(c) => vals.push(IntPoly::Const(c.clone())),
                    IntPoly::Var(v) => {
                        if *v == bound_idx {
                            return None;
                        } else if *v > bound_idx {
                            vals.push(IntPoly::Var(*v - 1));
                        } else {
                            vals.push(IntPoly::Var(*v));
                        }
                    }
                    IntPoly::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Mul(a, b) => {
                        ops.push(Op::ExitMul);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(IntPoly::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(IntPoly::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(IntPoly::Mul(Box::new(a), Box::new(b)));
                }
            }
        }
        vals.pop()
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn poly_constant(&self) -> Option<ExactInt> {
        enum Op<'a> {
            Enter(&'a IntPoly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ExactInt> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntPoly::Const(c) => vals.push(c.clone()),
                    IntPoly::Var(_) => return None,
                    IntPoly::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Mul(a, b) => {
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

verus! {

/// Integer comparison or modulo-congruence atom over `IntPoly` (`CRV.IntArithAtom`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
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

} // verus!

impl IntArithAtom {
    pub fn cmp(op: CmpOp, lhs: IntPoly, rhs: IntPoly) -> Self {
        IntArithAtom::Cmp { op, lhs, rhs }
    }

    pub fn congr(expr: IntPoly, modulus: usize, rem: ExactInt) -> Self {
        IntArithAtom::Congr { expr, modulus, rem }
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        match self {
            IntArithAtom::Cmp { lhs, rhs, .. } => lhs
                .min_env_len_at_u128(depth)
                .max(rhs.min_env_len_at_u128(depth)),
            IntArithAtom::Congr { expr, .. } => expr.min_env_len_at_u128(depth),
        }
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> Option<bool> {
        if env.len() < self.min_env_len() {
            return None;
        }
        match self {
            IntArithAtom::Cmp { op, lhs, rhs } => {
                Some(cmp_eval_int(*op, &lhs.eval_int(env)?, &rhs.eval_int(env)?))
            }
            IntArithAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return None;
                }
                let m = ExactInt::from_usize(*modulus);
                let (_, r1) = expr.eval_int(env)?.div_rem_euclid_pos(&m);
                let (_, r2) = rem.div_rem_euclid_pos(&m);
                Some(r1.eq_int(&r2))
            }
        }
    }

    pub(crate) fn try_rename_with(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, VarRenameError>,
    ) -> Result<Self, VarRenameError> {
        match self {
            IntArithAtom::Cmp { op, lhs, rhs } => Ok(IntArithAtom::Cmp {
                op: *op,
                lhs: lhs.try_rename_with(f)?,
                rhs: rhs.try_rename_with(f)?,
            }),
            IntArithAtom::Congr { expr, modulus, rem } => Ok(IntArithAtom::Congr {
                expr: expr.try_rename_with(f)?,
                modulus: *modulus,
                rem: rem.clone(),
            }),
        }
    }

    pub fn try_rename(&self, f: &dyn Fn(VarId) -> VarId) -> Result<Self, VarRenameError> {
        self.try_rename_with(&|v| Ok(f(v)))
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

verus! {

/// Integer snapshot at one timepoint (`IntIndexedTrace` row store).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct IntSnapshot {
    pub(crate) relations: Arc<Vec<(String, Vec<Vec<ExactInt>>)>>,
}

impl IntSnapshot {
    pub closed spec fn relations_spec(&self) -> Seq<(String, Vec<Vec<ExactInt>>)> {
        self.relations@
    }

    pub fn relations(&self) -> (out: &[(String, Vec<Vec<ExactInt>>)])
        ensures
            out@ == self.relations_spec(),
    {
        self.relations.as_slice()
    }
}

} // verus!

impl Default for IntSnapshot {
    fn default() -> Self {
        Self::new()
    }
}

impl IntSnapshot {
    pub fn new() -> Self {
        Self {
            relations: Arc::new(Vec::new()),
        }
    }

    pub fn insert(&mut self, rel: impl Into<String>, tuples: Vec<Vec<ExactInt>>) {
        let name = rel.into();
        let relations = Arc::make_mut(&mut self.relations);
        for (existing, slot) in relations.iter_mut() {
            if *existing == name {
                *slot = tuples;
                return;
            }
        }
        relations.push((name, tuples));
    }

    pub fn try_insert(
        &mut self,
        rel: impl Into<String>,
        tuples: Vec<Vec<ExactInt>>,
    ) -> Result<(), &'static str> {
        self.insert(rel, tuples);
        Ok(())
    }

    pub fn tuples_for(&self, rel: &str) -> &[Vec<ExactInt>] {
        for (name, tuples) in self.relations.iter() {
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
        lia_eval_snapshot_domain(self)
    }
}

verus! {

/// Two-sided Extended Integer MFOLTL formula matching `CRV.IntFormula`.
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

} // verus!

impl_iter_ast! {
    ty: IntFormula,
    eq: true,
    dummy: IntFormula::Tp(0),
    leaves_tuple: [Atom, Tp],
    leaves_struct: [Rel { rel, args }],
    unary: [Neg, ExAdom, ExZ],
    unary_scalar: [Prev, Once, Next, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

impl IntFormula {
    pub fn min_env_len_at(&self, base_depth: usize) -> usize {
        let mut req = 0usize;
        let mut stack = vec![(self, base_depth as u128)];
        while let Some((node, depth)) = stack.pop() {
            match node {
                IntFormula::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                IntFormula::Rel { args, .. } => {
                    for &v in args {
                        req = req.max(var_req_at_depth(v, depth));
                    }
                }
                IntFormula::Tp(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p) => stack.push((p, depth)),
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => {
                    stack.push((q, depth));
                    stack.push((p, depth));
                }
                IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                    stack.push((p, depth.saturating_add(1)));
                }
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at(0)
    }

    pub fn is_past_only(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::ExAdom(p)
                | IntFormula::ExZ(p) => stack.push(p),
                IntFormula::Conj(p, q) | IntFormula::Disj(p, q) | IntFormula::Since(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                IntFormula::Next(_, _) | IntFormula::Eventually(_, _) | IntFormula::Until(_, _, _) => {
                    return false;
                }
            }
        }
        true
    }

    pub fn all_intervals_well_formed(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
                IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                    stack.push(p);
                }
                IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                IntFormula::Prev(i, p)
                | IntFormula::Once(i, p)
                | IntFormula::Next(i, p)
                | IntFormula::Eventually(i, p) => {
                    if !i.is_well_formed() {
                        return false;
                    }
                    stack.push(p);
                }
                IntFormula::Since(i, p, q) | IntFormula::Until(i, p, q) => {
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

    pub fn all_moduli_valid(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                IntFormula::Atom(IntArithAtom::Congr { modulus, .. }) => {
                    if *modulus == 0 {
                        return false;
                    }
                }
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p)
                | IntFormula::ExAdom(p)
                | IntFormula::ExZ(p) => stack.push(p),
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    pub fn guaranteed_bound_vars(&self) -> BTreeSet<VarId> {
        enum Op<'a> {
            Enter(&'a IntFormula),
            ExitConj,
            ExitDisj,
            ExitBinder,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BTreeSet<VarId>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntFormula::Atom(_) | IntFormula::Tp(_) | IntFormula::Neg(_) => {
                        vals.push(BTreeSet::new());
                    }
                    IntFormula::Rel { args, .. } => {
                        vals.push(args.iter().copied().collect());
                    }
                    IntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Prev(_, p)
                    | IntFormula::Once(_, p)
                    | IntFormula::Next(_, p)
                    | IntFormula::Eventually(_, p) => ops.push(Op::Enter(p)),
                    IntFormula::Since(_, _, q) | IntFormula::Until(_, _, q) => {
                        ops.push(Op::Enter(q));
                    }
                    IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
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
                            .filter_map(|v| if v == 0 { None } else { Some(v - 1) })
                            .collect(),
                    );
                }
            }
        }
        vals.pop().unwrap()
    }

    pub fn event_guarded_adom(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p)
                | IntFormula::ExZ(p) => stack.push(p),
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                IntFormula::ExAdom(p) => {
                    if !p.guaranteed_bound_vars().contains(&0) {
                        return false;
                    }
                    stack.push(p);
                }
            }
        }
        true
    }

    pub fn horizon(&self) -> HorizonPair {
        if !self.all_intervals_well_formed() {
            return HorizonPair {
                past: None,
                future: None,
            };
        }
        self.horizon_wf()
    }

    pub(crate) fn horizon_wf(&self) -> HorizonPair {
        enum Op<'a> {
            Enter(&'a IntFormula),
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
                    IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        vals.push(HorizonPair {
                            past: zero.clone(),
                            future: zero.clone(),
                        });
                    }
                    IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitMax);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Prev(i, p) | IntFormula::Once(i, p) => {
                        ops.push(Op::ExitPastSpan(interval_upper_span(i)));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(interval_upper_span(i)));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Next(i, p) | IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitFutureSpan(interval_upper_span(i)));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(interval_upper_span(i)));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitMax => {
                    let hq = vals.pop().unwrap();
                    let hp = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_max(&hp.past, &hq.past),
                        future: horizon_max(&hp.future, &hq.future),
                    });
                }
                Op::ExitPastSpan(u) => {
                    let hp = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_add(&u, &hp.past),
                        future: hp.future,
                    });
                }
                Op::ExitSince(u) => {
                    let hq = vals.pop().unwrap();
                    let hp = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_add(&u, &horizon_max(&hp.past, &hq.past)),
                        future: horizon_max(&hp.future, &hq.future),
                    });
                }
                Op::ExitFutureSpan(u) => {
                    let hp = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: hp.past,
                        future: horizon_add(&u, &hp.future),
                    });
                }
                Op::ExitUntil(u) => {
                    let hq = vals.pop().unwrap();
                    let hp = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_max(&hp.past, &hq.past),
                        future: horizon_add(&u, &horizon_max(&hp.future, &hq.future)),
                    });
                }
            }
        }
        vals.pop().unwrap()
    }

    pub(crate) fn try_rename_with(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, VarRenameError>,
    ) -> Result<Self, VarRenameError> {
        enum Op<'a> {
            Enter(&'a IntFormula, usize),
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
            ExitExZ,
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
        let mut vals: Vec<IntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, depth) => match node {
                    IntFormula::Atom(a) => {
                        vals.push(IntFormula::Atom(a.try_rename_with(&|v| map_at_depth(v, depth))?));
                    }
                    IntFormula::Rel { rel, args } => {
                        let mut renamed = Vec::with_capacity(args.len());
                        for &v in args {
                            renamed.push(map_at_depth(v, depth)?);
                        }
                        vals.push(IntFormula::Rel {
                            rel: rel.clone(),
                            args: renamed,
                        });
                    }
                    IntFormula::Tp(v) => vals.push(IntFormula::Tp(map_at_depth(*v, depth)?)),
                    IntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    IntFormula::ExAdom(p) => {
                        let next_depth = depth.checked_add(1).ok_or(VarRenameError::VarIndexOverflow)?;
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, next_depth));
                    }
                    IntFormula::ExZ(p) => {
                        let next_depth = depth.checked_add(1).ok_or(VarRenameError::VarIndexOverflow)?;
                        ops.push(Op::ExitExZ);
                        ops.push(Op::Enter(p, next_depth));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExZ => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::ExZ(Box::new(p)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    pub fn try_rename(&self, f: &dyn Fn(VarId) -> VarId) -> Result<Self, VarRenameError> {
        self.try_rename_with(&|v| Ok(f(v)))
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a IntFormula, VarId),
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
            ExitExZ,
        }
        let mut ops = vec![Op::Enter(self, bound_idx)];
        let mut vals: Vec<IntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, idx) => match node {
                    IntFormula::Atom(a) => vals.push(IntFormula::Atom(a.lower_at(idx)?)),
                    IntFormula::Rel { rel, args } => {
                        let mut lowered = Vec::with_capacity(args.len());
                        for &v in args {
                            if v == idx {
                                return None;
                            } else if v > idx {
                                lowered.push(v - 1);
                            } else {
                                lowered.push(v);
                            }
                        }
                        vals.push(IntFormula::Rel {
                            rel: rel.clone(),
                            args: lowered,
                        });
                    }
                    IntFormula::Tp(v) => {
                        if *v == idx {
                            return None;
                        } else if *v > idx {
                            vals.push(IntFormula::Tp(*v - 1));
                        } else {
                            vals.push(IntFormula::Tp(*v));
                        }
                    }
                    IntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    IntFormula::ExAdom(p) => {
                        let next_idx = idx.checked_add(1)?;
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, next_idx));
                    }
                    IntFormula::ExZ(p) => {
                        let next_idx = idx.checked_add(1)?;
                        ops.push(Op::ExitExZ);
                        ops.push(Op::Enter(p, next_idx));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExZ => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::ExZ(Box::new(p)));
                }
            }
        }
        vals.pop()
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn push_int_exists(inner: &IntFormula) -> IntFormula {
        enum Op<'a> {
            Enter(&'a IntFormula),
            ExitDisj,
            ExitConjLeft(IntFormula),
            ExitOnce(Interval),
            ExitEventually(Interval),
            ExitPrev(Interval),
            ExitNext(Interval),
        }
        let mut ops = vec![Op::Enter(inner)];
        let mut vals: Vec<IntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Conj(p, q) => {
                        if let Some(p_low) = p.lower_zero() {
                            ops.push(Op::ExitConjLeft(p_low));
                            ops.push(Op::Enter(q));
                        } else {
                            vals.push(IntFormula::ExZ(Box::new(node.clone())));
                        }
                    }
                    IntFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    _ => vals.push(IntFormula::ExZ(Box::new(node.clone()))),
                },
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitConjLeft(p_low) => {
                    let q = vals.pop().unwrap();
                    vals.push(IntFormula::Conj(Box::new(p_low), Box::new(q)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Once(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Prev(i, Box::new(p)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Next(i, Box::new(p)));
                }
            }
        }
        vals.pop().unwrap()
    }

    pub fn tighten_int_scopes(&self) -> Self {
        enum Op<'a> {
            Enter(&'a IntFormula),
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
            ExitExZ,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<IntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntFormula::Atom(a) => vals.push(IntFormula::Atom(a.clone())),
                    IntFormula::Rel { rel, args } => vals.push(IntFormula::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    }),
                    IntFormula::Tp(v) => vals.push(IntFormula::Tp(*v)),
                    IntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::ExAdom(p) => {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::ExZ(p) => {
                        ops.push(Op::ExitExZ);
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(IntFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExZ => {
                    let p = vals.pop().unwrap();
                    vals.push(Self::push_int_exists(&p));
                }
            }
        }
        vals.pop().unwrap()
    }
}

verus! {

pub enum ConstIntAffineExpr {
    Const(ExactInt),
    Var(VarId),
    Add(Box<ConstIntAffineExpr>, Box<ConstIntAffineExpr>),
    Sub(Box<ConstIntAffineExpr>, Box<ConstIntAffineExpr>),
    Smul(ExactInt, Box<ConstIntAffineExpr>),
}

} // verus!

impl_iter_ast! {
    ty: ConstIntAffineExpr,
    eq: true,
    dummy: ConstIntAffineExpr::Var(0),
    leaves_tuple: [Const, Var],
    leaves_struct: [],
    unary: [],
    unary_scalar: [Smul],
    binary: [Add, Sub],
    binary_scalar: [],
}

impl ConstIntAffineExpr {
    pub fn from_int_poly(p: &IntPoly) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a IntPoly),
            ExitAdd,
            ExitSub,
            ExitSmulLeft(ExactInt),
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<ConstIntAffineExpr> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntPoly::Const(c) => vals.push(ConstIntAffineExpr::Const(c.clone())),
                    IntPoly::Var(v) => vals.push(ConstIntAffineExpr::Var(*v)),
                    IntPoly::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    IntPoly::Mul(a, b) => {
                        if let Some(c) = a.poly_constant() {
                            ops.push(Op::ExitSmulLeft(c));
                            ops.push(Op::Enter(b));
                        } else if let Some(c) = b.poly_constant() {
                            ops.push(Op::ExitSmulLeft(c));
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
                Op::ExitSmulLeft(c) => {
                    let a = vals.pop().unwrap();
                    vals.push(Self::smul_s(c, a));
                }
            }
        }
        vals.pop()
    }

    fn add_s(a: Self, b: Self) -> Self {
        match (&a, &b) {
            (ConstIntAffineExpr::Const(x), ConstIntAffineExpr::Const(y)) => {
                return ConstIntAffineExpr::Const(x.add(y));
            }
            (ConstIntAffineExpr::Const(x), _) if x.is_zero() => return b,
            (_, ConstIntAffineExpr::Const(y)) if y.is_zero() => return a,
            _ => {}
        }
        ConstIntAffineExpr::Add(Box::new(a), Box::new(b))
    }

    fn sub_s(a: Self, b: Self) -> Self {
        match (&a, &b) {
            (ConstIntAffineExpr::Const(x), ConstIntAffineExpr::Const(y)) => {
                return ConstIntAffineExpr::Const(x.sub(y));
            }
            (_, ConstIntAffineExpr::Const(y)) if y.is_zero() => return a,
            (ConstIntAffineExpr::Const(x), _) if x.is_zero() => {
                return Self::smul_s(ExactInt::from_i64(-1), b);
            }
            _ => {}
        }
        ConstIntAffineExpr::Sub(Box::new(a), Box::new(b))
    }

    fn smul_s(c: ExactInt, mut a: Self) -> Self {
        let mut factor = c;
        loop {
            if factor.is_zero() && matches!(&a, ConstIntAffineExpr::Const(_)) {
                return ConstIntAffineExpr::Const(ExactInt::zero());
            }
            if factor.eq_int(&ExactInt::one()) {
                return a;
            }
            match &mut a {
                ConstIntAffineExpr::Const(x) => {
                    return ConstIntAffineExpr::Const(factor.mul(x));
                }
                ConstIntAffineExpr::Smul(d, inner) => {
                    factor = factor.mul(d);
                    a = std::mem::replace(inner.as_mut(), ConstIntAffineExpr::Var(0));
                }
                _ => return ConstIntAffineExpr::Smul(factor, Box::new(a)),
            }
        }
    }

    pub fn try_eval_const(&self) -> Option<ExactInt> {
        let mut acc = BigInt::from(0);
        let mut stack = vec![(self, BigInt::from(1))];
        while let Some((node, scale)) = stack.pop() {
            if scale.is_zero() {
                continue;
            }
            match node {
                ConstIntAffineExpr::Const(c) => acc += scale * c.to_bigint(),
                ConstIntAffineExpr::Var(_) => return None,
                ConstIntAffineExpr::Add(a, b) => {
                    stack.push((b, scale.clone()));
                    stack.push((a, scale));
                }
                ConstIntAffineExpr::Sub(a, b) => {
                    stack.push((b, -scale.clone()));
                    stack.push((a, scale));
                }
                ConstIntAffineExpr::Smul(c, a) => {
                    stack.push((a, scale * c.to_bigint()));
                }
            }
        }
        Some(ExactInt::from_bigint(acc))
    }

    pub fn has_var0(&self) -> bool {
        let mut vars = BTreeMap::new();
        let mut dummy_const = BigInt::from(0);
        self.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
        vars.get(&0).is_some_and(|c| !c.is_zero())
    }

    pub fn has_outer_vars(&self) -> bool {
        let mut vars = BTreeMap::new();
        let mut dummy_const = BigInt::from(0);
        self.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
        vars.iter().any(|(&v, c)| v >= 1 && !c.is_zero())
    }

    fn sort_key(&self) -> (Vec<(VarId, BigInt)>, BigInt) {
        let mut vars = BTreeMap::new();
        let mut const_term = BigInt::from(0);
        self.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut const_term);
        let nonzero: Vec<(VarId, BigInt)> =
            vars.into_iter().filter(|(_, c)| !c.is_zero()).collect();
        (nonzero, const_term)
    }

    pub fn canonicalize(&self) -> Result<Self, LiaCompileError> {
        let mut vars = BTreeMap::new();
        let mut const_term = BigInt::from(0);
        self.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut const_term);
        let max_i128 = BigInt::from(i128::MAX);
        let mut acc = ConstIntAffineExpr::Const(ExactInt::from_bigint(const_term));
        for (v, c) in vars {
            if c.is_zero() {
                continue;
            }
            if c.abs() > max_i128 {
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
            let c_i128 = i128::try_from(&c).map_err(|_| LiaCompileError::ModulusPeriodOverflow)?;
            let term = Self::smul_s(ExactInt::from_i128(c_i128), ConstIntAffineExpr::Var(v));
            acc = Self::add_s(term, acc);
        }
        Ok(acc)
    }

    fn collect_bigint_coeffs(
        &self,
        scale: BigInt,
        vars: &mut BTreeMap<VarId, BigInt>,
        const_term: &mut BigInt,
    ) {
        if scale.is_zero() {
            return;
        }
        let mut stack = vec![(self, scale)];
        while let Some((node, sc)) = stack.pop() {
            if sc.is_zero() {
                continue;
            }
            match node {
                ConstIntAffineExpr::Const(c) => {
                    *const_term += sc * c.to_bigint();
                }
                ConstIntAffineExpr::Var(v) => {
                    *vars.entry(*v).or_insert_with(|| BigInt::from(0)) += sc;
                }
                ConstIntAffineExpr::Add(a, b) => {
                    stack.push((b, sc.clone()));
                    stack.push((a, sc));
                }
                ConstIntAffineExpr::Sub(a, b) => {
                    stack.push((b, -sc.clone()));
                    stack.push((a, sc));
                }
                ConstIntAffineExpr::Smul(c, a) => {
                    stack.push((a, sc * c.to_bigint()));
                }
            }
        }
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ConstIntAffineExpr::Const(_) => {}
                ConstIntAffineExpr::Var(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                ConstIntAffineExpr::Add(a, b) | ConstIntAffineExpr::Sub(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
                ConstIntAffineExpr::Smul(_, a) => stack.push(a),
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> Option<ExactInt> {
        lia_eval_affine_checked(self, env)
    }

    pub fn subst_zero(&self, z: &ConstIntAffineExpr) -> Self {
        enum Op<'a> {
            Enter(&'a ConstIntAffineExpr),
            ExitAdd,
            ExitSub,
            ExitSmul(ExactInt),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ConstIntAffineExpr> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ConstIntAffineExpr::Const(c) => {
                        vals.push(ConstIntAffineExpr::Const(c.clone()));
                    }
                    ConstIntAffineExpr::Var(0) => vals.push(z.clone()),
                    ConstIntAffineExpr::Var(k) => vals.push(ConstIntAffineExpr::Var(*k - 1)),
                    ConstIntAffineExpr::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstIntAffineExpr::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstIntAffineExpr::Smul(c, a) => {
                        ops.push(Op::ExitSmul(c.clone()));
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
                Op::ExitSmul(c) => {
                    let a = vals.pop().unwrap();
                    vals.push(Self::smul_s(c, a));
                }
            }
        }
        vals.pop().unwrap()
    }

    pub fn split_zero(&self) -> (ExactInt, ConstIntAffineExpr) {
        enum Op<'a> {
            Enter(&'a ConstIntAffineExpr),
            ExitAdd,
            ExitSub,
            ExitSmul(ExactInt),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<(ExactInt, ConstIntAffineExpr)> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ConstIntAffineExpr::Const(c) => {
                        vals.push((ExactInt::zero(), ConstIntAffineExpr::Const(c.clone())));
                    }
                    ConstIntAffineExpr::Var(0) => {
                        vals.push((ExactInt::one(), ConstIntAffineExpr::Const(ExactInt::zero())));
                    }
                    ConstIntAffineExpr::Var(k) => {
                        vals.push((ExactInt::zero(), ConstIntAffineExpr::Var(*k - 1)));
                    }
                    ConstIntAffineExpr::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstIntAffineExpr::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstIntAffineExpr::Smul(c, a) => {
                        ops.push(Op::ExitSmul(c.clone()));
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
                Op::ExitSmul(c) => {
                    let (ca, r) = vals.pop().unwrap();
                    vals.push((c.mul(&ca), Self::smul_s(c, r)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

verus! {

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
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

} // verus!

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
                let norm = ConstIntAffineExpr::Sub(Box::new(l), Box::new(r)).canonicalize()?;
                Ok(Some(ConstIntAtom::Cmp {
                    op: *op,
                    lhs: norm,
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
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
                    expr: e.canonicalize()?,
                    modulus: *modulus,
                    rem: rem.clone(),
                }))
            }
        }
    }

    pub fn canonicalize(&self) -> Result<Self, LiaCompileError> {
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let diff = ConstIntAffineExpr::Sub(Box::new(lhs.clone()), Box::new(rhs.clone()))
                    .canonicalize()?;
                Ok(ConstIntAtom::Cmp {
                    op: *op,
                    lhs: diff,
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                })
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return Err(LiaCompileError::InvalidModulus);
                }
                Ok(ConstIntAtom::Congr {
                    expr: expr.canonicalize()?,
                    modulus: *modulus,
                    rem: rem.clone(),
                })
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
        let mut vars = BTreeMap::new();
        let mut dummy_const = BigInt::from(0);
        match self {
            ConstIntAtom::Cmp { lhs, rhs, .. } => {
                lhs.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
                rhs.collect_bigint_coeffs(BigInt::from(-1), &mut vars, &mut dummy_const);
            }
            ConstIntAtom::Congr { expr, .. } => {
                expr.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
            }
        }
        vars.get(&0).is_some_and(|c| !c.is_zero())
    }

    fn has_outer_vars(&self) -> bool {
        let mut vars = BTreeMap::new();
        let mut dummy_const = BigInt::from(0);
        match self {
            ConstIntAtom::Cmp { lhs, rhs, .. } => {
                lhs.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
                rhs.collect_bigint_coeffs(BigInt::from(-1), &mut vars, &mut dummy_const);
            }
            ConstIntAtom::Congr { expr, .. } => {
                expr.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
            }
        }
        vars.iter().any(|(&v, c)| v >= 1 && !c.is_zero())
    }

    fn is_wf(&self) -> bool {
        match self {
            ConstIntAtom::Cmp { .. } => true,
            ConstIntAtom::Congr { modulus, .. } => *modulus > 0,
        }
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        match self {
            ConstIntAtom::Cmp { lhs, rhs, .. } => lhs
                .min_env_len_at_u128(depth)
                .max(rhs.min_env_len_at_u128(depth)),
            ConstIntAtom::Congr { expr, .. } => expr.min_env_len_at_u128(depth),
        }
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn min_outer_env_len(&self) -> usize {
        self.min_env_len_at_u128(1)
    }

    pub fn eval_int(&self, env: &[ExactInt]) -> Option<bool> {
        lia_eval_const_atom(self, env)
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

    pub fn linearize(&self, env: &[ExactInt]) -> Option<BoolLIA> {
        if !self.is_wf() || env.len() < self.min_outer_env_len() {
            return None;
        }
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let (la, lb) = lhs.split_zero();
                let (ra, rb) = rhs.split_zero();
                Some(BoolLIA::Cmp(LinearIntAtom1D {
                    a: la.sub(&ra),
                    b: rb.eval_int(env)?.sub(&lb.eval_int(env)?),
                    op: *op,
                }))
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let (ea, eb) = expr.split_zero();
                Some(BoolLIA::Congr(CongrIntAtom1D {
                    a: ea,
                    b: eb.eval_int(env)?,
                    modulus: *modulus,
                    rem: rem.clone(),
                }))
            }
        }
    }
}

pub enum QFIntFormula {
    Atom(ConstIntAtom),
    Neg(Box<QFIntFormula>),
    Conj(Box<QFIntFormula>, Box<QFIntFormula>),
    Disj(Box<QFIntFormula>, Box<QFIntFormula>),
}

fn trivial_qf_int_leaf() -> QFIntFormula {
    QFIntFormula::Atom(ConstIntAtom::Cmp {
        op: CmpOp::Eq,
        lhs: ConstIntAffineExpr::Var(0),
        rhs: ConstIntAffineExpr::Var(0),
    })
}

impl_iter_ast! {
    ty: QFIntFormula,
    eq: true,
    dummy: trivial_qf_int_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

verus! {

// The ordinary iterative AST clone uses this derive. The verified ray
// traversal borrows the formula and needs no Clone specification.
#[verifier::allow(autoderive_clone_without_spec)]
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

enum UnitIntFormula {
    Atom(UnitIntAtom),
    Neg(Box<UnitIntFormula>),
    Conj(Box<UnitIntFormula>, Box<UnitIntFormula>),
    Disj(Box<UnitIntFormula>, Box<UnitIntFormula>),
}

// A block of same-direction unit inequalities is true sufficiently far
// along one ray, even when restricted to multiples of the scaling factor.
// No cut enumeration or symbolic disjunction is needed for such a block.
spec fn unit_holds(f: UnitIntFormula, env: Seq<int>, z: int) -> bool
    decreases f,
{
    match f {
        UnitIntFormula::Atom(UnitIntAtom::UnitCmp { op, g }) =>
            cmp_eval_int_spec(op, z + presburger_eval_affine(g, env), 0),
        UnitIntFormula::Atom(UnitIntAtom::FreeCmp { op, g }) =>
            cmp_eval_int_spec(op, presburger_eval_affine(g, env), 0),
        UnitIntFormula::Atom(UnitIntAtom::UnitCongr { g, m, rem }) =>
            m > 0 && (z + presburger_eval_affine(g, env)) % (m as int) == rem.view_int() % (m as int),
        UnitIntFormula::Atom(UnitIntAtom::FreeCongr { g, m, rem }) =>
            m > 0 && presburger_eval_affine(g, env) % (m as int) == rem.view_int() % (m as int),
        UnitIntFormula::Neg(p) => !unit_holds(*p, env, z),
        UnitIntFormula::Conj(p,q) => unit_holds(*p, env, z) && unit_holds(*q, env, z),
        UnitIntFormula::Disj(p,q) => unit_holds(*p, env, z) || unit_holds(*q, env, z),
    }
}

spec fn unit_one_sided(f: UnitIntFormula, up: bool) -> bool
    decreases f,
{
    match f {
        UnitIntFormula::Atom(UnitIntAtom::UnitCmp { op, .. }) => match op {
            CmpOp::Gt | CmpOp::Ge => up,
            CmpOp::Lt | CmpOp::Le => !up,
            CmpOp::Ne => true,
            CmpOp::Eq => false,
        },
        UnitIntFormula::Conj(p,q) | UnitIntFormula::Disj(p,q) =>
            unit_one_sided(*p,up) && unit_one_sided(*q,up),
        _ => false,
    }
}

spec fn unit_threshold(f: UnitIntFormula, env: Seq<int>) -> int
    decreases f,
{
    match f {
        UnitIntFormula::Atom(UnitIntAtom::UnitCmp { g, .. }) => {
            let a = presburger_eval_affine(g, env);
            if a < 0 { 1 - a } else { 1 + a }
        },
        UnitIntFormula::Conj(p,q) | UnitIntFormula::Disj(p,q) =>
            unit_threshold(*p,env) + unit_threshold(*q,env),
        _ => 0,
    }
}

proof fn lemma_unit_ray(f: UnitIntFormula, env: Seq<int>, up: bool, z: int)
    requires unit_one_sided(f,up),
    ensures
        unit_threshold(f,env) > 0,
        (if up { z } else { -z }) >= unit_threshold(f,env) ==> unit_holds(f,env,z),
    decreases f,
{
    match f {
        UnitIntFormula::Conj(p,q) | UnitIntFormula::Disj(p,q) => {
            lemma_unit_ray(*p,env,up,z);
            lemma_unit_ray(*q,env,up,z);
        },
        _ => {},
    }
}

spec fn unit_has_multiple(f: UnitIntFormula, env: Seq<int>, m: int) -> bool {
    exists|k: int| #[trigger] unit_holds(f,env,k*m)
}

proof fn lemma_unit_multiple(f: UnitIntFormula, up: bool, m: int)
    requires unit_one_sided(f,up), m > 0,
    ensures forall|env: Seq<int>| #[trigger] unit_has_multiple(f,env,m),
{
    assert forall|env: Seq<int>| #[trigger] unit_has_multiple(f,env,m) by {
        let r = unit_threshold(f,env);
        let k = if up { r } else { -r };
        lemma_unit_ray(f,env,up,k*m);
        assert((if up { k*m } else { -(k*m) }) >= r) by (nonlinear_arith)
            requires m >= 1, r > 0, k == if up { r } else { -r };
        assert(unit_holds(f,env,k*m));
    }
}

spec fn unit_size(f: UnitIntFormula) -> nat
    decreases f,
{
    match f {
        UnitIntFormula::Conj(p,q) | UnitIntFormula::Disj(p,q) => 1 + unit_size(*p) + unit_size(*q),
        _ => 1,
    }
}

spec fn unit_pending(stack: Seq<&UnitIntFormula>, up: bool) -> bool
    decreases stack.len(),
{
    stack.len() == 0 || (unit_one_sided(*stack.last(),up) && unit_pending(stack.drop_last(),up))
}

spec fn unit_work(stack: Seq<&UnitIntFormula>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 } else { unit_size(*stack.last()) + unit_work(stack.drop_last()) }
}

proof fn unit_push(stack: Seq<&UnitIntFormula>, f: &UnitIntFormula, up: bool)
    ensures
        unit_pending(stack.push(f),up) == (unit_one_sided(*f,up) && unit_pending(stack,up)),
        unit_work(stack.push(f)) == unit_work(stack) + unit_size(*f),
{
    assert(stack.push(f).drop_last() =~= stack);
}

fn unit_ray(f: &UnitIntFormula, up: bool) -> (ok: bool)
    ensures ok == unit_one_sided(*f,up),
{
    let mut work = Vec::new();
    proof { unit_push(work@,f,up); }
    work.push(f);
    while work.len() > 0
        invariant unit_pending(work@,up) == unit_one_sided(*f,up),
        decreases unit_work(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        assert(node == before.last());
        assert(work@ == before.drop_last());
        match node {
            UnitIntFormula::Atom(UnitIntAtom::UnitCmp { op, .. }) => {
                let holds = match op {
                    CmpOp::Gt | CmpOp::Ge => up,
                    CmpOp::Lt | CmpOp::Le => !up,
                    CmpOp::Ne => true,
                    CmpOp::Eq => false,
                };
                if !holds { return false; }
            },
            UnitIntFormula::Conj(p,q) | UnitIntFormula::Disj(p,q) => {
                proof {
                    unit_push(work@,&**q,up);
                    unit_push(work@.push(&**q),&**p,up);
                }
                work.push(&**q);
                work.push(&**p);
            },
            _ => return false,
        }
    }
    true
}

fn unit_has_unbounded_solution(f: &UnitIntFormula, scale: usize) -> (ok: bool)
    ensures ok ==> forall|env: Seq<int>| #[trigger] unit_has_multiple(*f,env,scale as int),
{
    if scale == 0 || scale > MAX_LIA_ENUM_PERIOD { return false; }
    if unit_ray(f,true) {
        proof { lemma_unit_multiple(*f,true,scale as int); }
        true
    } else if unit_ray(f,false) {
        proof { lemma_unit_multiple(*f,false,scale as int); }
        true
    } else {
        false
    }
}

} // verus!

fn trivial_unit_int_leaf() -> UnitIntFormula {
    UnitIntFormula::Atom(UnitIntAtom::FreeCmp {
        op: CmpOp::Eq,
        g: ConstIntAffineExpr::Var(0),
    })
}

impl_iter_ast! {
    ty: UnitIntFormula,
    eq: false,
    dummy: trivial_unit_int_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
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
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<UnitIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => {
                        vals.push(UnitIntFormula::Atom(UnitIntAtom::scale(lcm_coeff, a)?));
                    }
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(UnitIntFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(UnitIntFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(UnitIntFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    fn subst(&self, t: &ConstIntAffineExpr) -> QFIntFormula {
        enum Op<'a> {
            Enter(&'a UnitIntFormula),
            ExitNeg,
            AfterConjLeft(&'a UnitIntFormula),
            ExitConj,
            AfterDisjLeft(&'a UnitIntFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    UnitIntFormula::Atom(u) => {
                        let a = u.subst(t);
                        if let Some(b) = a.try_eval_const() {
                            vals.push(QFIntFormula::from_bool(b));
                        } else {
                            vals.push(QFIntFormula::Atom(a));
                        }
                    }
                    UnitIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    UnitIntFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    UnitIntFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(qf_neg_folded(p));
                }
                Op::AfterConjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(false) {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_conj_folded(p, q));
                }
                Op::AfterDisjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(true) {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_disj_folded(p, q));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn collect_cuts(&self, out: &mut Vec<ConstIntAffineExpr>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                UnitIntFormula::Atom(UnitIntAtom::UnitCmp { g, .. }) => {
                    out.push(ConstIntAffineExpr::sub_s(
                        ConstIntAffineExpr::Const(ExactInt::zero()),
                        g.clone(),
                    ));
                }
                UnitIntFormula::Atom(_) => {}
                UnitIntFormula::Neg(p) => stack.push(p),
                UnitIntFormula::Conj(p, q) | UnitIntFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    fn period(&self, include_free: bool) -> Option<usize> {
        let mut acc = 1usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                UnitIntFormula::Atom(UnitIntAtom::UnitCongr { m, .. }) => {
                    acc = lcm_checked_usize(acc, *m)?;
                }
                UnitIntFormula::Atom(UnitIntAtom::FreeCongr { m, .. }) if include_free => {
                    acc = lcm_checked_usize(acc, *m)?;
                }
                UnitIntFormula::Atom(_) => {}
                UnitIntFormula::Neg(p) => stack.push(p),
                UnitIntFormula::Conj(p, q) | UnitIntFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        Some(acc)
    }
}

fn qf_neg_folded(mut p: QFIntFormula) -> QFIntFormula {
    match p.as_const_bool_shallow() {
        Some(b) => QFIntFormula::from_bool(!b),
        None => match &mut p {
            QFIntFormula::Neg(inner) => std::mem::replace(inner.as_mut(), trivial_qf_int_leaf()),
            _ => QFIntFormula::Neg(Box::new(p)),
        },
    }
}

fn qf_conj_folded(p: QFIntFormula, q: QFIntFormula) -> QFIntFormula {
    match p.as_const_bool_shallow() {
        Some(false) => return QFIntFormula::falsum(),
        Some(true) => {
            return match q.as_const_bool_shallow() {
                Some(b) => QFIntFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool_shallow() {
        Some(false) => QFIntFormula::falsum(),
        Some(true) => p,
        None => QFIntFormula::Conj(Box::new(p), Box::new(q)),
    }
}

fn qf_disj_folded(p: QFIntFormula, q: QFIntFormula) -> QFIntFormula {
    match p.as_const_bool_shallow() {
        Some(true) => return QFIntFormula::verum(),
        Some(false) => {
            return match q.as_const_bool_shallow() {
                Some(b) => QFIntFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool_shallow() {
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
        match f.as_const_bool_shallow() {
            Some(true) => return QFIntFormula::verum(),
            Some(false) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFIntFormula::falsum()
    } else {
        reduce_balanced(items, qf_disj_folded)
    }
}

fn and_all_int(iter: impl Iterator<Item = QFIntFormula>) -> QFIntFormula {
    let mut items = Vec::new();
    for f in iter {
        match f.as_const_bool_shallow() {
            Some(false) => return QFIntFormula::falsum(),
            Some(true) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFIntFormula::verum()
    } else {
        reduce_balanced(items, qf_conj_folded)
    }
}

// This is a strategy threshold for a single vector of disjuncts, in bytes.
// A successful reservation on an overcommitting host does not imply that
// the vector (let alone the substituted trees) will fit in physical memory.
// Public symbolic elimination still constructs a formula, without this hint.
const EAGER_PAIR_BYTES: usize = 16 * 1024 * 1024;

// Keep arithmetic errors, invalid moduli and unsupported periods distinct
// from the choice to stream and from an actual storage failure.
enum ProjectionFailure {
    Compile(LiaCompileError),
    CandidateStorage,
    PreferStream,
}

impl From<LiaCompileError> for ProjectionFailure {
    fn from(error: LiaCompileError) -> Self {
        Self::Compile(error)
    }
}

impl ProjectionFailure {
    fn public_error(self) -> LiaCompileError {
        match self {
            Self::Compile(error) => error,
            Self::PreferStream | Self::CandidateStorage => LiaCompileError::ModulusPeriodOverflow,
        }
    }
}

#[derive(Default)]
struct CooperCursor {
    residue: usize,
    cut: usize,
    offset: usize,
}

struct CooperCandidates {
    psi: UnitIntFormula,
    cuts: Vec<ConstIntAffineExpr>,
    period: usize,
    twice_period: usize,
}

impl CooperCandidates {
    fn new(scaled: UnitIntFormula, lcm_coeff: usize) -> Result<Self, LiaCompileError> {
        let div_cond = UnitIntFormula::Atom(UnitIntAtom::UnitCongr {
            g: ConstIntAffineExpr::Const(ExactInt::zero()),
            m: lcm_coeff,
            rem: ExactInt::zero(),
        });
        let psi = UnitIntFormula::Conj(Box::new(div_cond), Box::new(scaled));
        let period = psi
            .period(false)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        if period > MAX_LIA_ENUM_PERIOD {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        let mut raw_cuts = Vec::new();
        psi.collect_cuts(&mut raw_cuts);
        let mut keyed_cuts = Vec::with_capacity(raw_cuts.len());
        for c in raw_cuts {
            let norm_c = c.canonicalize()?;
            let key = norm_c.sort_key();
            keyed_cuts.push((key, norm_c));
        }
        keyed_cuts.sort_by(|a, b| a.0.cmp(&b.0));
        keyed_cuts.dedup_by(|a, b| a.0 == b.0);
        let cuts: Vec<ConstIntAffineExpr> = keyed_cuts.into_iter().map(|(_, c)| c).collect();

        let twice_period = period
            .checked_mul(2)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        Ok(Self { psi, cuts, period, twice_period })
    }

    // Both consumers use the base residues and the inclusive [-M, M]
    // cut neighborhoods, including the scaling divisibility constraint.
    fn next_substitution(&self, cursor: &mut CooperCursor) -> Option<QFIntFormula> {
        let term = if cursor.residue < self.period {
            let raw = ExactInt::from_usize(cursor.residue);
            cursor.residue += 1;
            ConstIntAffineExpr::Const(raw)
        } else {
            let cut = self.cuts.get(cursor.cut)?;
            let offset = ExactInt::from_usize(cursor.offset);
            let delta = offset.sub(&ExactInt::from_usize(self.period));
            if cursor.offset == self.twice_period {
                cursor.cut += 1;
                cursor.offset = 0;
            } else {
                cursor.offset += 1;
            }
            ConstIntAffineExpr::add_s(cut.clone(), ConstIntAffineExpr::Const(delta))
        };
        Some(self.psi.subst(&term))
    }

    fn substitutions(&self) -> impl Iterator<Item = QFIntFormula> + '_ {
        let mut cursor = CooperCursor::default();
        std::iter::from_fn(move || self.next_substitution(&mut cursor))
    }

    fn materialize(&self, eager_bytes: usize) -> Result<QFIntFormula, ProjectionFailure> {
        let total = self.twice_period.checked_add(1)
            .and_then(|width| self.cuts.len().checked_mul(width))
            .and_then(|count| self.period.checked_add(count))
            .ok_or(ProjectionFailure::CandidateStorage)?;
        if eager_bytes != usize::MAX && total > eager_bytes / std::mem::size_of::<QFIntFormula>() {
            return Err(ProjectionFailure::PreferStream);
        }
        let mut disjuncts = Vec::new();
        // try_reserve_exact also checks the byte size and isize::MAX limit.
        disjuncts.try_reserve_exact(total)
            .map_err(|_| ProjectionFailure::CandidateStorage)?;
        for sub in self.substitutions() {
            match sub.as_const_bool_shallow() {
                Some(true) => return Ok(QFIntFormula::verum()),
                Some(false) => {}
                None => disjuncts.push(sub),
            }
        }
        Ok(or_all_int(disjuncts.into_iter()))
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

    /// Strict `O(1)` shallow check for bottom-up folded `QFIntFormula` trees: matches only
    /// leaf `ConstIntAtom` expressions whose operands are directly `ConstIntAffineExpr::Const(_)`,
    /// never traversing `Add`/`Sub`/`Smul`/`Neg`/`Conj`/`Disj` subtrees.
    #[inline]
    pub fn as_const_bool_shallow(&self) -> Option<bool> {
        match self {
            QFIntFormula::Atom(ConstIntAtom::Cmp {
                op,
                lhs: ConstIntAffineExpr::Const(a),
                rhs: ConstIntAffineExpr::Const(b),
            }) => Some(cmp_eval_int(*op, a, b)),
            QFIntFormula::Atom(ConstIntAtom::Congr {
                expr: ConstIntAffineExpr::Const(v),
                modulus,
                rem,
            }) => {
                if *modulus == 0 {
                    None
                } else {
                    let m = ExactInt::from_usize(*modulus);
                    let (_, r1) = v.div_rem_euclid_pos(&m);
                    let (_, r2) = rem.div_rem_euclid_pos(&m);
                    Some(r1.eq_int(&r2))
                }
            }
            _ => None,
        }
    }

    pub fn as_const_bool(&self) -> Option<bool> {
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            AfterConjLeft(&'a QFIntFormula),
            ExitConj,
            AfterDisjLeft(&'a QFIntFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Option<bool>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => vals.push(a.try_eval_const()),
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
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

    fn has_var0(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFIntFormula::Atom(a) => {
                    if a.has_var0() {
                        return true;
                    }
                }
                QFIntFormula::Neg(p) => stack.push(p),
                QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        false
    }

    fn has_outer_vars(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFIntFormula::Atom(a) => {
                    if a.has_outer_vars() {
                        return true;
                    }
                }
                QFIntFormula::Neg(p) => stack.push(p),
                QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        false
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFIntFormula::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                QFIntFormula::Neg(p) => stack.push(p),
                QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => {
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

    pub fn eval_int(&self, env: &[ExactInt]) -> Option<bool> {
        if env.len() < self.min_env_len() {
            return None;
        }
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            AfterConjLeft(&'a QFIntFormula),
            AfterDisjLeft(&'a QFIntFormula),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => vals.push(a.eval_int(env)?),
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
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

    pub fn subst_zero(&self, z: &ConstIntAffineExpr) -> Self {
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            AfterConjLeft(&'a QFIntFormula),
            ExitConj,
            AfterDisjLeft(&'a QFIntFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => {
                        let s = a.subst_zero(z);
                        if let Some(b) = s.try_eval_const() {
                            vals.push(QFIntFormula::from_bool(b));
                        } else {
                            vals.push(QFIntFormula::Atom(s));
                        }
                    }
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(qf_neg_folded(p));
                }
                Op::AfterConjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(false) {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_conj_folded(p, q));
                }
                Op::AfterDisjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(true) {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_disj_folded(p, q));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn coeff_lcm(&self) -> Result<usize, LiaCompileError> {
        let mut acc = 1usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFIntFormula::Atom(a) => {
                    let c = match a {
                        ConstIntAtom::Cmp { lhs, rhs, .. } => {
                            lhs.split_zero().0.sub(&rhs.split_zero().0)
                        }
                        ConstIntAtom::Congr { expr, .. } => expr.split_zero().0,
                    };
                    if !c.is_zero() {
                        let cu = c
                            .abs_int()
                            .try_to_usize()
                            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                        acc = lcm_checked_usize(acc, cu)
                            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    }
                }
                QFIntFormula::Neg(p) => stack.push(p),
                QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        Ok(acc)
    }

    fn collect_conj_spine<'a>(&'a self, out: &mut Vec<&'a QFIntFormula>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            if let QFIntFormula::Conj(p, q) = node {
                stack.push(q);
                stack.push(p);
            } else {
                out.push(node);
            }
        }
    }

    fn extract_cmp_from_factor(
        f: &QFIntFormula,
    ) -> Option<(CmpOp, &ConstIntAffineExpr, &ConstIntAffineExpr)> {
        match f {
            QFIntFormula::Atom(ConstIntAtom::Cmp { op, lhs, rhs }) => Some((*op, lhs, rhs)),
            QFIntFormula::Neg(inner) => match inner.as_ref() {
                QFIntFormula::Atom(ConstIntAtom::Cmp { op, lhs, rhs }) => {
                    let neg_op = match op {
                        CmpOp::Eq => CmpOp::Ne,
                        CmpOp::Ne => CmpOp::Eq,
                        CmpOp::Lt => CmpOp::Ge,
                        CmpOp::Le => CmpOp::Gt,
                        CmpOp::Gt => CmpOp::Le,
                        CmpOp::Ge => CmpOp::Lt,
                    };
                    Some((neg_op, lhs, rhs))
                }
                _ => None,
            },
            _ => None,
        }
    }

    #[inline(never)]
    fn subst_scaled_var0_atom(
        atom_in: &ConstIntAtom,
        abs_c_ex: &ExactInt,
        rhs_for_abs_c_z: &ConstIntAffineExpr,
    ) -> Result<QFIntFormula, LiaCompileError> {
        let zero = ConstIntAffineExpr::Const(ExactInt::zero());
        match atom_in {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                let (la, lb) = lhs.split_zero();
                let (ra, rb) = rhs.split_zero();
                let d = la.sub(&ra);
                let s = ConstIntAffineExpr::sub_s(lb, rb);
                let new_lhs = if d.is_zero() {
                    s.canonicalize()?
                } else {
                    let g = bigint_gcd(d.to_bigint(), abs_c_ex.to_bigint());
                    let d_p_big = d.to_bigint() / &g;
                    let c_p_big = abs_c_ex.to_bigint() / &g;
                    let max_i128 = BigInt::from(i128::MAX);
                    if d_p_big.abs() > max_i128 || c_p_big > max_i128 {
                        return Err(LiaCompileError::ModulusPeriodOverflow);
                    }
                    let d_p = ExactInt::from_bigint(d_p_big);
                    let c_p = ExactInt::from_bigint(c_p_big);
                    ConstIntAffineExpr::add_s(
                        ConstIntAffineExpr::smul_s(d_p, rhs_for_abs_c_z.clone()),
                        ConstIntAffineExpr::smul_s(c_p, s),
                    )
                    .canonicalize()?
                };
                let atom = ConstIntAtom::Cmp {
                    op: *op,
                    lhs: new_lhs,
                    rhs: zero,
                };
                Ok(match atom.try_eval_const() {
                    Some(b) => QFIntFormula::from_bool(b),
                    None => QFIntFormula::Atom(atom),
                })
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                if *modulus == 0 {
                    return Err(LiaCompileError::InvalidModulus);
                }
                let (d, s) = expr.split_zero();
                let atom = if d.is_zero() {
                    ConstIntAtom::Congr {
                        expr: s.canonicalize()?,
                        modulus: *modulus,
                        rem: rem.clone(),
                    }
                } else {
                    let g = bigint_gcd(d.to_bigint(), abs_c_ex.to_bigint());
                    let d_p_big = d.to_bigint() / &g;
                    let c_p_big = abs_c_ex.to_bigint() / &g;
                    let max_i128 = BigInt::from(i128::MAX);
                    if d_p_big.abs() > max_i128 || c_p_big > max_i128 {
                        return Err(LiaCompileError::ModulusPeriodOverflow);
                    }
                    let c_p_usize = usize::try_from(&c_p_big)
                        .map_err(|_| LiaCompileError::ModulusPeriodOverflow)?;
                    let scaled_mod = c_p_usize
                        .checked_mul(*modulus)
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    if scaled_mod > MAX_LIA_ENUM_PERIOD {
                        return Err(LiaCompileError::ModulusPeriodOverflow);
                    }
                    let d_p = ExactInt::from_bigint(d_p_big);
                    let c_p = ExactInt::from_bigint(c_p_big);
                    let new_expr = ConstIntAffineExpr::add_s(
                        ConstIntAffineExpr::smul_s(d_p, rhs_for_abs_c_z.clone()),
                        ConstIntAffineExpr::smul_s(c_p.clone(), s),
                    )
                    .canonicalize()?;
                    let m_ex = ExactInt::from_usize(scaled_mod);
                    let (_, norm_rem) = c_p.mul(rem).div_rem_euclid_pos(&m_ex);
                    ConstIntAtom::Congr {
                        expr: new_expr,
                        modulus: scaled_mod,
                        rem: norm_rem,
                    }
                };
                Ok(match atom.try_eval_const() {
                    Some(b) => QFIntFormula::from_bool(b),
                    None => QFIntFormula::Atom(atom),
                })
            }
        }
    }

    fn subst_scaled_var0(
        f: &QFIntFormula,
        _abs_c: usize,
        abs_c_ex: &ExactInt,
        rhs_for_abs_c_z: &ConstIntAffineExpr,
    ) -> Result<QFIntFormula, LiaCompileError> {
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            AfterConjLeft(&'a QFIntFormula),
            ExitConj,
            AfterDisjLeft(&'a QFIntFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(atom_in) => {
                        vals.push(Self::subst_scaled_var0_atom(
                            atom_in,
                            abs_c_ex,
                            rhs_for_abs_c_z,
                        )?);
                    }
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(qf_neg_folded(p));
                }
                Op::AfterConjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(false) {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_conj_folded(p, q));
                }
                Op::AfterDisjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(true) {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_disj_folded(p, q));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    /// Period-free single-point exact Gaussian substitution (with GCD normalization in
    /// [`Self::subst_scaled_var0`]) when the top-level conjunction spine contains a non-degenerate
    /// equality `c * Var(0) + rest = 0` (`c != 0`) or complementary pair `P <= 0 ∧ P >= 0`.
    /// Finding explicit `Eq` scans `O(|F|)` factors; complementary proportional-inequality pair
    /// detection searches up to `O(|F|^2 * |V|)` pairs; substituting `RHS` into remaining factors
    /// emits worst-case `O(|F| * (|S| + |RHS|))` AST size and `O(|F| * (|S| + |RHS|) log |V|)`
    /// canonicalization time via ordered `BTreeMap` variable-key merging (avoiding Cooper `0..period` enumeration).
    fn try_elim_one_point_eq(&self) -> Result<Option<QFIntFormula>, LiaCompileError> {
        let mut factors = Vec::new();
        self.collect_conj_spine(&mut factors);

        // 1. Search direct `Eq` first, keeping the smallest `|c|` if multiple exist.
        let mut best_eq: Option<(usize, Option<usize>, ExactInt, ConstIntAffineExpr)> = None;
        struct BoundNorm {
            idx: usize,
            c: ExactInt,
            rest: ConstIntAffineExpr,
            /// Canonical `>= 0` vector `(vars, const_term)`.
            ge_vars: BTreeMap<VarId, BigInt>,
            ge_const: BigInt,
        }
        let mut ge_bounds: Vec<BoundNorm> = Vec::new();

        for (idx, f) in factors.iter().enumerate() {
            let Some((op, lhs, rhs)) = Self::extract_cmp_from_factor(f) else {
                continue;
            };
            let (la, lb) = lhs.split_zero();
            let (ra, rb) = rhs.split_zero();
            let c = la.sub(&ra);
            if c.is_zero() {
                continue;
            }
            let rest = ConstIntAffineExpr::sub_s(lb, rb);
            if op == CmpOp::Eq {
                let abs_new = c.abs_int();
                if best_eq
                    .as_ref()
                    .is_none_or(|(_, _, bc, _)| abs_new.lt_int(&bc.abs_int()))
                {
                    best_eq = Some((idx, None, c, rest));
                }
            } else if op == CmpOp::Le || op == CmpOp::Ge {
                let sign = if op == CmpOp::Ge {
                    BigInt::from(1)
                } else {
                    BigInt::from(-1)
                };
                let mut vars = BTreeMap::new();
                let mut const_term = BigInt::from(0);
                lhs.collect_bigint_coeffs(sign.clone(), &mut vars, &mut const_term);
                rhs.collect_bigint_coeffs(-sign, &mut vars, &mut const_term);
                vars.retain(|_, v| !v.is_zero());
                ge_bounds.push(BoundNorm {
                    idx,
                    c,
                    rest,
                    ge_vars: vars,
                    ge_const: const_term,
                });
            }
        }

        // 2. If no direct `Eq`, detect complementary pair `P >= 0 ∧ -P >= 0`.
        if best_eq.is_none() && ge_bounds.len() >= 2 {
            'outer: for i in 0..ge_bounds.len() {
                for j in (i + 1)..ge_bounds.len() {
                    let a = &ge_bounds[i];
                    let b = &ge_bounds[j];
                    let Some(ca0) = a.ge_vars.get(&0) else {
                        continue;
                    };
                    let Some(cb0) = b.ge_vars.get(&0) else {
                        continue;
                    };
                    if (ca0.is_positive() && cb0.is_positive())
                        || (ca0.is_negative() && cb0.is_negative())
                    {
                        continue;
                    }
                    let ka = cb0.abs();
                    let kb = ca0.abs();
                    if &ka * &a.ge_const + &kb * &b.ge_const != BigInt::from(0) {
                        continue;
                    }
                    let mut all_match = true;
                    for v in a.ge_vars.keys().chain(b.ge_vars.keys()) {
                        let va = a.ge_vars.get(v).cloned().unwrap_or_else(|| BigInt::from(0));
                        let vb = b.ge_vars.get(v).cloned().unwrap_or_else(|| BigInt::from(0));
                        if &ka * &va + &kb * &vb != BigInt::from(0) {
                            all_match = false;
                            break;
                        }
                    }
                    if all_match {
                        best_eq = Some((
                            a.idx,
                            Some(b.idx),
                            a.c.clone(),
                            a.rest.clone(),
                        ));
                        break 'outer;
                    }
                }
            }
        }

        let Some((drop_i, drop_j_opt, c, rest)) = best_eq else {
            return Ok(None);
        };

        let abs_c_ex = c.abs_int();
        if abs_c_ex.to_bigint() > BigInt::from(i128::MAX) {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        let abs_c = abs_c_ex
            .try_to_usize()
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let zero = ConstIntAffineExpr::Const(ExactInt::zero());
        let rhs_for_abs_c_z = if c.is_positive() {
            ConstIntAffineExpr::sub_s(zero.clone(), rest)
        } else {
            rest
        }
        .canonicalize()?;

        let mut out_conjuncts = Vec::with_capacity(factors.len());
        if abs_c > 1 {
            let div_atom = ConstIntAtom::Congr {
                expr: rhs_for_abs_c_z.clone(),
                modulus: abs_c,
                rem: ExactInt::zero(),
            };
            match div_atom.try_eval_const() {
                Some(false) => return Ok(Some(QFIntFormula::falsum())),
                Some(true) => {}
                None => out_conjuncts.push(QFIntFormula::Atom(div_atom)),
            }
        }

        for (k, f) in factors.iter().enumerate() {
            if k == drop_i || drop_j_opt == Some(k) {
                continue;
            }
            let sub = Self::subst_scaled_var0(f, abs_c, &abs_c_ex, &rhs_for_abs_c_z)?;
            match sub.as_const_bool_shallow() {
                Some(false) => return Ok(Some(QFIntFormula::falsum())),
                Some(true) => {}
                None => out_conjuncts.push(sub),
            }
        }

        Ok(Some(and_all_int(out_conjuncts.into_iter())))
    }

    pub fn canonicalize(&self) -> Result<Self, LiaCompileError> {
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            AfterConjLeft(&'a QFIntFormula),
            ExitConj,
            AfterDisjLeft(&'a QFIntFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => {
                        let ca = a.canonicalize()?;
                        vals.push(match ca.try_eval_const() {
                            Some(b) => QFIntFormula::from_bool(b),
                            None => QFIntFormula::Atom(ca),
                        });
                    }
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(qf_neg_folded(p));
                }
                Op::AfterConjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(false) {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_conj_folded(p, q));
                }
                Op::AfterDisjLeft(q) => {
                    if vals.last().unwrap().as_const_bool_shallow() != Some(true) {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_disj_folded(p, q));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    fn symbolic_elim_1_core_norm(
        norm: QFIntFormula,
        eager_bytes: usize,
    ) -> Result<QFIntFormula, ProjectionFailure> {
        if let Some(b) = norm.as_const_bool_shallow() {
            return Ok(QFIntFormula::from_bool(b));
        }
        if !norm.has_var0() {
            return Ok(norm.subst_zero(&ConstIntAffineExpr::Const(ExactInt::zero())));
        }
        if !norm.has_outer_vars() {
            let lra = norm
                .linearize(&[])
                .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
            let (sat, _) = tiered_lia_decide_1(&lra)?;
            return Ok(QFIntFormula::from_bool(sat));
        }
        if let Some(eq_elim) = norm.try_elim_one_point_eq()? {
            return Ok(eq_elim);
        }
        let lcm_coeff = norm.coeff_lcm()?;
        let scaled = UnitIntFormula::scale_formula(lcm_coeff, &norm)?;
        if unit_has_unbounded_solution(&scaled, lcm_coeff) {
            return Ok(QFIntFormula::verum());
        }
        CooperCandidates::new(scaled, lcm_coeff)?.materialize(eager_bytes)
    }

    // For ∃y. ¬∃z. P(z,y), all substitutions must fail at the SAME y.
    // Probe the original one-dimensional problem at that y. Never negate
    // individual existential decisions on unrelated outer witnesses.
    fn decide_alternating_pair(
        &self,
        candidates: &CooperCandidates,
    ) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        let decide_at = |y: &ExactInt| {
            let inner = self.linearize(std::slice::from_ref(y))
                .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
            tiered_lia_decide_1(&inner)
        };
        let (has_inner, mut last_tier) = decide_at(&ExactInt::zero())?;
        if !has_inner {
            return Ok((true, last_tier));
        }

        // Every substituted congruence retains its original scaled modulus.
        // Include constraints independent of z since they may still depend on y.
        let period = candidates.psi.period(true)
            .filter(|m| *m > 0 && *m <= MAX_LIA_ENUM_PERIOD)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        for k in 1..period {
            let (sat, tier) = decide_at(&ExactInt::from_usize(k))?;
            if !sat {
                return Ok((true, tier));
            }
            last_tier = tier;
        }
        // One singleton block at a time covers both tails and every gap
        // between consecutive cuts. Keep the cuts, never the substituted trees.
        let mut visited = BTreeSet::new();
        for sub in candidates.substitutions() {
            let outer = sub.linearize(&[]).ok_or(LiaCompileError::ModulusPeriodOverflow)?;
            for cut in outer.cuts_of() {
                if !visited.insert(cut.clone()) {
                    continue;
                }
                for y in crate::lia_rqc::try_build_lia_sample_points(&[cut], period)? {
                    let (sat, tier) = decide_at(&y)?;
                    if !sat {
                        return Ok((true, tier));
                    }
                    last_tier = tier;
                }
            }
        }
        Ok((false, last_tier))
    }

    // All remaining variables are existential. Distribute their quantifiers over
    // the Cooper disjunction as it is generated, keeping one branch per level.
    fn decide_streamed_existentials(
        formula: Self,
        variables: usize,
    ) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        enum Work {
            Matrix { formula: QFIntFormula, remaining: usize },
            Choices { candidates: CooperCandidates, cursor: CooperCursor, remaining: usize },
        }

        let mut work = vec![Work::Matrix { formula, remaining: variables }];
        let mut last_tier = LiaRqcTierUsed::Helly { probed_excl: false };
        let zero = ConstIntAffineExpr::Const(ExactInt::zero());
        while let Some(step) = work.pop() {
            match step {
                Work::Choices { candidates, mut cursor, remaining } => {
                    let Some(formula) = candidates.next_substitution(&mut cursor) else {
                        continue;
                    };
                    work.push(Work::Choices { candidates, cursor, remaining });
                    work.push(Work::Matrix { formula, remaining });
                }
                Work::Matrix { formula, remaining } => {
                    let formula = formula.canonicalize()?;
                    if let Some(value) = formula.as_const_bool_shallow() {
                        if value {
                            return Ok((true, last_tier));
                        }
                        continue;
                    }
                    if remaining <= 1 || !formula.has_outer_vars() {
                        let query = formula.linearize(&[])
                            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                        let (sat, tier) = tiered_lia_decide_1(&query)?;
                        if sat {
                            return Ok((true, tier));
                        }
                        last_tier = tier;
                        continue;
                    }
                    if !formula.has_var0() {
                        work.push(Work::Matrix {
                            formula: formula.subst_zero(&zero), remaining: remaining - 1,
                        });
                        continue;
                    }
                    // Separate a top-level disjunction before computing its
                    // period, as in the materializing eliminator.
                    let mut formula = formula;
                    if let Self::Disj(left, right) = &mut formula {
                        let left = std::mem::replace(left.as_mut(), trivial_qf_int_leaf());
                        let right = std::mem::replace(right.as_mut(), trivial_qf_int_leaf());
                        work.push(Work::Matrix { formula: right, remaining });
                        work.push(Work::Matrix { formula: left, remaining });
                        continue;
                    }
                    if let Some(reduced) = formula.try_elim_one_point_eq()? {
                        work.push(Work::Matrix { formula: reduced, remaining: remaining - 1 });
                        continue;
                    }
                    let scale = formula.coeff_lcm()?;
                    let scaled = UnitIntFormula::scale_formula(scale, &formula)?;
                    if unit_has_unbounded_solution(&scaled, scale) {
                        return Ok((true, last_tier));
                    }
                    let candidates = CooperCandidates::new(scaled, scale)?;
                    work.push(Work::Choices {
                        candidates, cursor: CooperCursor::default(), remaining: remaining - 1,
                    });
                }
            }
        }
        Ok((false, last_tier))
    }

    fn decide_streamed_pair(&self, negate_inner: bool) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        // Rebuild from the complete matrix. The factored form used by symbolic
        // elimination can leave guards that depend on the outer witness.
        let scale = self.coeff_lcm()?;
        let scaled = UnitIntFormula::scale_formula(scale, self)?;
        let candidates = CooperCandidates::new(scaled, scale)?;
        if negate_inner {
            return self.decide_alternating_pair(&candidates);
        }
        let mut last_tier = LiaRqcTierUsed::Helly { probed_excl: false };
        for sub in candidates.substitutions() {
            let outer = sub.canonicalize()?.linearize(&[])
                .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
            let (sat, tier) = tiered_lia_decide_1(&outer)?;
            if sat {
                return Ok((true, tier));
            }
            last_tier = tier;
        }
        Ok((false, last_tier))
    }

    fn symbolic_elim_1_norm(
        norm: QFIntFormula,
        eager_bytes: usize,
    ) -> Result<QFIntFormula, ProjectionFailure> {

        enum Op {
            Enter(ElimIntNode),
            DisjStep {
                remaining_rev: Vec<ElimIntNode>,
                acc: Vec<QFIntFormula>,
            },
            ExitConjWithFree(QFIntFormula),
        }

        let zero = ConstIntAffineExpr::Const(ExactInt::zero());
        let mut ops = vec![Op::Enter(ElimIntNode::from_qf(norm))];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(mut enode) => {
                    if let Some(b) = enode.const_val {
                        vals.push(QFIntFormula::from_bool(b));
                        continue;
                    }
                    if !enode.has_var0 {
                        vals.push(enode.into_qf().subst_zero(&zero));
                        continue;
                    }
                    match &mut enode.kind {
                        ElimIntKind::Disj(_, _) => {
                            let mut stack = vec![enode];
                            let mut branches_fwd = Vec::new();
                            while let Some(mut cur) = stack.pop() {
                                match &mut cur.kind {
                                    ElimIntKind::Disj(p, q) => {
                                        stack.push(std::mem::replace(
                                            q.as_mut(),
                                            ElimIntNode::dummy(),
                                        ));
                                        stack.push(std::mem::replace(
                                            p.as_mut(),
                                            ElimIntNode::dummy(),
                                        ));
                                    }
                                    _ => branches_fwd.push(cur),
                                }
                            }
                            if branches_fwd.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                branches_fwd.reverse();
                                let first = branches_fwd.pop().unwrap();
                                ops.push(Op::DisjStep {
                                    remaining_rev: branches_fwd,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(first));
                            }
                        }
                        ElimIntKind::Conj(_, _) => {
                            let mut factors = Vec::new();
                            ElimIntNode::collect_conj_spine(enode, &mut factors);
                            let mut free_qfs = Vec::new();
                            let mut dep_factors: Vec<ElimIntNode> = Vec::new();
                            let mut short_circuit_false = false;
                            for f in factors {
                                if !f.has_var0 {
                                    let shifted = f.into_qf().subst_zero(&zero);
                                    match shifted.as_const_bool_shallow() {
                                        Some(false) => {
                                            short_circuit_false = true;
                                            break;
                                        }
                                        Some(true) => {}
                                        None => free_qfs.push(shifted),
                                    }
                                } else {
                                    dep_factors.push(f);
                                }
                            }
                            if short_circuit_false {
                                vals.push(QFIntFormula::falsum());
                                continue;
                            }
                            let free_guard = and_all_int(free_qfs.into_iter());
                            if free_guard.as_const_bool_shallow() == Some(false) {
                                vals.push(QFIntFormula::falsum());
                                continue;
                            }
                            if dep_factors.is_empty() {
                                vals.push(free_guard);
                                continue;
                            }
                            if dep_factors.len() == 1 {
                                let only = dep_factors.pop().unwrap();
                                if matches!(only.kind, ElimIntKind::Disj(_, _)) {
                                    ops.push(Op::ExitConjWithFree(free_guard));
                                    ops.push(Op::Enter(only));
                                    continue;
                                }
                                let dep_elim = Self::symbolic_elim_1_core_norm(only.into_qf(), eager_bytes)?;
                                vals.push(qf_conj_folded(free_guard, dep_elim));
                            } else {
                                let core = and_all_int(
                                    dep_factors.into_iter().map(ElimIntNode::into_qf),
                                );
                                let dep_elim = Self::symbolic_elim_1_core_norm(core, eager_bytes)?;
                                vals.push(qf_conj_folded(free_guard, dep_elim));
                            }
                        }
                        ElimIntKind::Other(raw) => {
                            let taken = std::mem::replace(raw, trivial_qf_int_leaf());
                            vals.push(Self::symbolic_elim_1_core_norm(taken, eager_bytes)?);
                        }
                    }
                }
                Op::DisjStep {
                    mut remaining_rev,
                    mut acc,
                } => {
                    let e = vals.pop().unwrap();
                    if e.as_const_bool_shallow() == Some(true) {
                        vals.push(QFIntFormula::verum());
                        continue;
                    }
                    if e.as_const_bool_shallow() != Some(false) {
                        acc.push(e);
                    }
                    if let Some(next_br) = remaining_rev.pop() {
                        ops.push(Op::DisjStep { remaining_rev, acc });
                        ops.push(Op::Enter(next_br));
                    } else {
                        vals.push(or_all_int(acc.into_iter()));
                    }
                }
                Op::ExitConjWithFree(free_guard) => {
                    let dep_elim = vals.pop().unwrap();
                    vals.push(qf_conj_folded(free_guard, dep_elim));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    /// Symbolic single-variable Presburger elimination (`CRV.QFIntFormula.symbolicElimLia1`):
    /// distributes over exposed disjunctions, flattens & factors `Var(0)`-free conjuncts once,
    /// applies coefficient-LCM unit scaling, and substitutes `±M` cut neighborhoods without
    /// exponential CNF-to-DNF distribution.
    pub fn symbolic_elim_1(&self) -> Result<QFIntFormula, LiaCompileError> {
        let norm = self.canonicalize()?;
        Self::symbolic_elim_1_norm(norm, usize::MAX).map_err(ProjectionFailure::public_error)
    }

    pub fn symbolic_elim_many(&self, count: usize) -> Result<QFIntFormula, LiaCompileError> {
        let mut cur = self.clone();
        for _ in 0..count {
            cur = cur.symbolic_elim_1()?;
        }
        Ok(cur)
    }

    pub fn linearize(&self, env: &[ExactInt]) -> Option<BoolLIA> {
        if env.len() < self.min_outer_env_len() {
            return None;
        }
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolLIA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => vals.push(a.linearize(env)?),
                    QFIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(BoolLIA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLIA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLIA::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }
}

struct ElimIntNode {
    has_var0: bool,
    const_val: Option<bool>,
    kind: ElimIntKind,
}

enum ElimIntKind {
    Conj(Box<ElimIntNode>, Box<ElimIntNode>),
    Disj(Box<ElimIntNode>, Box<ElimIntNode>),
    Other(QFIntFormula),
}

impl_iter_elim_node! {
    node: ElimIntNode,
    kind: ElimIntKind,
    leaf_ty: QFIntFormula,
    dummy: ElimIntNode::dummy(),
    fields: [has_var0, const_val],
}

impl ElimIntNode {
    fn dummy() -> Self {
        Self {
            has_var0: false,
            const_val: None,
            kind: ElimIntKind::Other(trivial_qf_int_leaf()),
        }
    }

    fn from_qf(qf: QFIntFormula) -> Self {
        enum BuildOp {
            Enter(QFIntFormula),
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![BuildOp::Enter(qf)];
        let mut vals: Vec<ElimIntNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                BuildOp::Enter(mut cur) => match &mut cur {
                    QFIntFormula::Conj(p, q) => {
                        let l = std::mem::replace(p.as_mut(), trivial_qf_int_leaf());
                        let r = std::mem::replace(q.as_mut(), trivial_qf_int_leaf());
                        ops.push(BuildOp::ExitConj);
                        ops.push(BuildOp::Enter(r));
                        ops.push(BuildOp::Enter(l));
                    }
                    QFIntFormula::Disj(p, q) => {
                        let l = std::mem::replace(p.as_mut(), trivial_qf_int_leaf());
                        let r = std::mem::replace(q.as_mut(), trivial_qf_int_leaf());
                        ops.push(BuildOp::ExitDisj);
                        ops.push(BuildOp::Enter(r));
                        ops.push(BuildOp::Enter(l));
                    }
                    QFIntFormula::Atom(_) | QFIntFormula::Neg(_) => {
                        let has_var0 = cur.has_var0();
                        let const_val = cur.as_const_bool_shallow();
                        vals.push(ElimIntNode {
                            has_var0,
                            const_val,
                            kind: ElimIntKind::Other(cur),
                        });
                    }
                },
                BuildOp::ExitConj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    let has_var0 = a.has_var0 || b.has_var0;
                    let const_val = match (a.const_val, b.const_val) {
                        (Some(false), _) | (_, Some(false)) => Some(false),
                        (Some(true), Some(true)) => Some(true),
                        _ => None,
                    };
                    vals.push(ElimIntNode {
                        has_var0,
                        const_val,
                        kind: ElimIntKind::Conj(Box::new(a), Box::new(b)),
                    });
                }
                BuildOp::ExitDisj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    let has_var0 = a.has_var0 || b.has_var0;
                    let const_val = match (a.const_val, b.const_val) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        _ => None,
                    };
                    vals.push(ElimIntNode {
                        has_var0,
                        const_val,
                        kind: ElimIntKind::Disj(Box::new(a), Box::new(b)),
                    });
                }
            }
        }
        vals.pop().unwrap()
    }

    fn into_qf(self) -> QFIntFormula {
        enum UnwrapOp {
            Enter(ElimIntNode),
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![UnwrapOp::Enter(self)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                UnwrapOp::Enter(mut cur) => match &mut cur.kind {
                    ElimIntKind::Other(raw) => {
                        vals.push(std::mem::replace(raw, trivial_qf_int_leaf()));
                    }
                    ElimIntKind::Conj(a, b) => {
                        let l = std::mem::replace(a.as_mut(), Self::dummy());
                        let r = std::mem::replace(b.as_mut(), Self::dummy());
                        ops.push(UnwrapOp::ExitConj);
                        ops.push(UnwrapOp::Enter(r));
                        ops.push(UnwrapOp::Enter(l));
                    }
                    ElimIntKind::Disj(a, b) => {
                        let l = std::mem::replace(a.as_mut(), Self::dummy());
                        let r = std::mem::replace(b.as_mut(), Self::dummy());
                        ops.push(UnwrapOp::ExitDisj);
                        ops.push(UnwrapOp::Enter(r));
                        ops.push(UnwrapOp::Enter(l));
                    }
                },
                UnwrapOp::ExitConj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(QFIntFormula::Conj(Box::new(l), Box::new(r)));
                }
                UnwrapOp::ExitDisj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(QFIntFormula::Disj(Box::new(l), Box::new(r)));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn collect_conj_spine(node: Self, out: &mut Vec<Self>) {
        let mut stack = vec![node];
        while let Some(mut cur) = stack.pop() {
            match &mut cur.kind {
                ElimIntKind::Conj(a, b) => {
                    let r = std::mem::replace(b.as_mut(), Self::dummy());
                    let l = std::mem::replace(a.as_mut(), Self::dummy());
                    stack.push(r);
                    stack.push(l);
                }
                _ => out.push(cur),
            }
        }
    }
}

verus! {

#[derive(Clone, Copy)]
enum IntPolyCloneOp {
    Add,
    Sub,
    Mul,
}

enum IntPolyCloneFrame<'a> {
    Left(IntPolyCloneOp, &'a IntPoly),
    Right(IntPolyCloneOp, IntPoly),
}

spec fn int_poly_clone_node(op: IntPolyCloneOp, a: IntPoly, b: IntPoly) -> IntPoly {
    match op {
        IntPolyCloneOp::Add => IntPoly::Add(Box::new(a), Box::new(b)),
        IntPolyCloneOp::Sub => IntPoly::Sub(Box::new(a), Box::new(b)),
        IntPolyCloneOp::Mul => IntPoly::Mul(Box::new(a), Box::new(b)),
    }
}

spec fn int_poly_clone_finish(stack: Seq<IntPolyCloneFrame>, value: IntPoly) -> IntPoly
    decreases stack.len(),
{
    if stack.len() == 0 { value } else {
        let node = match stack.last() {
            IntPolyCloneFrame::Left(op, rhs) => int_poly_clone_node(op, value, *rhs),
            IntPolyCloneFrame::Right(op, lhs) => int_poly_clone_node(op, lhs, value),
        };
        int_poly_clone_finish(stack.drop_last(), node)
    }
}

spec fn int_poly_clone_weight(p: IntPoly) -> nat
    decreases p,
{
    match p {
        IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) =>
            3 + int_poly_clone_weight(*a) + int_poly_clone_weight(*b),
        _ => 1,
    }
}

spec fn int_poly_clone_pending(stack: Seq<IntPolyCloneFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { int_poly_clone_pending(stack.drop_last()) + match stack.last() {
        IntPolyCloneFrame::Left(_, rhs) => 2 + int_poly_clone_weight(*rhs),
        IntPolyCloneFrame::Right(_, _) => 1,
    } }
}

proof fn lemma_int_poly_clone_push(stack: Seq<IntPolyCloneFrame>, next: IntPolyCloneFrame, value: IntPoly)
    ensures
        int_poly_clone_finish(stack.push(next), value) == int_poly_clone_finish(stack, match next {
            IntPolyCloneFrame::Left(op, rhs) => int_poly_clone_node(op, value, *rhs),
            IntPolyCloneFrame::Right(op, lhs) => int_poly_clone_node(op, lhs, value),
        }),
        int_poly_clone_pending(stack.push(next)) == int_poly_clone_pending(stack) + match next {
            IntPolyCloneFrame::Left(_, rhs) => 2 + int_poly_clone_weight(*rhs),
            IntPolyCloneFrame::Right(_, _) => 1,
        },
{
    assert(stack.push(next).drop_last() =~= stack);
}

pub(crate) fn clone_int_poly(p: &IntPoly) -> (out: IntPoly)
    ensures out == *p,
{
    let mut stack = Vec::new();
    let mut next = Some(p);
    let mut value = IntPoly::Var(0);
    loop
        invariant
            int_poly_clone_finish(stack@, match next { Some(node) => *node, None => value }) == *p,
        decreases int_poly_clone_pending(stack@)
            + match next { Some(node) => int_poly_clone_weight(*node), None => 0nat },
    {
        if let Some(node) = next {
            next = None;
            match node {
                IntPoly::Var(v) => value = IntPoly::Var(*v),
                IntPoly::Const(c) => value = IntPoly::Const(c.clone_int()),
                IntPoly::Add(lhs, rhs) | IntPoly::Sub(lhs, rhs) | IntPoly::Mul(lhs, rhs) => {
                    let op = match node {
                        IntPoly::Add(_, _) => IntPolyCloneOp::Add,
                        IntPoly::Sub(_, _) => IntPolyCloneOp::Sub,
                        _ => IntPolyCloneOp::Mul,
                    };
                    let frame = IntPolyCloneFrame::Left(op, &**rhs);
                    proof { lemma_int_poly_clone_push(stack@, frame, **lhs); }
                    stack.push(frame);
                    next = Some(lhs);
                },
            }
        } else if stack.len() == 0 {
            return value;
        } else {
            let ghost before = stack@;
            let frame = stack.pop().unwrap();
            assert(before =~= stack@.push(frame));
            proof { lemma_int_poly_clone_push(stack@, frame, value); }
            match frame {
                IntPolyCloneFrame::Left(op, rhs) => {
                    let frame = IntPolyCloneFrame::Right(op, value);
                    proof { lemma_int_poly_clone_push(stack@, frame, *rhs); }
                    stack.push(frame);
                    next = Some(rhs);
                    value = IntPoly::Var(0);
                },
                IntPolyCloneFrame::Right(op, lhs) => {
                    value = match op {
                        IntPolyCloneOp::Add => IntPoly::Add(Box::new(lhs), Box::new(value)),
                        IntPolyCloneOp::Sub => IntPoly::Sub(Box::new(lhs), Box::new(value)),
                        IntPolyCloneOp::Mul => IntPoly::Mul(Box::new(lhs), Box::new(value)),
                    };
                },
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
struct ParamIntSplit {
    slope: Option<IntPoly>,
    intercept: IntPoly,
}

#[cfg(verus_keep_ghost)]
type ParamIntModel = (Option<IntPoly>, IntPoly);

#[derive(Clone, Copy)]
enum ParamIntOp {
    Add,
    Sub,
    Mul,
}

spec fn iparam_opt_view(p: Option<IntPoly>) -> Option<IntPoly> {
    match p { Some(q) => Some(q), None => None }
}

spec fn iparam_split_view(s: ParamIntSplit) -> ParamIntModel {
    (iparam_opt_view(s.slope),s.intercept)
}

spec fn iparam_opt_split(s: Option<ParamIntSplit>) -> Option<ParamIntModel> {
    match s { Some(r) => Some(iparam_split_view(r)), None => None }
}

spec fn iparam_combine_model(op: ParamIntOp, a: ParamIntModel, b: ParamIntModel) -> Option<ParamIntModel> {
    match op {
        ParamIntOp::Add => {
            let slope = match (a.0,b.0) {
                (None,s) | (s,None) => s,
                (Some(p),Some(q)) => Some(IntPoly::Add(Box::new(p),Box::new(q))),
            };
            Some((slope,IntPoly::Add(Box::new(a.1),Box::new(b.1))))
        },
        ParamIntOp::Sub => {
            let slope = match (a.0,b.0) {
                (None,None) => None,
                (Some(p),None) => Some(p),
                (None,Some(q)) => Some(IntPoly::Sub(Box::new(IntPoly::Const(ExactInt::Small(0))),Box::new(q))),
                (Some(p),Some(q)) => Some(IntPoly::Sub(Box::new(p),Box::new(q))),
            };
            Some((slope,IntPoly::Sub(Box::new(a.1),Box::new(b.1))))
        },
        ParamIntOp::Mul => match (a.0,b.0) {
            (Some(_),Some(_)) => None,
            (None,None) => Some((None,IntPoly::Mul(Box::new(a.1),Box::new(b.1)))),
            (None,Some(q)) => Some((Some(IntPoly::Mul(Box::new(a.1),Box::new(q))),IntPoly::Mul(Box::new(a.1),Box::new(b.1)))),
            (Some(p),None) => Some((Some(IntPoly::Mul(Box::new(b.1),Box::new(p))),IntPoly::Mul(Box::new(b.1),Box::new(a.1)))),
        },
    }
}

spec fn iparam_join(op: ParamIntOp, left: Option<ParamIntModel>, right: Option<ParamIntModel>) -> Option<ParamIntModel> {
    match (left,right) {
        (Some(a),Some(b)) => iparam_combine_model(op,a,b),
        _ => None,
    }
}

spec fn iparam_split_model(poly: IntPoly) -> Option<ParamIntModel>
    decreases poly,
{
    match poly {
        IntPoly::Var(0) => Some((Some(IntPoly::Const(ExactInt::Small(1))),IntPoly::Const(ExactInt::Small(0)))),
        IntPoly::Var(k) => Some((None,IntPoly::Var((k as int - 1) as usize))),
        IntPoly::Const(_) => Some((None,poly)),
        IntPoly::Add(l,r) => iparam_join(ParamIntOp::Add,iparam_split_model(*l),iparam_split_model(*r)),
        IntPoly::Sub(l,r) => iparam_join(ParamIntOp::Sub,iparam_split_model(*l),iparam_split_model(*r)),
        IntPoly::Mul(l,r) => iparam_join(ParamIntOp::Mul,iparam_split_model(*l),iparam_split_model(*r)),
    }
}

enum ParamIntFrame<'a> {
    Left(ParamIntOp,&'a IntPoly),
    Right(ParamIntOp,ParamIntSplit),
}

spec fn iparam_model_from(p: IntPoly) -> Option<ParamIntModel> {
    iparam_split_model(p)
}

spec fn iparam_work(stack: Seq<ParamIntFrame>, value: Option<ParamIntModel>) -> Option<ParamIntModel>
    decreases stack.len(),
{
    if value.is_none() || stack.len()==0 { value } else {
        let rest = stack.drop_last();
        match stack.last() {
            ParamIntFrame::Left(op,p) => iparam_work(rest,iparam_join(op,value,iparam_model_from(*p))),
            ParamIntFrame::Right(op,a) => iparam_work(rest,iparam_join(op,Some(iparam_split_view(a)),value)),
        }
    }
}

spec fn iparam_poly_weight(p: IntPoly) -> nat
    decreases p,
{
    match p {
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => 3 + iparam_poly_weight(*l) + iparam_poly_weight(*r),
        _ => 1,
    }
}

spec fn iparam_work_weight(stack: Seq<ParamIntFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 { 0 } else {
        iparam_work_weight(stack.drop_last()) + match stack.last() {
            ParamIntFrame::Left(_,p) => 2+iparam_poly_weight(*p),
            ParamIntFrame::Right(_,_) => 1,
        }
    }
}

proof fn lemma_iparam_push(stack: Seq<ParamIntFrame>, frame: ParamIntFrame)
    ensures stack.push(frame).drop_last() == stack, stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn iparam_combine(op: ParamIntOp, a: ParamIntSplit, b: ParamIntSplit) -> (out: Option<ParamIntSplit>)
    ensures iparam_opt_split(out) == iparam_combine_model(op,iparam_split_view(a),iparam_split_view(b)),
{
        match op {
        ParamIntOp::Add => {
            let slope = match (a.slope,b.slope) {
                (None,s) | (s,None) => s,
                (Some(p),Some(q)) => Some(IntPoly::Add(Box::new(p),Box::new(q))),
            };
            Some(ParamIntSplit {
                slope,
                intercept: IntPoly::Add(Box::new(a.intercept),Box::new(b.intercept)),
            })
        },
        ParamIntOp::Sub => {
            let slope = match (a.slope,b.slope) {
                (None,None) => None,
                (Some(p),None) => Some(p),
                (None,Some(q)) => {
                    let zero = ExactInt::Small(0);
                    Some(IntPoly::Sub(Box::new(IntPoly::Const(zero)),Box::new(q)))
                },
                (Some(p),Some(q)) => Some(IntPoly::Sub(Box::new(p),Box::new(q))),
            };
            Some(ParamIntSplit {
                slope, intercept: IntPoly::Sub(Box::new(a.intercept),Box::new(b.intercept)),
            })
        },
        ParamIntOp::Mul => match (a.slope,b.slope) {
            (Some(_),Some(_)) => None,
            (None,None) => Some(ParamIntSplit {
                slope: None,
                intercept: IntPoly::Mul(Box::new(a.intercept),Box::new(b.intercept)),
            }),
            (None,Some(q)) => Some(ParamIntSplit {
                slope: Some(IntPoly::Mul(Box::new(clone_int_poly(&a.intercept)),Box::new(q))),
                intercept: IntPoly::Mul(Box::new(a.intercept),Box::new(b.intercept)),
            }),
            (Some(p),None) => Some(ParamIntSplit {
                slope: Some(IntPoly::Mul(Box::new(clone_int_poly(&b.intercept)),Box::new(p))),
                intercept: IntPoly::Mul(Box::new(b.intercept),Box::new(a.intercept)),
            }),
        },
    }
}

spec fn iparam_eval(model: ParamIntModel, env: Seq<int>, z: int) -> int {
    presburger_eval_slope(model.0,env)*z + presburger_eval_poly(model.1,env)
}

spec fn iparam_need(model: ParamIntModel, d: nat) -> nat {
    presburger_env_max(presburger_slope_env_len(d,model.0),presburger_poly_env_len(d,model.1))
}

spec fn iparam_eval_op(op: ParamIntOp, x: int, y: int) -> int {
    match op { ParamIntOp::Add => x+y, ParamIntOp::Sub => x-y, ParamIntOp::Mul => x*y }
}

#[verifier::spinoff_prover]
proof fn lemma_iparam_combine(
    op: ParamIntOp, a: ParamIntModel, b: ParamIntModel, r: ParamIntModel, env: Seq<int>, z: int, depth: nat,
)
    requires iparam_combine_model(op,a,b) == Some(r),
    ensures
        iparam_eval(r,env,z) == iparam_eval_op(op,iparam_eval(a,env,z),iparam_eval(b,env,z)),
        iparam_need(r,depth) == presburger_env_max(iparam_need(a,depth),iparam_need(b,depth)),
{
    reveal_with_fuel(presburger_eval_poly,3);
    reveal_with_fuel(presburger_poly_env_len,3);
    let va = presburger_eval_poly(a.1,env);
    let vb = presburger_eval_poly(b.1,env);
    let aa = presburger_eval_slope(a.0,env);
    let bb = presburger_eval_slope(b.0,env);
    match op {
        ParamIntOp::Add => {
            assert(presburger_eval_slope(r.0,env)==aa+bb);
            assert((aa+bb)*z+(va+vb)==(aa*z+va)+(bb*z+vb)) by (nonlinear_arith);
        },
        ParamIntOp::Sub => {
            assert(presburger_eval_slope(r.0,env)==aa-bb);
            assert((aa-bb)*z+(va-vb)==(aa*z+va)-(bb*z+vb)) by (nonlinear_arith);
        },
        ParamIntOp::Mul => {
            match (a.0,b.0) {
                (None,None) => {
                    assert(0int*z+va*vb==(0int*z+va)*(0int*z+vb)) by (nonlinear_arith);
                },
                (None,Some(_)) => {
                    assert((va*bb)*z+va*vb==(0int*z+va)*(bb*z+vb)) by (nonlinear_arith);
                },
                (Some(_),None) => {
                    assert((vb*aa)*z+vb*va==(aa*z+va)*(0int*z+vb)) by (nonlinear_arith);
                },
                (Some(_),Some(_)) => {},
            }
        },
    }
}

proof fn lemma_iparam_poly(p: IntPoly, m: ParamIntModel, env: Seq<int>, z: int, depth: nat)
    requires iparam_split_model(p)==Some(m),
    ensures
        iparam_eval(m,env,z) == presburger_eval_poly(p,seq![z]+env),
        iparam_need(m,depth) == presburger_poly_env_len(depth+1,p),
    decreases p,
{
    match p {
        IntPoly::Var(v) => {
            let extended = seq![z]+env;
            if v==0 { assert(extended[0]==z); }
            else if v<extended.len() { assert(extended[v as int]==env[v as int-1]); }
        },
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
            let op = if p is Add { ParamIntOp::Add } else if p is Sub { ParamIntOp::Sub } else { ParamIntOp::Mul };
            let a = iparam_split_model(*l).unwrap();
            let b = iparam_split_model(*r).unwrap();
            lemma_iparam_poly(*l,a,env,z,depth);
            lemma_iparam_poly(*r,b,env,z,depth);
            lemma_iparam_combine(op,a,b,m,env,z,depth);
        },
        _ => {},
    }
}

impl ParamIntSplit {
    fn decompose(p: &IntPoly) -> (out: Option<Self>)
        ensures iparam_opt_split(out) == iparam_model_from(*p),
    {
        let mut stack = Vec::new();
        let mut next = Some(p);
        let mut value = ParamIntSplit { slope: None, intercept: IntPoly::Var(0) };
        loop
            invariant
                iparam_work(stack@,match next { Some(n) => iparam_model_from(*n), None => Some(iparam_split_view(value)) })
                    == iparam_model_from(*p),
            decreases iparam_work_weight(stack@) + match next { Some(n)=>iparam_poly_weight(*n), None=>0nat },
        {
            if let Some(node) = next {
                next = None;
                match node {
                    IntPoly::Var(k) => {
                        value = if *k == 0 {
                            ParamIntSplit { slope: Some(IntPoly::Const(ExactInt::Small(1))), intercept: IntPoly::Const(ExactInt::Small(0)) }
                        } else {
                            ParamIntSplit { slope: None, intercept: IntPoly::Var(*k-1) }
                        };
                    },
                    IntPoly::Const(q) => {
                        value = ParamIntSplit { slope: None, intercept: IntPoly::Const(q.clone_int()) };
                    },
                    IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
                        let op = if matches!(node,IntPoly::Add(..)) { ParamIntOp::Add }
                            else if matches!(node,IntPoly::Sub(..)) { ParamIntOp::Sub } else { ParamIntOp::Mul };
                        let frame = ParamIntFrame::Left(op,&**r);
                        proof {
                            lemma_iparam_push(stack@,frame);
                            let m = iparam_model_from(**l);
                            assert(iparam_model_from(*node) == iparam_join(op,m,iparam_model_from(**r)));
                            if m.is_none() {
                                assert(iparam_work(stack@.push(frame),m).is_none());
                                assert(iparam_work(stack@,iparam_model_from(*node)).is_none());
                            } else {
                                assert(iparam_work(stack@.push(frame),m) == iparam_work(stack@,iparam_model_from(*node)));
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
                proof { lemma_iparam_push(stack@,frame); }
                match frame {
                    ParamIntFrame::Left(op,p) => {
                        let step = ParamIntFrame::Right(op,value);
                        proof {
                            lemma_iparam_push(stack@,step);
                            let model = iparam_model_from(*p);
                            let a = Some(iparam_split_view(value));
                            if model.is_none() {
                                assert(iparam_join(op,a,model).is_none());
                                assert(iparam_work(stack@,iparam_join(op,a,model)).is_none());
                                assert(iparam_work(stack@.push(step),model).is_none());
                            }
                            assert(iparam_work(old,a) == iparam_work(stack@.push(step),model));
                        }
                        stack.push(step);
                        next = Some(p);
                        value = ParamIntSplit { slope: None, intercept: IntPoly::Var(0) };
                    },
                    ParamIntFrame::Right(op,left) => {
                        let ghost a = iparam_split_view(left);
                        let ghost b = iparam_split_view(value);
                        let ghost m = iparam_combine_model(op,a,b);
                        assert(iparam_work(old,Some(b)) == iparam_work(stack@,m));
                        value = match iparam_combine(op,left,value) {
                            Some(s) => s,
                            None => {
                                assert(m.is_none());
                                assert(iparam_work(stack@,m).is_none());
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

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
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

} // verus!

impl ParametricLiaAtom {
    pub fn compile(atom: &IntArithAtom) -> Result<Option<Self>, LiaCompileError> {
        iparam_compile_atom(atom)
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        match self {
            ParametricLiaAtom::Cmp { slope, bound, .. } => slope
                .as_ref()
                .map_or(0, |p| p.min_env_len_at_u128(depth))
                .max(bound.min_env_len_at_u128(depth)),
            ParametricLiaAtom::Congr {
                slope, intercept, ..
            } => slope
                .as_ref()
                .map_or(0, |p| p.min_env_len_at_u128(depth))
                .max(intercept.min_env_len_at_u128(depth)),
        }
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn instantiate(&self, env: &[ExactInt]) -> Option<BoolLIA> {
        lia_eval_param_atom(self, env)
    }
}

verus! {

pub enum ParametricLiaMatrix {
    Atom(ParametricLiaAtom),
    Neg(Box<ParametricLiaMatrix>),
    Conj(Box<ParametricLiaMatrix>, Box<ParametricLiaMatrix>),
    Disj(Box<ParametricLiaMatrix>, Box<ParametricLiaMatrix>),
}

spec fn iparam_atom_model(a: IntArithAtom) -> Result<Option<ParametricLiaAtom>,LiaCompileError> {
    match a {
        IntArithAtom::Cmp { op,lhs,rhs } =>
            match iparam_split_model(IntPoly::Sub(Box::new(lhs),Box::new(rhs))) {
                Some((slope,intercept)) => Ok(Some(ParametricLiaAtom::Cmp {
                    op, slope, bound: IntPoly::Sub(Box::new(IntPoly::Const(ExactInt::Small(0))),Box::new(intercept)),
                })),
                None => Ok(None),
            },
        IntArithAtom::Congr { expr,modulus,rem } =>
            if modulus==0 { Err(LiaCompileError::InvalidModulus) } else {
                match iparam_split_model(expr) {
                    Some((slope,intercept)) => Ok(Some(ParametricLiaAtom::Congr { slope,intercept,modulus,rem })),
                    None => Ok(None),
                }
            },
    }
}

fn iparam_compile_atom(a: &IntArithAtom) -> (out: Result<Option<ParametricLiaAtom>,LiaCompileError>)
    ensures out == iparam_atom_model(*a),
{
    match a {
        IntArithAtom::Cmp { op,lhs,rhs } => {
            let x = clone_int_poly(lhs);
            let y = clone_int_poly(rhs);
            let diff = IntPoly::Sub(Box::new(x),Box::new(y));
            let Some(split) = ParamIntSplit::decompose(&diff) else { return Ok(None); };
            Ok(Some(ParametricLiaAtom::Cmp {
                op: *op, slope: split.slope,
                bound: IntPoly::Sub(Box::new(IntPoly::Const(ExactInt::Small(0))),Box::new(split.intercept)),
            }))
        },
        IntArithAtom::Congr { expr,modulus,rem } => {
            if *modulus==0 { return Err(LiaCompileError::InvalidModulus); }
            let Some(split) = ParamIntSplit::decompose(expr) else { return Ok(None); };
            Ok(Some(ParametricLiaAtom::Congr {
                slope: split.slope, intercept: split.intercept, modulus: *modulus, rem: rem.clone_int(),
            }))
        },
    }
}

type IntParamResult = Result<Option<ParametricLiaMatrix>,LiaCompileError>;

spec fn iparam_neg(q: IntParamResult) -> IntParamResult {
    match q {
        Ok(Some(q)) => Ok(Some(ParametricLiaMatrix::Neg(Box::new(q)))),
        _ => q,
    }
}

spec fn iparam_binary(and: bool, p: IntParamResult, q: IntParamResult) -> IntParamResult {
    match p {
        Ok(Some(p)) => match q {
            Ok(Some(q)) => Ok(Some(if and { ParametricLiaMatrix::Conj(Box::new(p),Box::new(q)) }
                else { ParametricLiaMatrix::Disj(Box::new(p),Box::new(q)) })),
            _ => q,
        },
        _ => p,
    }
}

spec fn iparam_leaf_model(a: IntArithAtom) -> IntParamResult {
    match iparam_atom_model(a) {
        Ok(Some(a)) => Ok(Some(ParametricLiaMatrix::Atom(a))),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

spec fn iparam_tree_model(f: IntFormula) -> IntParamResult
    decreases f,
{
    match f {
        IntFormula::Atom(a) => iparam_leaf_model(a),
        IntFormula::Neg(p) => iparam_neg(iparam_tree_model(*p)),
        IntFormula::Conj(p,q) => iparam_binary(true,iparam_tree_model(*p),iparam_tree_model(*q)),
        IntFormula::Disj(p,q) => iparam_binary(false,iparam_tree_model(*p),iparam_tree_model(*q)),
        _ => Ok(None),
    }
}

enum IntParamFrame<'a> {
    Neg,
    Left(bool,&'a IntFormula),
    Right(bool,ParametricLiaMatrix),
}

spec fn iparam_tree_cont(stack: Seq<IntParamFrame>, v: IntParamResult) -> IntParamResult
    decreases stack.len(),
{
    if stack.len()==0 || !matches!(v,Ok(Some(_))) { v } else {
        let rest = stack.drop_last();
        match stack.last() {
            IntParamFrame::Neg => iparam_tree_cont(rest,iparam_neg(v)),
            IntParamFrame::Left(and,f) => iparam_tree_cont(rest,iparam_binary(and,v,iparam_tree_model(*f))),
            IntParamFrame::Right(and,l) => iparam_tree_cont(rest,iparam_binary(and,Ok(Some(l)),v)),
        }
    }
}

spec fn iparam_tree_work(f: IntFormula) -> nat
    decreases f,
{
    match f {
        IntFormula::Neg(p) => 2+iparam_tree_work(*p),
        IntFormula::Conj(p,q)|IntFormula::Disj(p,q) => 3+iparam_tree_work(*p)+iparam_tree_work(*q),
        _ => 1,
    }
}

spec fn iparam_tree_weight(stack: Seq<IntParamFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 { 0 } else {
        iparam_tree_weight(stack.drop_last()) + match stack.last() {
            IntParamFrame::Left(_,p) => 2+iparam_tree_work(*p),
            _ => 1nat,
        }
    }
}

proof fn lemma_iparam_tree_push(stack: Seq<IntParamFrame>, frame: IntParamFrame)
    ensures stack.push(frame).drop_last() == stack, stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn iparam_compile_tree(f: &IntFormula) -> (out: IntParamResult)
    ensures out == iparam_tree_model(*f),
{
    let mut stack = Vec::new();
    let mut next = Some(f);
    let mut result = None;
    loop
        invariant
            next.is_none() ==> result.is_some(),
            iparam_tree_cont(stack@,match next { Some(n) => iparam_tree_model(*n), None => Ok(result) })
                == iparam_tree_model(*f),
        decreases iparam_tree_weight(stack@) + match next { Some(n)=>iparam_tree_work(*n),None=>0nat },
    {
        if let Some(node) = next {
            next = None;
            match node {
                IntFormula::Atom(a) => {
                    let ax = match iparam_compile_atom(a) {
                        Ok(Some(ax)) => ax,
                        Ok(None) => return Ok(None),
                        Err(e) => return Err(e),
                    };
                    result = Some(ParametricLiaMatrix::Atom(ax));
                },
                IntFormula::Neg(p) => {
                    let frame = IntParamFrame::Neg;
                    proof {
                        lemma_iparam_tree_push(stack@,frame);
                        let m = iparam_tree_model(**p);
                        assert(iparam_tree_model(*node) == iparam_neg(m));
                        assert(iparam_tree_cont(stack@.push(frame),m) == iparam_tree_cont(stack@,iparam_neg(m)));
                    }
                    stack.push(frame);
                    next = Some(p);
                },
                IntFormula::Conj(p,q) | IntFormula::Disj(p,q) => {
                    let and = matches!(node,IntFormula::Conj(..));
                    let frame = IntParamFrame::Left(and,q);
                    proof {
                        lemma_iparam_tree_push(stack@,frame);
                        let m = iparam_tree_model(**p);
                        let n = iparam_tree_model(**q);
                        assert(iparam_tree_model(*node) == iparam_binary(and,m,n));
                        assert(iparam_tree_cont(stack@.push(frame),m) == iparam_tree_cont(stack@,iparam_binary(and,m,n)));
                    }
                    stack.push(frame);
                    next = Some(p);
                },
                _ => return Ok(None),
            }
        } else if stack.len()>0 {
            let ghost prior = stack@;
            let frame = stack.pop().unwrap();
            assert(prior =~= stack@.push(frame));
            proof { lemma_iparam_tree_push(stack@,frame); }
            let ghost before = Ok(result);
            let current = result.take().unwrap();
            match frame {
                IntParamFrame::Neg => result = Some(ParametricLiaMatrix::Neg(Box::new(current))),
                IntParamFrame::Left(and,next_tree) => {
                    let step = IntParamFrame::Right(and,current);
                    proof {
                        lemma_iparam_tree_push(stack@,step);
                        let tail = iparam_tree_model(*next_tree);
                        if !matches!(tail,Ok(Some(_))) {
                            assert(iparam_binary(and,before,tail) == tail);
                            assert(iparam_tree_cont(stack@,iparam_binary(and,before,tail)) == tail);
                            assert(iparam_tree_cont(stack@.push(step),tail) == tail);
                        }
                        assert(iparam_tree_cont(prior,before) == iparam_tree_cont(stack@.push(step),tail));
                    }
                    stack.push(step);
                    next = Some(next_tree);
                },
                IntParamFrame::Right(and,left) => {
                    result = Some(if and { ParametricLiaMatrix::Conj(Box::new(left),Box::new(current)) }
                        else { ParametricLiaMatrix::Disj(Box::new(left),Box::new(current)) });
                },
            }
        } else {
            return Ok(result);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_iparam_atom(a: IntArithAtom, m: ParametricLiaAtom, env: Seq<int>, z: int, depth: nat)
    requires iparam_atom_model(a)==Ok(Some(m)),
    ensures
        presburger_eval_param_atom(m,env,z)==presburger_eval_atom(a,seq![z]+env),
        presburger_parametric_atom_env_len(depth,m)==presburger_atom_env_len(depth+1,a),
{
    reveal_with_fuel(presburger_eval_poly,2);
    reveal_with_fuel(presburger_poly_env_len,2);
    match a {
        IntArithAtom::Cmp { op,lhs,rhs } => {
            let diff = IntPoly::Sub(Box::new(lhs),Box::new(rhs));
            let model = iparam_split_model(diff).unwrap();
            let bound = IntPoly::Sub(Box::new(IntPoly::Const(ExactInt::Small(0))),Box::new(model.1));
            assert(m == ParametricLiaAtom::Cmp { op,slope:model.0,bound });
            lemma_iparam_poly(diff,model,env,z,depth);
            let x = presburger_eval_poly(lhs,seq![z]+env);
            let y = presburger_eval_poly(rhs,seq![z]+env);
            let sl = presburger_eval_slope(model.0,env);
            let off = presburger_eval_poly(model.1,env);
            assert(x-y == sl*z+off);
            let a = sl*z;
            let b = -off;
            match op {
                CmpOp::Eq => assert((x==y) <==> (a==b)),
                CmpOp::Ne => assert((x!=y) <==> (a!=b)),
                CmpOp::Lt => assert((x<y) <==> (a<b)),
                CmpOp::Le => assert((x<=y) <==> (a<=b)),
                CmpOp::Gt => assert((y<x) <==> (b<a)),
                CmpOp::Ge => assert((y<=x) <==> (b<=a)),
            }
        },
        IntArithAtom::Congr { expr,modulus,rem } => {
            let model = iparam_split_model(expr).unwrap();
            assert(m == ParametricLiaAtom::Congr { slope:model.0,intercept:model.1,modulus,rem });
            lemma_iparam_poly(expr,model,env,z,depth);
        },
    }
}

proof fn lemma_iparam_tree_model(
    f: IntFormula, m: ParametricLiaMatrix, t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>, z: int, depth: nat,
)
    requires iparam_tree_model(f)==Ok(Some(m)),
    ensures
        presburger_eval_param(m,env,z)==presburger_eval_formula(f,t,i,lo,hi,seq![z]+env),
        presburger_parametric_env_len(depth,m)==presburger_formula_env_len(depth+1,f),
    decreases f,
{
    match f {
        IntFormula::Atom(a) => {
            if let ParametricLiaMatrix::Atom(ref ax) = m {
                lemma_iparam_atom(a,*ax,env,z,depth);
            } else {
                assert(false);
            }
        },
        IntFormula::Neg(p) => {
            if let ParametricLiaMatrix::Neg(ref q) = m {
                lemma_iparam_tree_model(*p,**q,t,i,lo,hi,env,z,depth);
            } else {
                assert(false);
            }
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) => {
            match m {
                ParametricLiaMatrix::Conj(ref a,ref b) | ParametricLiaMatrix::Disj(ref a,ref b) => {
                    lemma_iparam_tree_model(*p,**a,t,i,lo,hi,env,z,depth);
                    lemma_iparam_tree_model(*q,**b,t,i,lo,hi,env,z,depth);
                },
                _ => { assert(false); },
            }
        },
        _ => { assert(false); },
    }
}

spec fn lia_parametric_compile_sound(body: IntFormula, m: ParametricLiaMatrix) -> bool {
    &&& (forall|t: IntIndexedTrace,i: int,lo: int,hi: int,env: Seq<int>|
        #[trigger] presburger_eval_executable_query(LiaExecutableQuery::Parametric(m),t,i,lo,hi,env)
            == presburger_eval_formula(IntFormula::ExZ(Box::new(body)),t,i,lo,hi,env))
    &&& (forall|depth: nat|
        #[trigger] presburger_exec_env_len(depth,LiaExecutableQuery::Parametric(m))
            == presburger_formula_env_len(depth,IntFormula::ExZ(Box::new(body))))
}

#[verifier::spinoff_prover]
proof fn lemma_lia_parametric_compile_sound(body: IntFormula, m: ParametricLiaMatrix)
    requires iparam_tree_model(body)==Ok(Some(m)),
    ensures lia_parametric_compile_sound(body,m),
{
    reveal_with_fuel(presburger_eval_executable_query,2);
    reveal_with_fuel(presburger_eval_formula,2);
    let source = IntFormula::ExZ(Box::new(body));
    let code = LiaExecutableQuery::Parametric(m);
    assert forall|t: IntIndexedTrace,i: int,lo: int,hi: int,env: Seq<int>|
        #[trigger] presburger_eval_executable_query(code,t,i,lo,hi,env)
            == presburger_eval_formula(source,t,i,lo,hi,env) by {
        if presburger_eval_executable_query(code,t,i,lo,hi,env) {
            let z = choose|z:int| presburger_eval_param(m,env,z);
            lemma_iparam_tree_model(body,m,t,i,lo,hi,env,z,0);
            assert(presburger_eval_formula(body,t,i,lo,hi,seq![z]+env));
            assert(presburger_eval_formula(source,t,i,lo,hi,env));
        }
        if presburger_eval_formula(source,t,i,lo,hi,env) {
            let z = choose|z:int| #![trigger Seq::<int>::empty().push(z)] presburger_eval_formula(body,t,i,lo,hi,seq![z]+env);
            lemma_iparam_tree_model(body,m,t,i,lo,hi,env,z,0);
            assert(presburger_eval_executable_query(code,t,i,lo,hi,env));
        }
    }
    assert forall|d: nat| #[trigger] presburger_exec_env_len(d,code)==presburger_formula_env_len(d,source) by {
        lemma_iparam_tree_model(body,m,arbitrary(),0,0,0,Seq::empty(),0,d);
    }
}

fn compile_lia_parametric_checked(body: &IntFormula) -> (out: IntParamResult)
    ensures
        out == iparam_tree_model(*body),
        match out { Ok(Some(m)) => lia_parametric_compile_sound(*body,m), _ => true },
{
    let answer = iparam_compile_tree(body);
    proof {
        if let Ok(Some(ref m)) = answer { lemma_lia_parametric_compile_sound(*body,*m); }
    }
    answer
}

} // verus!

fn trivial_parametric_lia_leaf() -> ParametricLiaMatrix {
    ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp {
        slope: None,
        bound: IntPoly::Var(0),
        op: CmpOp::Eq,
    })
}

impl_iter_ast! {
    ty: ParametricLiaMatrix,
    eq: true,
    dummy: trivial_parametric_lia_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

impl ParametricLiaMatrix {
    pub fn is_pure_conj(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ParametricLiaMatrix::Atom(_) => {}
                ParametricLiaMatrix::Conj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                ParametricLiaMatrix::Neg(_) | ParametricLiaMatrix::Disj(_, _) => return false,
            }
        }
        true
    }

    pub fn compile(f: &IntFormula) -> Result<Option<Self>, LiaCompileError> {
        compile_lia_parametric_checked(f)
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ParametricLiaMatrix::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                ParametricLiaMatrix::Neg(p) => stack.push(p),
                ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) => {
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

    pub fn instantiate(&self, env: &[ExactInt]) -> Option<BoolLIA> {
        lia_eval_param_matrix(self, env)
    }
}

verus! {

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

// An affine expression with the first variable left symbolic.
spec fn axis_binary(sub: bool, lhs: (int, int), rhs: (int, int)) -> (int, int) {
    if sub { (lhs.0 - rhs.0, lhs.1 - rhs.1) } else { (lhs.0 + rhs.0, lhs.1 + rhs.1) }
}

spec fn axis_scale(n: int, value: (int, int)) -> (int, int) {
    (n * value.0, n * value.1)
}

spec fn axis_model(e: ConstIntAffineExpr, env: Seq<int>) -> (int, int)
    decreases e,
{
    match e {
        ConstIntAffineExpr::Const(n) => (0, n.view_int()),
        ConstIntAffineExpr::Var(i) => if i == 0 { (1, 0) }
            else { (0, presburger_env_at(env, (i - 1) as usize)) },
        ConstIntAffineExpr::Add(l, r) => axis_binary(false, axis_model(*l, env), axis_model(*r, env)),
        ConstIntAffineExpr::Sub(l, r) => axis_binary(true, axis_model(*l, env), axis_model(*r, env)),
        ConstIntAffineExpr::Smul(n, p) => axis_scale(n.view_int(), axis_model(*p, env)),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_axis_model(e: ConstIntAffineExpr, env: Seq<int>, z: int)
    ensures presburger_eval_affine(e, seq![z] + env)
        == axis_model(e, env).0 * z + axis_model(e, env).1,
    decreases e,
{
    match e {
        ConstIntAffineExpr::Const(_) => {},
        ConstIntAffineExpr::Var(i) => {
            if i == 0 {
                assert((seq![z] + env)[0] == z);
            } else if (i as int) <= env.len() {
                assert((seq![z] + env)[i as int] == env[i as int - 1]);
            }
        },
        ConstIntAffineExpr::Add(l, r) | ConstIntAffineExpr::Sub(l, r) => {
            lemma_axis_model(*l, env, z);
            lemma_axis_model(*r, env, z);
            let a = axis_model(*l, env).0;
            let b = axis_model(*r, env).0;
            assert((a+b)*z == a*z+b*z && (a-b)*z == a*z-b*z) by (nonlinear_arith);
        },
        ConstIntAffineExpr::Smul(n, p) => {
            lemma_axis_model(*p, env, z);
            let n = n.view_int();
            let a = axis_model(*p, env).0;
            let b = axis_model(*p, env).1;
            assert(n*(a*z+b) == (n*a)*z+n*b) by (nonlinear_arith);
        },
    }
}

enum AxisFrame<'a> {
    Scale(&'a ExactInt),
    Left(bool, &'a ConstIntAffineExpr),
    Right(bool, ExactInt, ExactInt),
}

spec fn axis_apply(stack: Seq<AxisFrame>, value: (int, int), env: Seq<int>) -> (int, int)
    decreases stack.len(),
{
    if stack.len() == 0 { value } else {
        let next = match stack.last() {
            AxisFrame::Scale(n) => axis_scale(n.view_int(), value),
            AxisFrame::Left(sub, r) => axis_binary(sub, value, axis_model(*r, env)),
            AxisFrame::Right(sub, a, b) => axis_binary(sub, (a.view_int(), b.view_int()), value),
        };
        axis_apply(stack.drop_last(), next, env)
    }
}

spec fn axis_size(e: ConstIntAffineExpr) -> nat
    decreases e,
{
    match e {
        ConstIntAffineExpr::Add(l, r) | ConstIntAffineExpr::Sub(l, r) =>
            3 + axis_size(*l) + axis_size(*r),
        ConstIntAffineExpr::Smul(_, p) => 2 + axis_size(*p),
        _ => 1,
    }
}

spec fn axis_work(stack: Seq<AxisFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 } else {
        axis_work(stack.drop_last()) + match stack.last() {
            AxisFrame::Left(_, r) => 2 + axis_size(*r),
            _ => 1nat,
        }
    }
}

proof fn lemma_axis_push(stack: Seq<AxisFrame>, frame: AxisFrame)
    ensures
        stack.push(frame).drop_last() == stack,
        stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

spec fn axis_values(env: Seq<ExactInt>) -> Seq<int> {
    env.map_values(|v: ExactInt| v.view_int())
}

fn affine_axis(e: &ConstIntAffineExpr, env: &[ExactInt]) -> (out: (ExactInt, ExactInt))
    ensures
        forall|z: int| #[trigger] presburger_eval_affine(
            *e, seq![z] + axis_values(env@)
        ) == out.0.view_int() * z + out.1.view_int(),
{
    let ghost inputs = axis_values(env@);
    let mut stack: Vec<AxisFrame> = Vec::new();
    let mut next = Some(e);
    let mut value = (ExactInt::zero(), ExactInt::zero());
    loop
        invariant
            inputs == axis_values(env@),
            axis_apply(stack@, match next {
                Some(node) => axis_model(*node, inputs),
                None => (value.0.view_int(), value.1.view_int()),
            }, inputs) == axis_model(*e, inputs),
        decreases axis_work(stack@) + match next {
            Some(node) => axis_size(*node),
            None => 0nat,
        },
    {
        if let Some(node) = next {
            next = None;
            match node {
                ConstIntAffineExpr::Const(n) => value = (ExactInt::zero(), n.clone_int()),
                ConstIntAffineExpr::Var(i) => {
                    if *i == 0 {
                        value = (ExactInt::one(), ExactInt::zero());
                    } else {
                        let j = *i - 1;
                        value = (ExactInt::zero(), if j < env.len() {
                            assert(inputs[j as int] == env@[j as int].view_int());
                            env[j].clone_int()
                        } else { ExactInt::zero() });
                    }
                },
                ConstIntAffineExpr::Smul(n, p) => {
                    proof { lemma_axis_push(stack@, AxisFrame::Scale(n)); }
                    stack.push(AxisFrame::Scale(n));
                    next = Some(&**p);
                },
                ConstIntAffineExpr::Add(l, r) | ConstIntAffineExpr::Sub(l, r) => {
                    let sub = matches!(node, ConstIntAffineExpr::Sub(..));
                    proof { lemma_axis_push(stack@, AxisFrame::Left(sub, &**r)); }
                    stack.push(AxisFrame::Left(sub, &**r));
                    next = Some(&**l);
                },
            }
        } else if stack.len() == 0 {
            proof {
                assert forall|z: int| #[trigger] presburger_eval_affine(*e, seq![z] + inputs)
                    == value.0.view_int() * z + value.1.view_int() by {
                    lemma_axis_model(*e, inputs, z);
                }
            }
            return value;
        } else {
            let ghost before = stack@;
            let frame = stack.pop().unwrap();
            assert(stack@ == before.drop_last());
            assert(frame == before.last());
            match frame {
                AxisFrame::Scale(n) => value = (n.mul(&value.0), n.mul(&value.1)),
                AxisFrame::Left(sub, r) => {
                    proof { lemma_axis_push(stack@, AxisFrame::Right(sub, value.0, value.1)); }
                    stack.push(AxisFrame::Right(sub, value.0, value.1));
                    value = (ExactInt::zero(), ExactInt::zero());
                    next = Some(r);
                },
                AxisFrame::Right(sub, a, b) => {
                    value = if sub {
                        (a.sub(&value.0), b.sub(&value.1))
                    } else {
                        (a.add(&value.0), b.add(&value.1))
                    };
                },
            }
        }
    }
}

// A successful one-dimensional slice certifies a nested projection. Failure
// to find a witness on that slice says nothing about the complete query.
spec fn slice_truth(p: LiaQueryPlan, env: Seq<int>) -> bool
    decreases p,
{
    match p {
        LiaQueryPlan::Atom(a) => presburger_eval_const_atom(a,env),
        LiaQueryPlan::Conj(a,b) => slice_truth(*a,env) && slice_truth(*b,env),
        _ => false,
    }
}

proof fn slice_truth_sound(p: LiaQueryPlan, env: Seq<int>, t: IntIndexedTrace, i: int, lo: int, hi: int)
    requires slice_truth(p,env),
    ensures presburger_eval_affine_query(p,t,i,lo,hi,env),
    decreases p,
{
    if let LiaQueryPlan::Conj(a,b) = p {
        slice_truth_sound(*a,env,t,i,lo,hi);
        slice_truth_sound(*b,env,t,i,lo,hi);
    }
}

spec fn slice_size(p: LiaQueryPlan) -> nat
    decreases p,
{
    match p {
        LiaQueryPlan::Conj(a,b) => 1 + slice_size(*a) + slice_size(*b),
        _ => 1,
    }
}

spec fn slice_work(stack: Seq<&LiaQueryPlan>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 } else { slice_size(*stack.last()) + slice_work(stack.drop_last()) }
}

spec fn slice_pending(stack: Seq<&LiaQueryPlan>, env: Seq<int>) -> bool
    decreases stack.len(),
{
    stack.len() == 0 || (slice_truth(*stack.last(),env) && slice_pending(stack.drop_last(),env))
}

spec fn slice_bounds(lower: Seq<ExactInt>, upper: Seq<ExactInt>, excl: Seq<ExactInt>, z: int) -> bool {
    &&& forall|j: int| 0 <= j < lower.len() ==> (#[trigger] lower[j]).view_int() <= z
    &&& forall|j: int| 0 <= j < upper.len() ==> z <= (#[trigger] upper[j]).view_int()
    &&& !crate::lia_rqc::contains_int_elem(excl,z)
}

proof fn slice_push(stack: Seq<&LiaQueryPlan>, p: &LiaQueryPlan)
    ensures
        slice_work(stack.push(p)) == slice_work(stack) + slice_size(*p),
        forall|env: Seq<int>| #[trigger] slice_pending(stack.push(p),env) ==
            (slice_pending(stack,env) && slice_truth(*p,env)),
{
    assert(stack.push(p).drop_last() =~= stack);
}

fn slice_bound(op: CmpOp, lhs: &ConstIntAffineExpr, rhs: &ConstIntAffineExpr, env: &[ExactInt])
    -> (res: crate::lia_rqc::LiaSplitBound)
    ensures forall|z: int| #[trigger] res.holds_int_spec(z) ==> {
        let v = seq![z] + axis_values(env@);
        cmp_eval_int_spec(op,presburger_eval_affine(*lhs,v),presburger_eval_affine(*rhs,v))
    },
{
    let (a,b) = affine_axis(lhs,env);
    let (c,d) = affine_axis(rhs,env);
    let res = crate::lia_rqc::lia_sign_split_bound(&a.sub(&c), &d.sub(&b), op);
    assert forall|z: int| #[trigger] res.holds_int_spec(z) implies {
        let v = seq![z] + axis_values(env@);
        cmp_eval_int_spec(op,presburger_eval_affine(*lhs,v),presburger_eval_affine(*rhs,v))
    } by {
        assert((a.view_int()-c.view_int())*z == a.view_int()*z-c.view_int()*z) by (nonlinear_arith);
    }
    res
}

fn find_slice_witness(q: &LiaQueryPlan, env: &[ExactInt]) -> (found: Option<bool>)
    ensures found.is_some() ==> exists|z: int|
        #[trigger] slice_truth(*q,seq![z] + axis_values(env@)),
{
    let ghost vs = axis_values(env@);
    let mut lower = Vec::new();
    let mut upper = Vec::new();
    let mut excl = Vec::new();
    let mut stack = Vec::new();
    proof { slice_push(stack@,q); }
    stack.push(q);
    while stack.len() > 0
        invariant
            vs == axis_values(env@),
            forall|z: int| #[trigger] slice_bounds(lower@,upper@,excl@,z) &&
                slice_pending(stack@,seq![z]+vs) ==> slice_truth(*q,seq![z]+vs),
        decreases slice_work(stack@),
    {
        let ghost before = stack@;
        let node = stack.pop().unwrap();
        assert(stack@ == before.drop_last());
        assert(node == before.last());
        match node {
            LiaQueryPlan::Conj(p,r) => {
                proof {
                    slice_push(stack@,&**r);
                    slice_push(stack@.push(&**r),&**p);
                }
                stack.push(&**r);
                stack.push(&**p);
            },
            LiaQueryPlan::Atom(ConstIntAtom::Cmp { op, lhs, rhs }) => {
                let b = slice_bound(*op,lhs,rhs,env);
                let ghost old_lo = lower@;
                let ghost old_hi = upper@;
                let ghost old_ex = excl@;
                match b {
                    crate::lia_rqc::LiaSplitBound::Guard(g) => if !g { return None; },
                    crate::lia_rqc::LiaSplitBound::Lower(l) => lower.push(l),
                    crate::lia_rqc::LiaSplitBound::Upper(h) => upper.push(h),
                    crate::lia_rqc::LiaSplitBound::Exact(c) => {
                        lower.push(c.clone_int());
                        upper.push(c);
                    },
                    crate::lia_rqc::LiaSplitBound::Neq(e) => excl.push(e),
                }
                assert forall|z: int| #[trigger] slice_bounds(lower@,upper@,excl@,z) implies
                    slice_bounds(old_lo,old_hi,old_ex,z) && slice_truth(*node,seq![z]+vs) by {
                    if lower@.len() > old_lo.len() { assert(lower@[old_lo.len() as int].view_int() <= z); }
                    if upper@.len() > old_hi.len() { assert(z <= upper@[old_hi.len() as int].view_int()); }
                    if excl@.len() > old_ex.len() { assert(z != excl@[old_ex.len() as int].view_int()); }
                    assert forall|j: int| 0 <= j < old_lo.len() implies (#[trigger] old_lo[j]).view_int() <= z by {
                        assert(old_lo[j] == lower@[j]);
                    }
                    assert forall|j: int| 0 <= j < old_hi.len() implies z <= (#[trigger] old_hi[j]).view_int() by {
                        assert(old_hi[j] == upper@[j]);
                    }
                    assert forall|j: int| 0 <= j < old_ex.len() implies z != (#[trigger] old_ex[j]).view_int() by {
                        assert(old_ex[j] == excl@[j]);
                    }
                    assert(b.holds_int_spec(z));
                }
            },
            _ => return None,
        }
    }
    let (sat,probed) = crate::lia_rqc::lia_helly_decide_with_probe(
        true, lower.as_slice(), upper.as_slice(), excl.as_slice());
    if !sat { return None; }
    proof {
        let z = choose|z: int|
            (forall|j: int| 0 <= j < lower@.len() ==> (#[trigger] lower@[j]).view_int() <= z)
            && (forall|j: int| 0 <= j < upper@.len() ==> z <= (#[trigger] upper@[j]).view_int())
            && !crate::lia_rqc::contains_int_elem(excl@,z);
        assert(slice_bounds(lower@,upper@,excl@,z));
        assert(slice_truth(*q,seq![z]+vs));
    }
    Some(probed)
}

fn project_on_zero_slice(f: &LiaQueryPlan, env: &[ExactInt]) -> (found: Option<bool>)
    ensures found.is_some() ==> forall|t: IntIndexedTrace, i: int, lo: int, hi: int|
        #[trigger] presburger_eval_affine_query(*f,t,i,lo,hi,axis_values(env@)),
{
    let LiaQueryPlan::Project(inner) = f else { return None; };
    let LiaQueryPlan::Project(q) = &**inner else { return None; };
    let mut extended = Vec::new();
    extended.push(ExactInt::zero());
    let mut i = 0;
    while i < env.len()
        invariant
            i <= env@.len(),
            extended@.len() == i + 1,
            extended@[0].view_int() == 0,
            forall|j: int| 0 < j <= i ==> (#[trigger] extended@[j]) == env@[j-1],
        decreases env@.len() - i,
    {
        extended.push(env[i].clone_int());
        i += 1;
    }
    let found = find_slice_witness(q,extended.as_slice());
    if found.is_some() {
        proof {
            let outer = seq![0int]+axis_values(env@);
            assert forall|k: int| 0 <= k < extended@.len() implies
                #[trigger] axis_values(extended@)[k] == outer[k] by {
                if k > 0 {
                    assert(extended@[k] == env@[k-1]);
                    assert(outer[k] == axis_values(env@)[k-1]);
                }
                assert(axis_values(extended@)[k] == extended@[k].view_int());
            }
            assert(axis_values(extended@) =~= outer);
            let z = choose|z: int| #[trigger] slice_truth(**q,seq![z] + axis_values(extended@));
            assert forall|t: IntIndexedTrace, j: int, lo: int, hi: int|
                #[trigger] presburger_eval_affine_query(*f,t,j,lo,hi,axis_values(env@)) by {
                slice_truth_sound(**q,seq![z]+outer,t,j,lo,hi);
                assert(presburger_eval_affine_query(**inner,t,j,lo,hi,outer));
            }
        }
    }
    found
}

} // verus!

impl_iter_ast! {
    ty: LiaQueryPlan,
    eq: true,
    dummy: LiaQueryPlan::Tp(0),
    leaves_tuple: [Atom, Tp],
    leaves_struct: [Rel { rel, args }],
    unary: [Neg, Adom, Project],
    unary_scalar: [Prev, Once, Next, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

pub fn instantiate_int_rel(
    trace: &IntIndexedTrace,
    i: usize,
    positive: bool,
    rel: &str,
    args: &[ConstIntAffineExpr],
) -> QFIntFormula {
    let tuples = trace.snapshots()[i].tuples_for(rel);
    let disj = or_all_int(tuples.iter().filter(|t| t.len() == args.len()).map(|tuple| {
        and_all_int(args.iter().zip(tuple.iter()).map(|(expr, val)| {
            let atom = ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: expr.clone(),
                rhs: ConstIntAffineExpr::Const(val.clone()),
            };
            match atom.try_eval_const() {
                Some(b) => QFIntFormula::from_bool(b),
                None => QFIntFormula::Atom(atom),
            }
        }))
    }));
    if positive {
        disj
    } else {
        qf_neg_folded(disj)
    }
}

verus! {

const MAX_ABSTRACT_SHAPES: usize = 512;

} // verus!

verus! {
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BinderKind {
    Adom,
    Project,
}

} // verus!

type HomogVec = BTreeMap<VarId, ExactInt>;

#[derive(Debug, Clone)]
struct AbstractPlanSummary {
    cmp_scales: BTreeMap<HomogVec, ExactInt>,
    congrs: BTreeSet<(ExactInt, HomogVec)>,
    must_eqs: BTreeSet<HomogVec>,
    branch_vars: BTreeSet<VarId>,
}

fn homog_check_bounds(v: &HomogVec) -> Result<(), LiaCompileError> {
    if homogeneous_coefficients_fit(v) {
        Ok(())
    } else {
        Err(LiaCompileError::ModulusPeriodOverflow)
    }
}

fn homog_from_expr(expr: &ConstIntAffineExpr) -> Result<HomogVec, LiaCompileError> {
    checked_homogeneous_coefficients(expr, None)
}

fn homog_from_diff(
    lhs: &ConstIntAffineExpr,
    rhs: &ConstIntAffineExpr,
) -> Result<HomogVec, LiaCompileError> {
    checked_homogeneous_coefficients(lhs, Some(rhs))
}

fn homog_shift_down(v: &HomogVec) -> HomogVec {
    let mut out = BTreeMap::new();
    for (&k, c) in v {
        if k > 0 && !c.is_zero() {
            out.insert(k - 1, c.clone());
        }
    }
    out
}

fn homog_scale(a: &ExactInt, v: &HomogVec) -> Result<HomogVec, LiaCompileError> {
    exact_shape_combine(v, &BTreeMap::new(), a, &ExactInt::zero())
}

fn homog_linear_comb(
    a: &ExactInt,
    va: &HomogVec,
    b: &ExactInt,
    vb: &HomogVec,
) -> Result<HomogVec, LiaCompileError> {
    exact_shape_combine(va, vb, a, b)
}

fn homog_content(hv: &HomogVec) -> ExactInt {
    let mut acc = ExactInt::zero();
    for c in hv.values() {
        acc = exact_shape_gcd(&acc, c);
        if acc == ExactInt::one() {
            return acc;
        }
    }
    if acc.is_zero() {
        ExactInt::one()
    } else {
        acc
    }
}

fn homog_insert_cmp_scaled(
    map: &mut BTreeMap<HomogVec, ExactInt>,
    v: HomogVec,
    raw_scale: &ExactInt,
) -> Result<(), LiaCompileError> {
    if v.is_empty() {
        return Ok(());
    }
    homog_check_bounds(&v)?;
    let content = homog_content(&v);
    let clamped = if raw_scale.is_zero() {
        ExactInt::one()
    } else {
        exact_shape_gcd(raw_scale, &content)
    };
    match map.get_mut(&v) {
        Some(prev) => {
            *prev = exact_shape_gcd(&exact_shape_lcm(prev, &clamped), &content);
        }
        None => {
            map.insert(v, clamped);
            if map.len() > MAX_ABSTRACT_SHAPES {
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
        }
    }
    Ok(())
}

fn homog_insert_congr(
    set: &mut BTreeSet<(ExactInt, HomogVec)>,
    m: ExactInt,
    v: HomogVec,
) -> Result<(), LiaCompileError> {
    if m <= ExactInt::zero() {
        return Err(LiaCompileError::InvalidModulus);
    }
    if v.is_empty() {
        return Ok(());
    }
    homog_check_bounds(&v)?;
    set.insert((m, v));
    if set.len() > MAX_ABSTRACT_SHAPES {
        Err(LiaCompileError::ModulusPeriodOverflow)
    } else {
        Ok(())
    }
}

impl AbstractPlanSummary {
    fn empty() -> Self {
        Self {
            cmp_scales: BTreeMap::new(),
            congrs: BTreeSet::new(),
            must_eqs: BTreeSet::new(),
            branch_vars: BTreeSet::new(),
        }
    }

    fn all_vars(&self) -> BTreeSet<VarId> {
        let mut vars = self.branch_vars.clone();
        for v in self.cmp_scales.keys() {
            vars.extend(v.keys().copied());
        }
        for (_, v) in &self.congrs {
            vars.extend(v.keys().copied());
        }
        vars
    }

    fn merge_conj(mut self, rhs: Self) -> Result<Self, LiaCompileError> {
        for (v, scale) in rhs.cmp_scales {
            homog_insert_cmp_scaled(&mut self.cmp_scales, v, &scale)?;
        }
        for (m, v) in rhs.congrs {
            homog_insert_congr(&mut self.congrs, m, v)?;
        }
        self.must_eqs.extend(rhs.must_eqs);
        self.branch_vars.extend(rhs.branch_vars);
        Ok(self)
    }

    fn merge_disj(mut self, rhs: Self) -> Result<Self, LiaCompileError> {
        for (v, scale) in rhs.cmp_scales {
            homog_insert_cmp_scaled(&mut self.cmp_scales, v, &scale)?;
        }
        for (m, v) in rhs.congrs {
            homog_insert_congr(&mut self.congrs, m, v)?;
        }
        self.branch_vars = self.all_vars();
        self.branch_vars.extend(rhs.branch_vars);
        self.must_eqs.clear();
        Ok(self)
    }

    fn into_negated(mut self) -> Self {
        self.branch_vars = self.all_vars();
        self.must_eqs.clear();
        self
    }

    fn drop_var0_shift(&self) -> Result<Self, LiaCompileError> {
        let mut out = AbstractPlanSummary::empty();
        for (v, scale) in &self.cmp_scales {
            homog_insert_cmp_scaled(&mut out.cmp_scales, homog_shift_down(v), scale)?;
        }
        for (m, v) in &self.congrs {
            homog_insert_congr(&mut out.congrs, m.clone(), homog_shift_down(v))?;
        }
        for v in &self.must_eqs {
            let s = homog_shift_down(v);
            if !s.is_empty() {
                out.must_eqs.insert(s);
            }
        }
        for &v in &self.branch_vars {
            if v > 0 {
                out.branch_vars.insert(v - 1);
            }
        }
        Ok(out)
    }
}

fn bigint_gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    a = a.abs();
    b = b.abs();
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn abstract_summary_of_atom(a: &ConstIntAtom) -> Result<AbstractPlanSummary, LiaCompileError> {
    let hv = checked_affine_atom_shape(a)?;
    let mut out = AbstractPlanSummary::empty();
    let one = ExactInt::one();
    match a {
        ConstIntAtom::Cmp { op, .. } => {
            if !hv.is_empty() {
                homog_insert_cmp_scaled(&mut out.cmp_scales, hv.clone(), &one)?;
                if *op == CmpOp::Eq {
                    out.must_eqs.insert(hv);
                }
            }
        }
        ConstIntAtom::Congr { modulus, .. } => {
            homog_insert_congr(&mut out.congrs, ExactInt::from_i128(*modulus as i128), hv)?;
        }
    }
    Ok(out)
}

fn subst_candidate_into_vec(
    abs_e0: &ExactInt,
    rhs_vec: &HomogVec,
    v: &HomogVec,
) -> Result<HomogVec, LiaCompileError> {
    let Some(d) = v.get(&0) else {
        return Ok(homog_shift_down(v));
    };
    let g = exact_shape_gcd(d, &abs_e0);
    let d_p = exact_positive_quotient(d, &g);
    let c_p = exact_positive_quotient(abs_e0, &g);
    let v_rest = homog_shift_down(v);
    homog_linear_comb(&d_p, rhs_vec, &c_p, &v_rest)
}

fn check_plan_abstract(
    plan: &LiaQueryPlan,
    binders: &mut Vec<BinderKind>,
    outer_project_depth: usize,
) -> Result<AbstractPlanSummary, LiaCompileError> {
    enum Op<'a> {
        Enter(&'a LiaQueryPlan, usize),
        ExitNeg,
        ExitConj(usize),
        ExitDisj,
        ExitPrevNext,
        ExitAdom,
        ExitProject(usize),
    }
    let mut ops = vec![Op::Enter(plan, outer_project_depth)];
    let mut vals: Vec<AbstractPlanSummary> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, depth) => match node {
                LiaQueryPlan::Atom(a) => vals.push(abstract_summary_of_atom(a)?),
                LiaQueryPlan::Rel { args, .. } => {
                    let mut out = AbstractPlanSummary::empty();
                    let one = ExactInt::one();
                    for expr in args {
                        let hv = homog_from_expr(expr)?;
                        if !hv.is_empty() {
                            out.branch_vars.extend(hv.keys().copied());
                            homog_insert_cmp_scaled(&mut out.cmp_scales, hv, &one)?;
                        }
                    }
                    vals.push(out);
                }
                LiaQueryPlan::Tp(v) => {
                    let mut out = AbstractPlanSummary::empty();
                    let mut hv = BTreeMap::new();
                    hv.insert(*v, ExactInt::one());
                    let one = ExactInt::one();
                    homog_insert_cmp_scaled(&mut out.cmp_scales, hv.clone(), &one)?;
                    out.must_eqs.insert(hv);
                    vals.push(out);
                }
                LiaQueryPlan::Neg(p) => {
                    if let LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                        op: CmpOp::Ne,
                        lhs,
                        rhs,
                    }) = p.as_ref()
                    {
                        let hv = homog_from_diff(lhs, rhs)?;
                        let mut out = AbstractPlanSummary::empty();
                        if !hv.is_empty() {
                            let one = ExactInt::one();
                            out.branch_vars.extend(hv.keys().copied());
                            homog_insert_cmp_scaled(&mut out.cmp_scales, hv.clone(), &one)?;
                            out.must_eqs.insert(hv);
                        }
                        vals.push(out);
                    } else {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, depth));
                    }
                }
                LiaQueryPlan::Conj(_, _) => {
                    let mut stack = vec![node];
                    let mut items = Vec::new();
                    while let Some(cur) = stack.pop() {
                        if let LiaQueryPlan::Conj(p, q) = cur {
                            stack.push(q);
                            stack.push(p);
                        } else {
                            items.push(cur);
                        }
                    }
                    ops.push(Op::ExitConj(items.len()));
                    for item in items.into_iter().rev() {
                        ops.push(Op::Enter(item, depth));
                    }
                }
                LiaQueryPlan::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q, depth));
                    ops.push(Op::Enter(p, depth));
                }
                LiaQueryPlan::Prev(iv, p) | LiaQueryPlan::Next(iv, p) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitPrevNext);
                    ops.push(Op::Enter(p, depth));
                }
                LiaQueryPlan::Once(iv, p) | LiaQueryPlan::Eventually(iv, p) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p, depth));
                }
                LiaQueryPlan::Since(iv, p, q) | LiaQueryPlan::Until(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return Err(LiaCompileError::MalformedInterval);
                    }
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q, depth));
                    ops.push(Op::Enter(p, depth));
                }
                LiaQueryPlan::Adom(p) => {
                    ops.push(Op::ExitAdom);
                    binders.push(BinderKind::Adom);
                    ops.push(Op::Enter(p, depth));
                }
                LiaQueryPlan::Project(p) => {
                    let inner_depth = depth
                        .checked_add(1)
                        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                    ops.push(Op::ExitProject(depth));
                    binders.push(BinderKind::Project);
                    ops.push(Op::Enter(p, inner_depth));
                }
            },
            Op::ExitNeg => {
                let sp = vals.pop().unwrap();
                vals.push(sp.into_negated());
            }
            Op::ExitConj(n) => {
                let start = vals.len() - n;
                let mut iter = vals.drain(start..);
                let mut acc = iter.next().unwrap();
                for s in iter {
                    acc = acc.merge_conj(s)?;
                }
                vals.push(acc);
            }
            Op::ExitDisj => {
                let sq = vals.pop().unwrap();
                let sp = vals.pop().unwrap();
                vals.push(sp.merge_disj(sq)?);
            }
            Op::ExitPrevNext => {
                let mut sp = vals.pop().unwrap();
                sp.must_eqs.clear();
                vals.push(sp);
            }
            Op::ExitAdom => {
                binders.pop();
                let sp = vals.pop().unwrap();
                vals.push(sp.drop_var0_shift()?.into_negated());
            }
            Op::ExitProject(d) => {
                binders.pop();
                let sp = vals.pop().unwrap();
                vals.push(abstract_elim_project(sp, binders, d)?);
            }
        }
    }
    Ok(vals.pop().unwrap())
}

#[inline(never)]
fn abstract_elim_project(
    sp: AbstractPlanSummary,
    binders: &[BinderKind],
    outer_project_depth: usize,
) -> Result<AbstractPlanSummary, LiaCompileError> {
    let has_var0 = sp.cmp_scales.keys().any(|v| v.contains_key(&0))
        || sp.congrs.iter().any(|(_, v)| v.contains_key(&0));
    if !has_var0 {
        return sp.drop_var0_shift();
    }

    let mut all_vars = BTreeSet::new();
    for v in sp.cmp_scales.keys() {
        all_vars.extend(v.keys().copied());
    }
    for (_, v) in &sp.congrs {
        all_vars.extend(v.keys().copied());
    }
    let has_symbolic_outer_vars = all_vars.into_iter().any(|v| {
        if v == 0 {
            return false;
        }
        match binders.len().checked_sub(v) {
            Some(idx) => binders[idx] != BinderKind::Adom,
            None => true,
        }
    });

    let max_period = ExactInt::from_i128(MAX_LIA_ENUM_PERIOD as i128);
    let max_usize = ExactInt::from_i128(usize::MAX as i128);
    let max_i128 = ExactInt::from_i128(i128::MAX);

    // Unconditional non-conjunctive congruence period pre-check: even when outer symbolic
    // variables are present at compile time, temporal/branch folding at runtime can eliminate them
    // and dispatch `symbolic_elim_1_core` directly to `tiered_lia_decide_1` (`CutSample`).
    if sp.branch_vars.contains(&0) {
        let mut period = 1;
        for (m, v) in &sp.congrs {
            if v.contains_key(&0) {
                let factor = exact_shape_to_usize(m).ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                period = bounded_shape_lcm(period, factor)
                    .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
            }
        }
        if period.checked_mul(2).and_then(|x| x.checked_add(1)).is_none() {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
    }

    // Top-level Project (`outer_project_depth == 0`) or `!has_symbolic_outer_vars`
    // evaluates via `tiered_lia_decide_1` (`ExactInt` CRT for conjunctions, `CutSample` otherwise).
    if outer_project_depth == 0 || !has_symbolic_outer_vars {
        return Ok(AbstractPlanSummary::empty());
    }

    // Nested Project (`outer_project_depth >= 1`) WITH symbolic outer variables:
    let mut dep_cmps: Vec<(&HomogVec, &ExactInt)> = Vec::new();
    let mut free_cmps: Vec<(&HomogVec, &ExactInt)> = Vec::new();
    for (v, scale) in &sp.cmp_scales {
        if v.contains_key(&0) {
            dep_cmps.push((v, scale));
        } else {
            free_cmps.push((v, scale));
        }
    }
    let mut dep_congrs: Vec<&(ExactInt, HomogVec)> = Vec::new();
    let mut free_congrs: Vec<&(ExactInt, HomogVec)> = Vec::new();
    for item in &sp.congrs {
        if item.1.contains_key(&0) {
            dep_congrs.push(item);
        } else {
            free_congrs.push(item);
        }
    }

    let init_pass_through = || -> Result<AbstractPlanSummary, LiaCompileError> {
        let mut out = AbstractPlanSummary::empty();
        for &(v, scale) in &free_cmps {
            homog_insert_cmp_scaled(&mut out.cmp_scales, homog_shift_down(v), scale)?;
        }
        for (m, v) in &free_congrs {
            homog_insert_congr(&mut out.congrs, m.clone(), homog_shift_down(v))?;
        }
        for v in &sp.must_eqs {
            if !v.contains_key(&0) {
                let shifted = homog_shift_down(v);
                if !shifted.is_empty() {
                    out.must_eqs.insert(shifted);
                }
            }
        }
        Ok(out)
    };

    // Case 1: At least one unconditional `MustEq` touching `Var(0)` exists on the top-level Conj spine.
    // Order-independent across `free_guard`/`dep_elim` reordering: any `(v, scale_v)` whose unscaled
    // factor could have `1 <= |v_0| / scale_v <= m_best` can become the runtime pivot, while all
    // independent `MustEq` constraints survive untouched.
    let mut must_eqs_var0: Vec<&HomogVec> = Vec::new();
    for v in &sp.must_eqs {
        if v.contains_key(&0) {
            must_eqs_var0.push(v);
        }
    }

    if !must_eqs_var0.is_empty() {
        let m_best = must_eqs_var0
            .iter()
            .map(|v| v[&0].abs_int())
            .min()
            .expect("non-empty must_eqs_var0");

        let mut candidates: Vec<(&HomogVec, &ExactInt)> = Vec::new();
        for (v, scale_v) in &sp.cmp_scales {
            if let Some(c0) = v.get(&0) {
                let c0_abs = c0.abs_int();
                let min_c0 = exact_positive_quotient(&c0_abs, scale_v);
                if min_c0 <= m_best {
                    candidates.push((v, scale_v));
                }
            }
        }

        let mut out = init_pass_through()?;

        for &(cand, scale_e) in &candidates {
            let e0 = &cand[&0];
            let abs_e0 = e0.abs_int();
            if abs_e0 > max_usize || abs_e0 > max_i128 {
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
            let e_rest = homog_shift_down(cand);
            let rhs_vec = if e0.is_positive() {
                homog_scale(&ExactInt::from_i64(-1), &e_rest)?
            } else {
                e_rest
            };
            if abs_e0 > ExactInt::one() && !rhs_vec.is_empty() {
                homog_insert_congr(&mut out.congrs, abs_e0.clone(), rhs_vec.clone())?;
            }
            for &(v, scale_a) in &dep_cmps {
                let sub_v = subst_candidate_into_vec(&abs_e0, &rhs_vec, v)?;
                let raw_scale = scale_e.mul(scale_a);
                homog_insert_cmp_scaled(&mut out.cmp_scales, sub_v, &raw_scale)?;
            }
            for (m, v) in &dep_congrs {
                let d = &v[&0];
                let g = exact_shape_gcd(d, &abs_e0);
                let d_p = exact_positive_quotient(d, &g);
                let c_p = exact_positive_quotient(&abs_e0, &g);
                let scaled_m = c_p.mul(m);
                if scaled_m > max_period {
                    return Err(LiaCompileError::ModulusPeriodOverflow);
                }
                let v_rest = homog_shift_down(v);
                let sub_v = homog_linear_comb(&d_p, &rhs_vec, &c_p, &v_rest)?;
                homog_insert_congr(&mut out.congrs, scaled_m, sub_v)?;
            }
        }

        for &v in &sp.branch_vars {
            if v > 0 {
                out.branch_vars.insert(v - 1);
            }
        }
        if sp.branch_vars.contains(&0) {
            for v in out.cmp_scales.keys() {
                out.branch_vars.extend(v.keys().copied());
            }
            for (_, v) in &out.congrs {
                out.branch_vars.extend(v.keys().copied());
            }
        }
        return Ok(out);
    }

    // Case 2: No MustEq touching Var(0); Cooper bounds all possible GCD-reduced dynamic
    // 1-point substitutions as well as full unit-scaled cut-neighborhood expansion.
    let mut c0_set = BTreeSet::new();
    for &(v, _) in &dep_cmps {
        let c = exact_shape_to_usize(&v[&0].abs_int()).ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        c0_set.insert(c);
    }
    for (_, v) in &dep_congrs {
        let c = exact_shape_to_usize(&v[&0].abs_int()).ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        c0_set.insert(c);
    }
    let mut period = fold_bounded_shape_periods(&c0_set).0
        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
    let lcm_coeff = ExactInt::from_i128(period as i128);
    let mut g_of_congr: Vec<(ExactInt, HomogVec)> = Vec::with_capacity(dep_congrs.len());
    for (m, v) in &dep_congrs {
        let c0 = &v[&0];
        let q_abs = exact_positive_quotient(&lcm_coeff, &c0.abs_int());
        let scaled_m = q_abs.mul(m);
        if scaled_m > max_period {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        let factor = exact_shape_to_usize(&scaled_m).ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        period = bounded_shape_lcm(period, factor)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let q_signed = if c0.is_negative() { q_abs.neg() } else { q_abs };
        let g_v = homog_scale(&q_signed, &homog_shift_down(v))?;
        g_of_congr.push((scaled_m, g_v));
    }
    if period.checked_mul(2).and_then(|x| x.checked_add(1)).is_none() {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }

    let mut g_of_cmp: Vec<HomogVec> = Vec::with_capacity(dep_cmps.len());
    for &(v, _) in &dep_cmps {
        let c0 = &v[&0];
        let q_abs = exact_positive_quotient(&lcm_coeff, &c0.abs_int());
        let q_signed = if c0.is_negative() { q_abs.neg() } else { q_abs };
        let g_v = homog_scale(&q_signed, &homog_shift_down(v))?;
        g_of_cmp.push(g_v);
    }

    // (i) Var(0)-free factors pass through shifted (preserving prior scale and independent MustEqs).
    let mut out = init_pass_through()?;
    // (ii) -infinity constant-sample branch (`t = r`).
    for g_v in &g_of_cmp {
        homog_insert_cmp_scaled(&mut out.cmp_scales, g_v.clone(), &lcm_coeff)?;
    }
    for (scaled_m, g_v) in &g_of_congr {
        homog_insert_congr(&mut out.congrs, scaled_m.clone(), g_v.clone())?;
    }
    // (iii) Finite cut neighborhoods (`t = -g_1 + delta`).
    let pos_one = ExactInt::one();
    let neg_one = ExactInt::from_i64(-1);
    for g_1 in &g_of_cmp {
        if lcm_coeff > pos_one && !g_1.is_empty() {
            let neg_g1 = homog_scale(&neg_one, g_1)?;
            homog_insert_congr(&mut out.congrs, lcm_coeff.clone(), neg_g1)?;
        }
        for g_2 in &g_of_cmp {
            let cmp_v = homog_linear_comb(&pos_one, g_2, &neg_one, g_1)?;
            homog_insert_cmp_scaled(&mut out.cmp_scales, cmp_v, &lcm_coeff)?;
        }
        for (scaled_m, g_2) in &g_of_congr {
            let congr_v = homog_linear_comb(&pos_one, g_2, &neg_one, g_1)?;
            homog_insert_congr(&mut out.congrs, scaled_m.clone(), congr_v)?;
        }
    }

    out.branch_vars = out.all_vars();
    for &v in &sp.branch_vars {
        if v > 0 {
            out.branch_vars.insert(v - 1);
        }
    }
    Ok(out)
}

fn check_exec_abstract(exec: &LiaExecutableQuery) -> Result<(), LiaCompileError> {
    let mut stack = vec![exec];
    while let Some((plan, mut binders)) = lia_next_affine_admission(&mut stack)? {
        match lia_try_flat_shapes(plan, &binders) {
            Some(true) => continue,
            Some(false) => {},
            None => {
                if lia_try_indexed_shapes(plan,&binders).is_some() {
                    continue;
                }
            },
        }
        check_plan_abstract(plan, &mut binders, 0)?;
    }
    Ok(())
}

impl LiaQueryPlan {
    pub fn is_wf(&self) -> bool {
        let mut binders = Vec::new();
        check_plan_abstract(self, &mut binders, 0).is_ok()
    }

    fn resolve_var(v: VarId, subs: &[Option<ExactInt>]) -> ConstIntAffineExpr {
        if v < subs.len() {
            let idx = subs.len() - 1 - v;
            match &subs[idx] {
                Some(d) => ConstIntAffineExpr::Const(d.clone()),
                None => {
                    let target = subs[idx + 1..].iter().filter(|x| x.is_none()).count();
                    ConstIntAffineExpr::Var(target)
                }
            }
        } else {
            let num_none = subs.iter().filter(|x| x.is_none()).count();
            ConstIntAffineExpr::Var(num_none + (v - subs.len()))
        }
    }

    fn resolve_affine_diff_canonical(
        lhs: &ConstIntAffineExpr,
        rhs: Option<&ConstIntAffineExpr>,
        subs: &[Option<ExactInt>],
    ) -> Result<ConstIntAffineExpr, LiaCompileError> {
        let num_none = subs.iter().filter(|x| x.is_none()).count();
        let mut const_term = BigInt::from(0);
        let mut vars: BTreeMap<VarId, BigInt> = BTreeMap::new();
        let mut stack: Vec<(&ConstIntAffineExpr, BigInt)> = Vec::new();
        stack.push((lhs, BigInt::from(1)));
        if let Some(r) = rhs {
            stack.push((r, BigInt::from(-1)));
        }
        while let Some((node, scale)) = stack.pop() {
            if scale.is_zero() {
                continue;
            }
            match node {
                ConstIntAffineExpr::Const(c) => {
                    const_term += scale * c.to_bigint();
                }
                ConstIntAffineExpr::Var(v) => {
                    if *v < subs.len() {
                        let idx = subs.len() - 1 - *v;
                        match &subs[idx] {
                            Some(d) => {
                                const_term += scale * d.to_bigint();
                            }
                            None => {
                                let target = subs[idx + 1..].iter().filter(|x| x.is_none()).count();
                                *vars.entry(target).or_insert_with(|| BigInt::from(0)) += scale;
                            }
                        }
                    } else {
                        *vars
                            .entry(num_none + (*v - subs.len()))
                            .or_insert_with(|| BigInt::from(0)) += scale;
                    }
                }
                ConstIntAffineExpr::Add(a, b) => {
                    stack.push((b, scale.clone()));
                    stack.push((a, scale));
                }
                ConstIntAffineExpr::Sub(a, b) => {
                    stack.push((b, -scale.clone()));
                    stack.push((a, scale));
                }
                ConstIntAffineExpr::Smul(c, a) => {
                    stack.push((a, scale * c.to_bigint()));
                }
            }
        }
        let max_i128 = BigInt::from(i128::MAX);
        let mut acc = ConstIntAffineExpr::Const(ExactInt::from_bigint(const_term));
        for (v, c) in vars {
            if c.is_zero() {
                continue;
            }
            if c.abs() > max_i128 {
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
            let c_i128 = i128::try_from(&c).map_err(|_| LiaCompileError::ModulusPeriodOverflow)?;
            let term =
                ConstIntAffineExpr::smul_s(ExactInt::from_i128(c_i128), ConstIntAffineExpr::Var(v));
            acc = ConstIntAffineExpr::add_s(term, acc);
        }
        Ok(acc)
    }

    fn resolve_affine_expr(
        expr: &ConstIntAffineExpr,
        subs: &[Option<ExactInt>],
    ) -> Result<ConstIntAffineExpr, LiaCompileError> {
        Self::resolve_affine_diff_canonical(expr, None, subs)
    }

    pub fn instantiate(
        &self,
        trace: &IntIndexedTrace,
        i: usize,
    ) -> Result<QFIntFormula, LiaCompileError> {
        let mut subs = Vec::new();
        self.instantiate_with(trace, i, &mut subs)
    }

    pub fn instantiate_with(
        &self,
        trace: &IntIndexedTrace,
        i: usize,
        subs: &mut Vec<Option<ExactInt>>,
    ) -> Result<QFIntFormula, LiaCompileError> {
        enum Op<'a> {
            Enter(&'a LiaQueryPlan, usize),
            ExitNeg,
            AfterConjLeft(&'a LiaQueryPlan, usize),
            ExitConj,
            AfterDisjLeft(&'a LiaQueryPlan, usize),
            ExitDisj,
            PopSub,
            AdomStep {
                p: &'a LiaQueryPlan,
                cur_i: usize,
                dom: Vec<ExactInt>,
                idx: usize,
                acc: Vec<QFIntFormula>,
            },
            ExitProject,
            TemporalOrStep {
                p: &'a LiaQueryPlan,
                j_cur: usize,
                j_end: usize,
                acc: Vec<QFIntFormula>,
            },
            SinceUntilAfterRight {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                is_since: bool,
                anchor_i: usize,
                j_cur: usize,
                j_end: usize,
                acc: Vec<QFIntFormula>,
            },
            SinceUntilAfterMid {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                is_since: bool,
                anchor_i: usize,
                j_cur: usize,
                j_end: usize,
                acc: Vec<QFIntFormula>,
                right: QFIntFormula,
                k_cur: usize,
                k_end: usize,
                mid_acc: Vec<QFIntFormula>,
            },
        }
        let orig_subs_len = subs.len();
        let res = (|| -> Result<QFIntFormula, LiaCompileError> {
            let mut ops = vec![Op::Enter(self, i)];
            let mut vals: Vec<QFIntFormula> = Vec::new();
            while let Some(op) = ops.pop() {
                match op {
                    Op::Enter(node, cur_i) => match node {
                        LiaQueryPlan::Atom(a) => {
                            let norm = match a {
                                ConstIntAtom::Cmp { op, lhs, rhs } => ConstIntAtom::Cmp {
                                    op: *op,
                                    lhs: Self::resolve_affine_diff_canonical(lhs, Some(rhs), subs)?,
                                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                                },
                                ConstIntAtom::Congr { expr, modulus, rem } => {
                                    if *modulus == 0 {
                                        return Err(LiaCompileError::InvalidModulus);
                                    }
                                    ConstIntAtom::Congr {
                                        expr: Self::resolve_affine_expr(expr, subs)?,
                                        modulus: *modulus,
                                        rem: rem.clone(),
                                    }
                                }
                            };
                            vals.push(match norm.try_eval_const() {
                                Some(b) => QFIntFormula::from_bool(b),
                                None => QFIntFormula::Atom(norm),
                            });
                        }
                        LiaQueryPlan::Rel { rel, args } => {
                            let mut resolved_args = Vec::with_capacity(args.len());
                            for arg in args {
                                resolved_args.push(Self::resolve_affine_expr(arg, subs)?);
                            }
                            vals.push(instantiate_int_rel(trace, cur_i, true, rel, &resolved_args));
                        }
                        LiaQueryPlan::Tp(v) => {
                            let lhs = ConstIntAffineExpr::sub_s(
                                Self::resolve_var(*v, subs),
                                ConstIntAffineExpr::Const(ExactInt::from_usize(
                                    trace.base_idx + cur_i,
                                )),
                            )
                            .canonicalize()?;
                            let atom = ConstIntAtom::Cmp {
                                op: CmpOp::Eq,
                                lhs,
                                rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                            };
                            vals.push(match atom.try_eval_const() {
                                Some(b) => QFIntFormula::from_bool(b),
                                None => QFIntFormula::Atom(atom),
                            });
                        }
                        LiaQueryPlan::Neg(p) => {
                            ops.push(Op::ExitNeg);
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Conj(p, q) => {
                            ops.push(Op::AfterConjLeft(q, cur_i));
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Disj(p, q) => {
                            ops.push(Op::AfterDisjLeft(q, cur_i));
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Prev(interval, p) => {
                            if cur_i > 0 {
                                let delta = trace.ts()[cur_i].sub(&trace.ts()[cur_i - 1]);
                                if interval.contains(&delta) {
                                    ops.push(Op::Enter(p, cur_i - 1));
                                } else {
                                    vals.push(QFIntFormula::falsum());
                                }
                            } else {
                                vals.push(QFIntFormula::falsum());
                            }
                        }
                        LiaQueryPlan::Next(interval, p) => {
                            if cur_i + 1 < trace.ts().len() {
                                let delta = trace.ts()[cur_i + 1].sub(&trace.ts()[cur_i]);
                                if interval.contains(&delta) {
                                    ops.push(Op::Enter(p, cur_i + 1));
                                } else {
                                    vals.push(QFIntFormula::falsum());
                                }
                            } else {
                                vals.push(QFIntFormula::falsum());
                            }
                        }
                        LiaQueryPlan::Adom(p) => {
                            let dom = trace.active_domain_values();
                            if dom.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                subs.push(Some(dom[0].clone()));
                                ops.push(Op::AdomStep {
                                    p,
                                    cur_i,
                                    dom,
                                    idx: 0,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::PopSub);
                                ops.push(Op::Enter(p, cur_i));
                            }
                        }
                        LiaQueryPlan::Project(p) => {
                            subs.push(None);
                            ops.push(Op::ExitProject);
                            ops.push(Op::PopSub);
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Once(interval, p) => {
                            let range =
                                crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    j_cur: range.start,
                                    j_end: range.end,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(p, range.start));
                            }
                        }
                        LiaQueryPlan::Eventually(interval, p) => {
                            let range =
                                crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    j_cur: range.start,
                                    j_end: range.end,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(p, range.start));
                            }
                        }
                        LiaQueryPlan::Since(interval, p, q) => {
                            let range =
                                crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    is_since: true,
                                    anchor_i: cur_i,
                                    j_cur: range.start,
                                    j_end: range.end,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(q, range.start));
                            }
                        }
                        LiaQueryPlan::Until(interval, p, q) => {
                            let range =
                                crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    is_since: false,
                                    anchor_i: cur_i,
                                    j_cur: range.start,
                                    j_end: range.end,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(q, range.start));
                            }
                        }
                    },
                    Op::ExitNeg => {
                        let p = vals.pop().unwrap();
                        vals.push(qf_neg_folded(p));
                    }
                    Op::AfterConjLeft(q, cur_i) => {
                        if vals.last().unwrap().as_const_bool_shallow() != Some(false) {
                            ops.push(Op::ExitConj);
                            ops.push(Op::Enter(q, cur_i));
                        }
                    }
                    Op::ExitConj => {
                        let q = vals.pop().unwrap();
                        let p = vals.pop().unwrap();
                        vals.push(qf_conj_folded(p, q));
                    }
                    Op::AfterDisjLeft(q, cur_i) => {
                        if vals.last().unwrap().as_const_bool_shallow() != Some(true) {
                            ops.push(Op::ExitDisj);
                            ops.push(Op::Enter(q, cur_i));
                        }
                    }
                    Op::ExitDisj => {
                        let q = vals.pop().unwrap();
                        let p = vals.pop().unwrap();
                        vals.push(qf_disj_folded(p, q));
                    }
                    Op::PopSub => {
                        subs.pop();
                    }
                    Op::AdomStep {
                        p,
                        cur_i,
                        dom,
                        mut idx,
                        mut acc,
                    } => {
                        let sub = vals.pop().unwrap();
                        match sub.as_const_bool_shallow() {
                            Some(true) => {
                                vals.push(QFIntFormula::verum());
                                continue;
                            }
                            Some(false) => {}
                            None => acc.push(sub),
                        }
                        idx += 1;
                        if idx < dom.len() {
                            subs.push(Some(dom[idx].clone()));
                            ops.push(Op::AdomStep {
                                p,
                                cur_i,
                                dom,
                                idx,
                                acc,
                            });
                            ops.push(Op::PopSub);
                            ops.push(Op::Enter(p, cur_i));
                        } else {
                            vals.push(or_all_int(acc.into_iter()));
                        }
                    }
                    Op::ExitProject => {
                        let inner = vals.pop().unwrap();
                        vals.push(inner.canonicalize()?.symbolic_elim_1()?);
                    }
                    Op::TemporalOrStep {
                        p,
                        mut j_cur,
                        j_end,
                        mut acc,
                    } => {
                        let sub = vals.pop().unwrap();
                        match sub.as_const_bool_shallow() {
                            Some(true) => {
                                vals.push(QFIntFormula::verum());
                                continue;
                            }
                            Some(false) => {}
                            None => acc.push(sub),
                        }
                        j_cur += 1;
                        if j_cur < j_end {
                            ops.push(Op::TemporalOrStep {
                                p,
                                j_cur,
                                j_end,
                                acc,
                            });
                            ops.push(Op::Enter(p, j_cur));
                        } else {
                            vals.push(or_all_int(acc.into_iter()));
                        }
                    }
                    Op::SinceUntilAfterRight {
                        p,
                        q,
                        is_since,
                        anchor_i,
                        mut j_cur,
                        j_end,
                        mut acc,
                    } => {
                        let right = vals.pop().unwrap();
                        if right.as_const_bool_shallow() != Some(false) {
                            let (k_start, k_end) = if is_since {
                                (j_cur + 1, anchor_i + 1)
                            } else {
                                (anchor_i, j_cur)
                            };
                            if k_start < k_end {
                                ops.push(Op::SinceUntilAfterMid {
                                    p,
                                    q,
                                    is_since,
                                    anchor_i,
                                    j_cur,
                                    j_end,
                                    acc,
                                    right,
                                    k_cur: k_start,
                                    k_end,
                                    mid_acc: Vec::new(),
                                });
                                ops.push(Op::Enter(p, k_start));
                                continue;
                            }
                            let branch = qf_conj_folded(right, QFIntFormula::verum());
                            match branch.as_const_bool_shallow() {
                                Some(true) => {
                                    vals.push(QFIntFormula::verum());
                                    continue;
                                }
                                Some(false) => {}
                                None => acc.push(branch),
                            }
                        }
                        j_cur += 1;
                        if j_cur < j_end {
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                is_since,
                                anchor_i,
                                j_cur,
                                j_end,
                                acc,
                            });
                            ops.push(Op::Enter(q, j_cur));
                        } else {
                            vals.push(or_all_int(acc.into_iter()));
                        }
                    }
                    Op::SinceUntilAfterMid {
                        p,
                        q,
                        is_since,
                        anchor_i,
                        mut j_cur,
                        j_end,
                        mut acc,
                        right,
                        mut k_cur,
                        k_end,
                        mut mid_acc,
                    } => {
                        let mk = vals.pop().unwrap();
                        let mut all_ok = true;
                        match mk.as_const_bool_shallow() {
                            Some(false) => {
                                all_ok = false;
                            }
                            Some(true) => {}
                            None => mid_acc.push(mk),
                        }
                        if all_ok {
                            k_cur += 1;
                            if k_cur < k_end {
                                ops.push(Op::SinceUntilAfterMid {
                                    p,
                                    q,
                                    is_since,
                                    anchor_i,
                                    j_cur,
                                    j_end,
                                    acc,
                                    right,
                                    k_cur,
                                    k_end,
                                    mid_acc,
                                });
                                ops.push(Op::Enter(p, k_cur));
                                continue;
                            }
                            let mids = and_all_int(mid_acc.into_iter());
                            let branch = qf_conj_folded(right, mids);
                            match branch.as_const_bool_shallow() {
                                Some(true) => {
                                    vals.push(QFIntFormula::verum());
                                    continue;
                                }
                                Some(false) => {}
                                None => acc.push(branch),
                            }
                        }
                        j_cur += 1;
                        if j_cur < j_end {
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                is_since,
                                anchor_i,
                                j_cur,
                                j_end,
                                acc,
                            });
                            ops.push(Op::Enter(q, j_cur));
                        } else {
                            vals.push(or_all_int(acc.into_iter()));
                        }
                    }
                }
            }
            Ok(vals.pop().unwrap())
        })();
        if res.is_err() {
            subs.truncate(orig_subs_len);
        }
        res
    }

    pub(crate) fn min_env_len_at_u128(&self, base_depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![(self, base_depth)];
        while let Some((node, depth)) = stack.pop() {
            match node {
                LiaQueryPlan::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                LiaQueryPlan::Rel { args, .. } => {
                    for arg in args {
                        req = req.max(arg.min_env_len_at_u128(depth));
                    }
                }
                LiaQueryPlan::Tp(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                LiaQueryPlan::Neg(p)
                | LiaQueryPlan::Prev(_, p)
                | LiaQueryPlan::Once(_, p)
                | LiaQueryPlan::Next(_, p)
                | LiaQueryPlan::Eventually(_, p) => stack.push((p, depth)),
                LiaQueryPlan::Conj(p, q)
                | LiaQueryPlan::Disj(p, q)
                | LiaQueryPlan::Since(_, p, q)
                | LiaQueryPlan::Until(_, p, q) => {
                    stack.push((q, depth));
                    stack.push((p, depth));
                }
                LiaQueryPlan::Adom(p) | LiaQueryPlan::Project(p) => {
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
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
    ) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        if !trace.is_wf() || i >= trace.ts().len() {
            return Err(LiaCompileError::MalformedInterval);
        }
        let mut binders = Vec::new();
        check_plan_abstract(self, &mut binders, 0)?;
        if env.len() < self.min_env_len() {
            return Err(LiaCompileError::MalformedInterval);
        }
        self.eval_local_unchecked(trace, i, env)
    }

    fn eval_project(
        &self,
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
        eager_bytes: usize,
    ) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        let Self::Project(inner) = self else { unreachable!() };
        let mut matrix = self;
        let mut variables = 0usize;
        while let Self::Project(body) = matrix {
            variables += 1;
            matrix = body;
        }
        if variables >= 3 {
            let mut subs: Vec<Option<ExactInt>> = env.iter().rev().cloned().map(Some).collect();
            let width = subs.len().checked_add(variables)
                .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
            subs.resize_with(width, || None);
            let qf = matrix.instantiate_with(trace, i, &mut subs)?;
            if let Ok(answer) = QFIntFormula::decide_streamed_existentials(qf, variables) {
                return Ok(answer);
            }
            // Preserve the factored symbolic path if the combined period of a
            // streamed branch exceeds the limit.
        }
        let mut subs: Vec<Option<ExactInt>> = env.iter().rev().cloned().map(Some).collect();
        subs.push(None);
        let (next, negate_inner) = match &**inner {
            Self::Neg(p) => (&**p, true),
            p => (p, false),
        };
        let qf = if let Self::Project(matrix) = next {
            // Mirror instantiate_with/ExitProject. Keep both bound coordinates
            // symbolic and substitute all other inputs before eliminating z.
            subs.push(None);
            let formula = matrix.instantiate_with(trace, i, &mut subs)?.canonicalize()?;
            let projected = match QFIntFormula::symbolic_elim_1_norm(formula.canonicalize()?, eager_bytes) {
                Ok(qf) => qf,
                Err(ProjectionFailure::Compile(error)) => return Err(error),
                Err(reason) => {
                    // One positive slice suffices. An empty slice proves nothing.
                    if let Some(probed_excl) = project_on_zero_slice(self, env) {
                        return Ok((true, LiaRqcTierUsed::Helly { probed_excl }));
                    }
                    match formula.decide_streamed_pair(negate_inner) {
                        Ok(answer) => return Ok(answer),
                        // Factoring may make a symbolic elimination feasible even
                        // when the entire matrix has an excessive joint period.
                        // A soft allocation budget must not reject such a query.
                        Err(_) if matches!(reason, ProjectionFailure::PreferStream) => {
                            formula.symbolic_elim_1()?
                        }
                        Err(_) => return Err(reason.public_error()),
                    }
                }
            };
            if negate_inner { qf_neg_folded(projected) } else { projected }
        } else {
            inner.instantiate_with(trace, i, &mut subs)?
        };
        let lra = qf.canonicalize()?.linearize(&[])
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        tiered_lia_decide_1(&lra)
    }

    fn eval_local_unchecked(
        &self,
        trace: &IntIndexedTrace,
        i: usize,
        env: &[ExactInt],
    ) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
        enum Op<'a> {
            Enter(&'a LiaQueryPlan, usize),
            ExitNeg,
            AfterConjLeft(&'a LiaQueryPlan, usize),
            AfterDisjLeft(&'a LiaQueryPlan, usize),
            PopEnv,
            AdomStep {
                p: &'a LiaQueryPlan,
                cur_i: usize,
                dom: Vec<ExactInt>,
                idx: usize,
            },
            TemporalOrStep {
                p: &'a LiaQueryPlan,
                j_cur: usize,
                j_end: usize,
            },
            SinceUntilAfterRight {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                is_since: bool,
                anchor_i: usize,
                j_cur: usize,
                j_end: usize,
            },
            SinceUntilAfterMid {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                is_since: bool,
                anchor_i: usize,
                j_cur: usize,
                j_end: usize,
                k_cur: usize,
                k_end: usize,
            },
        }
        let default_tier = LiaRqcTierUsed::Helly {
            probed_excl: false,
        };
        let mut ops = vec![Op::Enter(self, i)];
        let mut vals: Vec<(bool, LiaRqcTierUsed)> = Vec::new();
        let mut envs: Vec<Vec<ExactInt>> = vec![env.to_vec()];
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, cur_i) => {
                    let cur_env = envs.last().unwrap();
                    match node {
                        LiaQueryPlan::Atom(a) => vals.push((
                            a.eval_int(cur_env).ok_or(LiaCompileError::MalformedInterval)?,
                            default_tier,
                        )),
                        LiaQueryPlan::Rel { rel, args } => {
                            let matched = lia_eval_relation(&trace.snapshots()[cur_i], rel, args, cur_env)
                                .ok_or(LiaCompileError::MalformedInterval)?;
                            vals.push((matched, default_tier));
                        }
                        LiaQueryPlan::Tp(v) => {
                            let matched = lia_eval_timepoint(trace, cur_i, *v, cur_env)
                                .ok_or(LiaCompileError::MalformedInterval)?;
                            vals.push((matched, default_tier));
                        }
                        LiaQueryPlan::Neg(p) => {
                            ops.push(Op::ExitNeg);
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Conj(p, q) => {
                            ops.push(Op::AfterConjLeft(q, cur_i));
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Disj(p, q) => {
                            ops.push(Op::AfterDisjLeft(q, cur_i));
                            ops.push(Op::Enter(p, cur_i));
                        }
                        LiaQueryPlan::Adom(p) => {
                            let dom = trace.active_domain_values();
                            if dom.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                let mut extended =
                                    Vec::with_capacity(cur_env.len().saturating_add(1));
                                extended.push(dom[0].clone());
                                extended.extend_from_slice(cur_env);
                                envs.push(extended);
                                ops.push(Op::AdomStep {
                                    p,
                                    cur_i,
                                    dom,
                                    idx: 0,
                                });
                                ops.push(Op::PopEnv);
                                ops.push(Op::Enter(p, cur_i));
                            }
                        }
                        LiaQueryPlan::Project(_) => {
                            vals.push(node.eval_project(trace, cur_i, cur_env, EAGER_PAIR_BYTES)?);
                        }
                        LiaQueryPlan::Prev(interval, p) => {
                            if cur_i > 0 {
                                let delta = trace.ts()[cur_i].sub(&trace.ts()[cur_i - 1]);
                                if interval.contains(&delta) {
                                    ops.push(Op::Enter(p, cur_i - 1));
                                } else {
                                    vals.push((false, default_tier));
                                }
                            } else {
                                vals.push((false, default_tier));
                            }
                        }
                        LiaQueryPlan::Next(interval, p) => {
                            if cur_i + 1 < trace.ts().len() {
                                let delta = trace.ts()[cur_i + 1].sub(&trace.ts()[cur_i]);
                                if interval.contains(&delta) {
                                    ops.push(Op::Enter(p, cur_i + 1));
                                } else {
                                    vals.push((false, default_tier));
                                }
                            } else {
                                vals.push((false, default_tier));
                            }
                        }
                        LiaQueryPlan::Once(interval, p) => {
                            let range =
                                crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    j_cur: range.start,
                                    j_end: range.end,
                                });
                                ops.push(Op::Enter(p, range.start));
                            }
                        }
                        LiaQueryPlan::Eventually(interval, p) => {
                            let range =
                                crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    j_cur: range.start,
                                    j_end: range.end,
                                });
                                ops.push(Op::Enter(p, range.start));
                            }
                        }
                        LiaQueryPlan::Since(interval, p, q) => {
                            let range =
                                crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    is_since: true,
                                    anchor_i: cur_i,
                                    j_cur: range.start,
                                    j_end: range.end,
                                });
                                ops.push(Op::Enter(q, range.start));
                            }
                        }
                        LiaQueryPlan::Until(interval, p, q) => {
                            let range =
                                crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                            if range.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    is_since: false,
                                    anchor_i: cur_i,
                                    j_cur: range.start,
                                    j_end: range.end,
                                });
                                ops.push(Op::Enter(q, range.start));
                            }
                        }
                    }
                }
                Op::ExitNeg => {
                    let (b, t) = vals.pop().unwrap();
                    vals.push((!b, t));
                }
                Op::AfterConjLeft(q, cur_i) => {
                    if vals.last().unwrap().0 {
                        vals.pop();
                        ops.push(Op::Enter(q, cur_i));
                    }
                }
                Op::AfterDisjLeft(q, cur_i) => {
                    if !vals.last().unwrap().0 {
                        vals.pop();
                        ops.push(Op::Enter(q, cur_i));
                    }
                }
                Op::PopEnv => {
                    envs.pop();
                }
                Op::AdomStep {
                    p,
                    cur_i,
                    dom,
                    mut idx,
                } => {
                    let (b, _) = vals.pop().unwrap();
                    if b {
                        vals.push((true, default_tier));
                        continue;
                    }
                    idx += 1;
                    if idx < dom.len() {
                        let base_env = envs.last().unwrap();
                        let mut extended = Vec::with_capacity(base_env.len().saturating_add(1));
                        extended.push(dom[idx].clone());
                        extended.extend_from_slice(base_env);
                        envs.push(extended);
                        ops.push(Op::AdomStep { p, cur_i, dom, idx });
                        ops.push(Op::PopEnv);
                        ops.push(Op::Enter(p, cur_i));
                    } else {
                        vals.push((false, default_tier));
                    }
                }
                Op::TemporalOrStep {
                    p,
                    mut j_cur,
                    j_end,
                } => {
                    let (b, _) = vals.pop().unwrap();
                    if b {
                        vals.push((true, default_tier));
                        continue;
                    }
                    j_cur += 1;
                    if j_cur < j_end {
                        ops.push(Op::TemporalOrStep { p, j_cur, j_end });
                        ops.push(Op::Enter(p, j_cur));
                    } else {
                        vals.push((false, default_tier));
                    }
                }
                Op::SinceUntilAfterRight {
                    p,
                    q,
                    is_since,
                    anchor_i,
                    mut j_cur,
                    j_end,
                } => {
                    let (b_right, _) = vals.pop().unwrap();
                    if b_right {
                        let (k_start, k_end) = if is_since {
                            (j_cur + 1, anchor_i + 1)
                        } else {
                            (anchor_i, j_cur)
                        };
                        if k_start < k_end {
                            ops.push(Op::SinceUntilAfterMid {
                                p,
                                q,
                                is_since,
                                anchor_i,
                                j_cur,
                                j_end,
                                k_cur: k_start,
                                k_end,
                            });
                            ops.push(Op::Enter(p, k_start));
                            continue;
                        }
                        vals.push((true, default_tier));
                        continue;
                    }
                    j_cur += 1;
                    if j_cur < j_end {
                        ops.push(Op::SinceUntilAfterRight {
                            p,
                            q,
                            is_since,
                            anchor_i,
                            j_cur,
                            j_end,
                        });
                        ops.push(Op::Enter(q, j_cur));
                    } else {
                        vals.push((false, default_tier));
                    }
                }
                Op::SinceUntilAfterMid {
                    p,
                    q,
                    is_since,
                    anchor_i,
                    mut j_cur,
                    j_end,
                    mut k_cur,
                    k_end,
                } => {
                    let (b_mid, _) = vals.pop().unwrap();
                    if b_mid {
                        k_cur += 1;
                        if k_cur < k_end {
                            ops.push(Op::SinceUntilAfterMid {
                                p,
                                q,
                                is_since,
                                anchor_i,
                                j_cur,
                                j_end,
                                k_cur,
                                k_end,
                            });
                            ops.push(Op::Enter(p, k_cur));
                            continue;
                        }
                        vals.push((true, default_tier));
                        continue;
                    }
                    j_cur += 1;
                    if j_cur < j_end {
                        ops.push(Op::SinceUntilAfterRight {
                            p,
                            q,
                            is_since,
                            anchor_i,
                            j_cur,
                            j_end,
                        });
                        ops.push(Op::Enter(q, j_cur));
                    } else {
                        vals.push((false, default_tier));
                    }
                }
            }
        }
        Ok(vals.pop().unwrap())
    }
}

impl LiaExecutableQuery {
    pub fn is_wf(&self) -> bool {
        check_exec_abstract(self).is_ok()
    }
}

verus! {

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

} // verus!

impl_iter_ast! {
    ty: LiaExecutableQuery,
    eq: true,
    dummy: LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0)),
    leaves_tuple: [Affine, Parametric],
    leaves_struct: [],
    unary: [Neg, Adom],
    unary_scalar: [Prev, Next, Once, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

impl LiaExecutableQuery {
    pub fn min_env_len(&self) -> usize {
        let mut req = 0usize;
        let mut stack = vec![(self, 0u128)];
        while let Some((node, depth)) = stack.pop() {
            match node {
                LiaExecutableQuery::Affine(p) => {
                    req = req.max(p.min_env_len_at_u128(depth));
                }
                LiaExecutableQuery::Parametric(m) => {
                    req = req.max(m.min_env_len_at_u128(depth));
                }
                LiaExecutableQuery::Neg(p)
                | LiaExecutableQuery::Prev(_, p)
                | LiaExecutableQuery::Next(_, p)
                | LiaExecutableQuery::Once(_, p)
                | LiaExecutableQuery::Eventually(_, p) => stack.push((p, depth)),
                LiaExecutableQuery::Conj(p, q)
                | LiaExecutableQuery::Disj(p, q)
                | LiaExecutableQuery::Since(_, p, q)
                | LiaExecutableQuery::Until(_, p, q) => {
                    stack.push((q, depth));
                    stack.push((p, depth));
                }
                LiaExecutableQuery::Adom(p) => stack.push((p, depth.saturating_add(1))),
            }
        }
        req
    }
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

fn clone_int_snapshot(s: &IntSnapshot) -> (res: IntSnapshot)
    ensures
        res == *s,
{
    IntSnapshot { relations: s.relations.clone() }
}

/// Finite monotone-timestamp trace with exact integer data tuples (`CRV.IntIndexedTrace`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct IntIndexedTrace {
    pub(crate) ts: Vec<ExactRat>,
    pub(crate) snapshots: Vec<IntSnapshot>,
    pub(crate) base_idx: usize,
    pub(crate) range: Option<(usize, usize)>,
}

impl IntIndexedTrace {
    pub closed spec fn ts_spec(&self) -> Seq<ExactRat> {
        match self.range {
            Some((lo, hi)) if lo <= hi && hi <= self.ts@.len() && hi <= self.snapshots@.len() =>
                self.ts@.subrange(lo as int, hi as int),
            _ => self.ts@,
        }
    }

    pub closed spec fn snapshots_spec(&self) -> Seq<IntSnapshot> {
        match self.range {
            Some((lo, hi)) if lo <= hi && hi <= self.ts@.len() && hi <= self.snapshots@.len() =>
                self.snapshots@.subrange(lo as int, hi as int),
            _ => self.snapshots@,
        }
    }

    pub closed spec fn base_idx_spec(&self) -> usize {
        self.base_idx
    }

    pub open spec fn wf_spec(&self) -> bool {
        0 < self.ts_spec().len()
            && self.ts_spec().len() == self.snapshots_spec().len()
            && self.base_idx_spec() + self.ts_spec().len() <= usize::MAX
            && monotone_times_spec(self.ts_spec())
    }

    pub open spec fn wf(&self) -> bool {
        self.wf_spec()
    }

    pub fn ts(&self) -> (res: &[ExactRat])
        ensures
            res@ == self.ts_spec(),
    {
        if let Some((lo, hi)) = self.range {
            if lo <= hi && hi <= self.ts.len() && hi <= self.snapshots.len() {
                return vstd::slice::slice_subrange(self.ts.as_slice(), lo, hi);
            }
        }
        self.ts.as_slice()
    }

    pub fn snapshots(&self) -> (res: &[IntSnapshot])
        ensures
            res@ == self.snapshots_spec(),
    {
        if let Some((lo, hi)) = self.range {
            if lo <= hi && hi <= self.ts.len() && hi <= self.snapshots.len() {
                return vstd::slice::slice_subrange(self.snapshots.as_slice(), lo, hi);
            }
        }
        self.snapshots.as_slice()
    }

    pub fn base_idx(&self) -> (res: usize)
        ensures
            res == self.base_idx_spec(),
    {
        self.base_idx
    }

    pub fn len(&self) -> (res: usize)
        ensures
            res == self.ts_spec().len(),
    {
        self.ts().len()
    }

    pub fn global_idx(&self, local_idx: usize) -> (res: usize)
        requires
            local_idx < self.ts_spec().len(),
            self.base_idx_spec() + self.ts_spec().len() <= usize::MAX,
        ensures
            res == self.base_idx_spec() + local_idx,
    {
        self.base_idx + local_idx
    }

    /// Runtime validation matching `IntIndexedTrace::wf()` / `wf_spec()` exactly.
    pub fn is_wf(&self) -> (b: bool)
        ensures
            b == self.wf(),
    {
        let ts = self.ts();
        let snapshots = self.snapshots();
        if ts.len() == 0
            || ts.len() != snapshots.len()
            || ts.len() > usize::MAX - self.base_idx
        {
            return false;
        }
        let mut k: usize = 0;
        while k < ts.len()
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                0 <= k <= ts@.len(),
                ts@.len() == snapshots@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] ts@[j]).wf(),
            decreases ts@.len() - k,
        {
            if !exact_rat_is_wf(&ts[k]) {
                return false;
            }
            k += 1;
        }
        let mut i: usize = 1;
        while i < ts.len()
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                1 <= i <= ts@.len(),
                forall|j: int| 0 <= j < ts@.len() ==> (#[trigger] ts@[j]).wf(),
                forall|a: int, b: int|
                    0 <= a < b < i ==> rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()),
            decreases ts@.len() - i,
        {
            if !ts[i - 1].le_rat(&ts[i]) {
                proof {
                    assert(0 <= (i - 1) < (i as int) < ts@.len());
                    assert(!rat_le(ts@[(i - 1) as int].view_rat(), ts@[i as int].view_rat()));
                }
                return false;
            }
            proof {
                assert forall|a: int, b: int|
                    0 <= a < b < i + 1
                    implies rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()) by {
                    if b == i && a < i - 1 {
                        ExactRat::lemma_rat_le_trans(
                            ts@[a].view_rat(),
                            ts@[i - 1].view_rat(),
                            ts@[i as int].view_rat(),
                        );
                    }
                };
            }
            i += 1;
        }
        true
    }

    pub fn try_new(ts: Vec<ExactRat>, snapshots: Vec<IntSnapshot>, base_idx: usize) -> (res: Option<Self>)
        ensures
            match res {
                Some(t) => t.wf()
                    && t.wf_spec()
                    && t.base_idx_spec() == base_idx
                    && t.base_idx_spec() + t.ts_spec().len() <= usize::MAX
                    && t.ts_spec() == ts@
                    && t.snapshots_spec() == snapshots@,
                None => true,
            },
    {
        if ts.len() == 0 || ts.len() != snapshots.len() || ts.len() > usize::MAX - base_idx {
            return None;
        }
        let mut k: usize = 0;
        while k < ts.len()
            invariant
                0 <= k <= ts@.len(),
                ts@.len() == snapshots@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] ts@[j]).wf(),
            decreases ts@.len() - k,
        {
            if !exact_rat_is_wf(&ts[k]) {
                return None;
            }
            k += 1;
        }
        let mut i: usize = 1;
        while i < ts.len()
            invariant
                1 <= i <= ts@.len(),
                forall|j: int| 0 <= j < ts@.len() ==> (#[trigger] ts@[j]).wf(),
                forall|a: int, b: int|
                    0 <= a < b < i ==> rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()),
            decreases ts@.len() - i,
        {
            if !ts[i - 1].le_rat(&ts[i]) {
                return None;
            }
            proof {
                assert forall|a: int, b: int|
                    0 <= a < b < i + 1
                    implies rat_le((#[trigger] ts@[a]).view_rat(), (#[trigger] ts@[b]).view_rat()) by {
                    if b == i && a < i - 1 {
                        ExactRat::lemma_rat_le_trans(
                            ts@[a].view_rat(),
                            ts@[i - 1].view_rat(),
                            ts@[i as int].view_rat(),
                        );
                    }
                };
            }
            i += 1;
        }
        Some(IntIndexedTrace {
            range: None,
            ts,
            snapshots,
            base_idx,
        })
    }

    /// Horizon-local trace slice preserving all equal-timestamp ties in
    /// `[ts[anchor] - dm, ts[anchor] + dp]` and rebasing `base_idx := base_idx + lo`.
    pub fn slice_trace(&self, anchor: usize, dm: &ExactRat, dp: &ExactRat) -> (res: (IntIndexedTrace, usize))
        requires
            self.wf_spec(),
            anchor < self.ts_spec().len(),
            dm.wf(),
            dp.wf(),
            rat_le(rat_zero(), dm.view_rat()),
            rat_le(rat_zero(), dp.view_rat()),
            self.base_idx_spec() + self.ts_spec().len() <= usize::MAX,
        ensures
            res.0.wf_spec(),
            res.1 <= anchor,
            (anchor - res.1) + res.0.ts_spec().len() <= self.ts_spec().len(),
            ({
                let lo: int = (anchor as int) - res.1 as int;
                let hi_excl: int = lo + res.0.ts_spec().len() as int;
                0 <= lo
                    && lo <= (anchor as int)
                    && (anchor as int) < hi_excl
                    && hi_excl <= self.ts_spec().len() as int
                    && res.0.ts_spec() =~= self.ts_spec().subrange(lo, hi_excl)
                    && res.0.snapshots_spec() =~= self.snapshots_spec().subrange(lo, hi_excl)
                    && res.0.base_idx_spec() == self.base_idx_spec() + lo
                    && (forall|k: int|
                        lo <= k <= (anchor as int)
                            ==> rat_le(rat_sub(self.ts_spec()[(anchor as int)].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()), dm.view_rat())
                            && rat_le(rat_sub(self.ts_spec()[(anchor as int)].view_rat(), dm.view_rat()), (#[trigger] self.ts_spec()[k]).view_rat()))
                        && (forall|k: int|
                            0 <= k < lo
                                ==> rat_lt(dm.view_rat(), rat_sub(self.ts_spec()[(anchor as int)].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()))
                                && rat_lt((#[trigger] self.ts_spec()[k]).view_rat(), rat_sub(self.ts_spec()[(anchor as int)].view_rat(), dm.view_rat())))
                        && (forall|k: int|
                            (anchor as int) <= k < hi_excl
                                ==> rat_le(rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[(anchor as int)].view_rat()), dp.view_rat())
                                && rat_le((#[trigger] self.ts_spec()[k]).view_rat(), rat_add(self.ts_spec()[(anchor as int)].view_rat(), dp.view_rat())))
                        && (forall|k: int|
                            hi_excl <= k < self.ts_spec().len() as int
                                ==> rat_lt(dp.view_rat(), rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[(anchor as int)].view_rat()))
                                && rat_lt(rat_add(self.ts_spec()[(anchor as int)].view_rat(), dp.view_rat()), (#[trigger] self.ts_spec()[k]).view_rat()))
            }),
            res.1 < res.0.ts_spec().len(),
            res.0.base_idx_spec() <= self.base_idx_spec() + anchor,
            res.0.base_idx_spec() + res.1 == self.base_idx_spec() + anchor,
            rat_eq(res.0.ts_spec()[res.1 as int].view_rat(), self.ts_spec()[anchor as int].view_rat()),
    {
        let ts = self.ts();
        let snapshots = self.snapshots();
        let t_anchor = &ts[anchor];
        let lo_bound = t_anchor.sub(dm);
        let hi_bound = t_anchor.add(dp);

        proof {
            lemma_rat_sub_window_bounds(
                ts@[anchor as int].view_rat(),
                dm.view_rat(),
                lo_bound.view_rat(),
                ts@[anchor as int].view_rat(),
            );
            lemma_rat_add_window_bounds(
                ts@[anchor as int].view_rat(),
                dp.view_rat(),
                hi_bound.view_rat(),
                ts@[anchor as int].view_rat(),
            );
        }

        let mut lo: usize = 0;
        let mut hi_l: usize = anchor;
        while lo < hi_l
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                self.wf_spec(),
                lo_bound.wf(),
                anchor < ts.len(),
                0 <= lo <= hi_l <= anchor,
                forall|k: int|
                    0 <= k < lo ==> rat_lt((#[trigger] ts@[k]).view_rat(), lo_bound.view_rat()),
                rat_le(lo_bound.view_rat(), ts@[hi_l as int].view_rat()),
            decreases hi_l - lo,
        {
            let mid = lo + (hi_l - lo) / 2;
            if ts[mid].lt_rat(&lo_bound) {
                proof {
                    assert forall|k: int| 0 <= k < mid + 1
                        implies rat_lt((#[trigger] ts@[k]).view_rat(), lo_bound.view_rat()) by {
                        if k < mid as int {
                            ExactRat::lemma_rat_le_lt_trans(
                                ts@[k].view_rat(),
                                ts@[mid as int].view_rat(),
                                lo_bound.view_rat(),
                            );
                        }
                    };
                }
                lo = mid + 1;
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(
                        ts@[mid as int].view_rat(),
                        lo_bound.view_rat(),
                    );
                }
                hi_l = mid;
            }
        }

        let mut hi: usize = anchor;
        let mut hi_r: usize = ts.len() - 1;
        while hi < hi_r
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                self.wf_spec(),
                hi_bound.wf(),
                anchor <= hi <= hi_r < ts.len(),
                rat_le(ts@[hi as int].view_rat(), hi_bound.view_rat()),
                forall|k: int|
                    hi_r < k < ts@.len() ==> rat_lt(hi_bound.view_rat(), (#[trigger] ts@[k]).view_rat()),
            decreases hi_r - hi,
        {
            let mid = hi + 1 + (hi_r - hi - 1) / 2;
            if ts[mid].le_rat(&hi_bound) {
                hi = mid;
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(
                        hi_bound.view_rat(),
                        ts@[mid as int].view_rat(),
                    );
                    assert forall|k: int| (mid as int - 1) < k < ts@.len()
                        implies rat_lt(hi_bound.view_rat(), (#[trigger] ts@[k]).view_rat()) by {
                        if k > mid as int {
                            ExactRat::lemma_rat_lt_le_trans(
                                hi_bound.view_rat(),
                                ts@[mid as int].view_rat(),
                                ts@[k].view_rat(),
                            );
                        }
                    };
                }
                hi_r = mid - 1;
            }
        }

        let mut sliced_ts: Vec<ExactRat> = Vec::new();
        let mut sliced_snaps: Vec<IntSnapshot> = Vec::new();
        let mut idx: usize = lo;
        while idx <= hi
            invariant
                ts@ == self.ts_spec(),
                snapshots@ == self.snapshots_spec(),
                self.wf_spec(),
                lo <= anchor <= hi < ts.len(),
                lo <= idx <= hi + 1,
                sliced_ts@.len() == idx - lo,
                sliced_snaps@.len() == idx - lo,
                monotone_times_spec(sliced_ts@),
                forall|k: int| 0 <= k < sliced_ts@.len() ==> sliced_ts@[k] == ts@[lo + k],
                forall|k: int| 0 <= k < sliced_snaps@.len() ==> sliced_snaps@[k] == snapshots@[lo + k],
            decreases (hi + 1) - idx,
        {
            sliced_ts.push(ts[idx].clone_rat());
            sliced_snaps.push(clone_int_snapshot(&snapshots[idx]));
            idx += 1;
        }

        let slice = IntIndexedTrace {
            range: None,
            ts: sliced_ts,
            snapshots: sliced_snaps,
            base_idx: self.base_idx + lo,
        };
        proof {
            let hi_excl: int = (hi as int) + 1;
            assert(slice.ts_spec() =~= self.ts_spec().subrange(lo as int, hi_excl));
            assert(slice.snapshots_spec() =~= self.snapshots_spec().subrange(lo as int, hi_excl));
            assert forall|k: int|
                (lo as int) <= k <= (anchor as int)
                implies rat_le(
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()),
                    dm.view_rat(),
                )
                && rat_le(
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), dm.view_rat()),
                    self.ts_spec()[k].view_rat(),
                ) by {
                if k > lo as int {
                    ExactRat::lemma_rat_le_trans(
                        lo_bound.view_rat(),
                        ts@[lo as int].view_rat(),
                        ts@[k].view_rat(),
                    );
                }
                lemma_rat_sub_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dm.view_rat(),
                    lo_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
            assert forall|k: int|
                0 <= k < (lo as int)
                implies rat_lt(
                    dm.view_rat(),
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()),
                )
                && rat_lt(
                    self.ts_spec()[k].view_rat(),
                    rat_sub(self.ts_spec()[anchor as int].view_rat(), dm.view_rat()),
                ) by {
                lemma_rat_sub_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dm.view_rat(),
                    lo_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
            assert forall|k: int|
                (anchor as int) <= k < hi_excl
                implies rat_le(
                    rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[anchor as int].view_rat()),
                    dp.view_rat(),
                )
                && rat_le(
                    self.ts_spec()[k].view_rat(),
                    rat_add(self.ts_spec()[anchor as int].view_rat(), dp.view_rat()),
                ) by {
                if k < hi as int {
                    ExactRat::lemma_rat_le_trans(
                        ts@[k].view_rat(),
                        ts@[hi as int].view_rat(),
                        hi_bound.view_rat(),
                    );
                }
                lemma_rat_add_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dp.view_rat(),
                    hi_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
            assert forall|k: int|
                hi_excl <= k < (self.ts_spec().len() as int)
                implies rat_lt(
                    dp.view_rat(),
                    rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[anchor as int].view_rat()),
                )
                && rat_lt(
                    rat_add(self.ts_spec()[anchor as int].view_rat(), dp.view_rat()),
                    self.ts_spec()[k].view_rat(),
                ) by {
                lemma_rat_add_window_bounds(
                    ts@[anchor as int].view_rat(),
                    dp.view_rat(),
                    hi_bound.view_rat(),
                    ts@[k].view_rat(),
                );
            };
        }
        (slice, anchor - lo)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiaEvalError {
    MalformedTrace,
    MalformedEnv,
    InvalidPlan,
    Compile(LiaCompileError),
}

// The Rust admission policy is stricter than mathematical well-formedness.
// These private ghost helpers mirror check_plan_abstract. All coefficients
// are mathematical integers until the same explicit machine bounds are tested.
// Map domains contain only nonzero coefficients.
#[cfg(verus_keep_ghost)]
type Shape = Map<int, int>;
#[cfg(verus_keep_ghost)]
type ScaledShape = (Shape, int);

#[cfg(verus_keep_ghost)]
ghost struct Admission {
    ok: bool,
    cmps: Set<ScaledShape>,
    mods: Set<ScaledShape>,
    forced: Set<Shape>,
    branch: Set<int>,
}

// Erased aliases allow the model to appear only in Ghost parameters.
#[cfg(not(verus_keep_ghost))]
type Shape = ();
#[cfg(not(verus_keep_ghost))]
type ScaledShape = ();
#[cfg(not(verus_keep_ghost))]
type Admission = ();

spec fn a_abs(a: int) -> int { if a < 0 { -a } else { a } }

spec fn a_gcd(a: int, b: int) -> int
    decreases a_abs(b),
{
    if b == 0 { a_abs(a) } else { a_gcd(a_abs(b), a_abs(a) % a_abs(b)) }
}

spec fn a_lcm(a: int, b: int) -> int {
    if a == 0 || b == 0 { 0 } else { (a_abs(a) / a_gcd(a, b)) * a_abs(b) }
}

spec fn periods(xs: Set<ScaledShape>) -> int {
    xs.fold(1int, |n: int, x: ScaledShape| a_lcm(n, x.1))
}

spec fn coeff(a: Shape, k: int) -> int { if a.dom().contains(k) { a[k] } else { 0 } }

spec fn combine_shape(c: int, a: Shape, d: int, b: Shape) -> Shape {
    let v = |k: int| c * coeff(a, k) + d * coeff(b, k);
    Map::new(a.dom().union(b.dom()).filter(|k: int| v(k) != 0), v)
}

spec fn shape_of(e: ConstIntAffineExpr) -> Shape
    decreases e,
{
    match e {
        ConstIntAffineExpr::Const(_) => Map::empty(),
        ConstIntAffineExpr::Var(k) => Map::empty().insert(k as int, 1int),
        ConstIntAffineExpr::Add(l, r) => combine_shape(1, shape_of(*l), 1, shape_of(*r)),
        ConstIntAffineExpr::Sub(l, r) => combine_shape(1, shape_of(*l), -1, shape_of(*r)),
        ConstIntAffineExpr::Smul(c, p) => combine_shape(c.view_int(), shape_of(*p), 0, Map::empty()),
    }
}

spec fn int_native_coeffs(m: Map<usize, ExactInt>, v: usize) -> int {
    if m.dom().contains(v) { m[v].view_int() } else { 0 }
}

#[cfg(verus_keep_ghost)]
type HomogeneousWork<'a> = (&'a ConstIntAffineExpr, ExactInt);

spec fn pending_homogeneous_coeff(work: Seq<HomogeneousWork>, v: usize) -> int
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        let (expr, scale) = work.last();
        pending_homogeneous_coeff(work.drop_last(), v) + scale.view_int() * coeff(shape_of(*expr), v as int)
    }
}

spec fn pending_homogeneous_weight(work: Seq<HomogeneousWork>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { pending_homogeneous_weight(work.drop_last()) + lia_arity_expr_weight(*work.last().0) }
}

proof fn lemma_homogeneous_push(work: Seq<HomogeneousWork>, node: HomogeneousWork)
    ensures
        pending_homogeneous_weight(work.push(node)) == pending_homogeneous_weight(work)
            + lia_arity_expr_weight(*node.0),
        forall|v: usize| #[trigger] pending_homogeneous_coeff(work.push(node), v)
            == pending_homogeneous_coeff(work, v) + node.1.view_int() * coeff(shape_of(*node.0), v as int),
{
    assert(work.push(node).drop_last() =~= work);
}

proof fn lemma_combine_shape_coeff(a: Shape, b: Shape, ca: int, cb: int, v: int)
    ensures coeff(combine_shape(ca, a, cb, b), v) == ca * coeff(a,v) + cb * coeff(b,v),
{
    let combined = combine_shape(ca,a,cb,b);
    let cv = ca * coeff(a, v) + cb * coeff(b, v);
    assert(combined.dom().contains(v) ==
        ((a.dom().contains(v) || b.dom().contains(v)) && cv != 0));
}

fn homogeneous_coefficients(lhs: &ConstIntAffineExpr, rhs: Option<&ConstIntAffineExpr>)
    -> (coefficients: BTreeMap<usize, ExactInt>)
    ensures
        forall|v: usize| #[trigger] int_native_coeffs(coefficients@, v)
            == coeff(shape_of(*lhs), v as int) - match rhs {
                Some(r) => coeff(shape_of(*r), v as int),
                None => 0,
            },
        forall|v: usize| #[trigger] coefficients@.dom().contains(v) ==> coefficients@[v].view_int() != 0,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut work = Vec::new();
    if let Some(r) = rhs {
        let item = (r, ExactInt::from_i64(-1));
        proof { lemma_homogeneous_push(work@, item); }
        work.push(item);
    }
    let item = (lhs, ExactInt::one());
    proof { lemma_homogeneous_push(work@, item); }
    work.push(item);
    let ghost initial = work@;
    assert forall|v: usize| #[trigger] pending_homogeneous_coeff(initial, v)
        == coeff(shape_of(*lhs), v as int) - match rhs {
            Some(r) => coeff(shape_of(*r), v as int),
            None => 0,
        } by {};
    let mut out: BTreeMap<usize, ExactInt> = BTreeMap::new();
    while work.len() > 0
        invariant
            forall|v: usize| #[trigger] pending_homogeneous_coeff(initial, v)
                == coeff(shape_of(*lhs), v as int) - match rhs {
                    Some(r) => coeff(shape_of(*r), v as int),
                    None => 0,
                },
            forall|v: usize| #[trigger] int_native_coeffs(out@, v)
                + pending_homogeneous_coeff(work@, v) == pending_homogeneous_coeff(initial, v),
            forall|v: usize| #[trigger] out@.dom().contains(v) ==> out@[v].view_int() != 0,
        decreases pending_homogeneous_weight(work@),
    {
        let ghost prior = work@;
        let ghost old_map = out@;
        let (node, scale) = work.pop().unwrap();
        let ghost tail = work@;
        proof {
            assert(prior =~= tail.push((node,scale)));
            lemma_homogeneous_push(tail, (node,scale));
        }
        let ghost c = scale.view_int();
        if scale.is_zero() {
            assert forall|v: usize| #[trigger] pending_homogeneous_coeff(work@, v)
                == pending_homogeneous_coeff(prior, v) by {
                assert(c * coeff(shape_of(*node), v as int) == 0) by (nonlinear_arith)
                    requires c == 0;
            }
            continue;
        }
        match node {
            ConstIntAffineExpr::Const(_) => {},
            ConstIntAffineExpr::Var(k) => {
                let v = match out.get(k) {
                    Some(old) => old.add(&scale),
                    None => scale,
                };
                assert(v.view_int() == int_native_coeffs(old_map,*k) + c);
                if v.is_zero() { out.remove(k); } else { out.insert(*k,v); }
                assert forall|i: usize| #[trigger] int_native_coeffs(out@, i)
                    + pending_homogeneous_coeff(work@, i) == pending_homogeneous_coeff(initial, i) by {
                    assert(int_native_coeffs(old_map,i) + pending_homogeneous_coeff(prior,i)
                        == pending_homogeneous_coeff(initial,i));
                    assert(coeff(shape_of(*node), i as int) == if *k == i { 1int } else { 0int });
                    assert(c * coeff(shape_of(*node), i as int) == if *k == i { c } else { 0 }) by (nonlinear_arith)
                        requires coeff(shape_of(*node), i as int) == if *k == i { 1int } else { 0int };
                }
            },
            ConstIntAffineExpr::Add(l,r) | ConstIntAffineExpr::Sub(l,r) => {
                let neg = matches!(node, ConstIntAffineExpr::Sub(_, _));
                let right = (&**r, if neg { scale.neg() } else { scale.clone_int() });
                let left = (&**l, scale);
                proof {
                    lemma_homogeneous_push(tail, right);
                    lemma_homogeneous_push(tail.push(right), left);
                }
                work.push(right);
                work.push(left);
                assert forall|i: usize| #[trigger] pending_homogeneous_coeff(work@,i)
                    == pending_homogeneous_coeff(prior,i) by {
                    let ca = coeff(shape_of(**l),i as int);
                    let cb = coeff(shape_of(**r),i as int);
                    let sign = if neg { -1int } else { 1int };
                    lemma_combine_shape_coeff(shape_of(**l),shape_of(**r),1,sign,i as int);
                    assert(coeff(shape_of(*node), i as int) == ca + sign * cb);
                    let d = right.1.view_int();
                    assert(c * (ca + sign * cb) == c * ca + d * cb) by (nonlinear_arith)
                        requires d == c * sign;
                    assert(pending_homogeneous_coeff(tail.push(right),i)
                        == pending_homogeneous_coeff(tail,i) + d*cb);
                }
            },
            ConstIntAffineExpr::Smul(f,p) => {
                let item = (&**p, scale.mul(f));
                proof { lemma_homogeneous_push(tail, item); }
                work.push(item);
                assert forall|i: usize| #[trigger] pending_homogeneous_coeff(work@,i)
                    == pending_homogeneous_coeff(prior,i) by {
                    let a = f.view_int();
                    let b = coeff(shape_of(**p),i as int);
                    lemma_combine_shape_coeff(shape_of(**p), Map::empty(), a,0,i as int);
                    assert(c*(a*b) == (c*a)*b) by (nonlinear_arith);
                }
            },
        }
    }
    out
}

spec fn homogeneous_value_fits(v: ExactInt) -> bool {
    a_abs(v.view_int()) <= i128::MAX
}

fn homogeneous_coefficients_fit(map: &BTreeMap<usize, ExactInt>) -> (ok: bool)
    ensures ok == (forall|k: usize| #[trigger] map@.dom().contains(k) ==>
        homogeneous_value_fits(map@[k])),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    let bound = ExactInt::from_i128(i128::MAX);
    let mut values = map.values();
    let ghost initial = values.remaining();
    loop
        invariant
            bound.view_int() == i128::MAX as int,
            initial.unref().to_set() == map@.values(),
            values.decrease() is Some,
            forall|v: ExactInt| #[trigger] initial.unref().contains(v) && !values.remaining().unref().contains(v)
                ==> homogeneous_value_fits(v),
            forall|v: ExactInt| #[trigger] values.remaining().unref().contains(v)
                ==> initial.unref().contains(v),
        decreases values.decrease().unwrap(),
    {
        let ghost prior = values.remaining();
        let Some(v) = values.next() else {
            proof {
                assert(prior.len() == 0);
                assert(prior.unref() =~= Seq::<ExactInt>::empty());
                assert forall|k: usize| #[trigger] map@.dom().contains(k) implies
                    homogeneous_value_fits(map@[k]) by {
                    assert(map@.values().contains(map@[k]));
                    assert(initial.unref().contains(map@[k]));
                }
            }
            return true;
        };
        let abs = v.abs_int();
        if bound.lt_int(&abs) {
            proof {
                assert(prior.unref()[0] == *v);
                assert(prior.unref().contains(*v));
                assert(initial.unref().contains(*v));
                assert(abs.view_int() == a_abs(v.view_int()));
                assert(!homogeneous_value_fits(*v));
                assert(map@.values().contains(*v));
                assert(exists|k: usize| #[trigger] map@.dom().contains(k) && map@[k] == *v);
                let k = choose|k: usize| #[trigger] map@.dom().contains(k) && map@[k] == *v;
                assert(!homogeneous_value_fits(map@[k]));
            }
            return false;
        }
        proof {
            assert(abs.view_int() == a_abs(v.view_int()));
            assert(homogeneous_value_fits(*v));
            let tail = values.remaining();
            assert(tail.unref() =~= prior.unref().drop_first());
            assert forall|x: ExactInt| #[trigger] initial.unref().contains(x) && !tail.unref().contains(x)
                implies homogeneous_value_fits(x) by {
                if prior.unref().contains(x) {
                    let k = choose|k: int| 0 <= k < prior.len() && prior.unref()[k] == x;
                    if k > 0 { assert(tail.unref()[k - 1] == x); }
                    assert(x == *v);
                }
            }
            assert forall|x: ExactInt| #[trigger] tail.unref().contains(x)
                implies initial.unref().contains(x) by {
                let k = choose|k: int| 0 <= k < tail.len() && tail.unref()[k] == x;
                assert(prior.unref()[k+1] == x);
                assert(prior.unref().contains(x));
            }
        }
    }
}

spec fn exact_homogeneous_shape(map: Map<usize, ExactInt>) -> Shape {
    Map::new(map.dom().map(|k: usize| k as int),
        |k: int| int_native_coeffs(map, k as usize))
}

proof fn lemma_coeff_shape_domain(e: ConstIntAffineExpr)
    ensures forall|v: int| #[trigger] shape_of(e).dom().contains(v)
        ==> 0 <= v <= usize::MAX && coeff(shape_of(e), v) != 0,
    decreases e,
{
    match e {
        ConstIntAffineExpr::Add(l, r) | ConstIntAffineExpr::Sub(l, r) => {
            lemma_coeff_shape_domain(*l);
            lemma_coeff_shape_domain(*r);
        },
        ConstIntAffineExpr::Smul(_, p) => lemma_coeff_shape_domain(*p),
        _ => {},
    }
    assert forall|v: int| #[trigger] shape_of(e).dom().contains(v)
        implies 0 <= v <= usize::MAX && coeff(shape_of(e), v) != 0 by {
        match e {
            ConstIntAffineExpr::Add(l, r) | ConstIntAffineExpr::Sub(l, r) => {
                assert(shape_of(*l).dom().contains(v) || shape_of(*r).dom().contains(v));
            },
            ConstIntAffineExpr::Smul(_, p) => {
                assert(shape_of(*p).dom().contains(v));
            },
            _ => {},
        }
    }
}

proof fn lemma_homogeneous_shape(
    lhs: ConstIntAffineExpr, rhs: Option<ConstIntAffineExpr>, terms: Map<usize, ExactInt>,
)
    requires
        forall|v: usize| #[trigger] int_native_coeffs(terms, v)
            == coeff(shape_of(lhs), v as int) - match rhs {
                Some(r) => coeff(shape_of(r), v as int),
                None => 0,
            },
        forall|v: usize| #[trigger] terms.dom().contains(v) ==> terms[v].view_int() != 0,
    ensures
        exact_homogeneous_shape(terms) == match rhs {
            Some(r) => combine_shape(1, shape_of(lhs), -1, shape_of(r)),
            None => shape_of(lhs),
        },
{
    lemma_coeff_shape_domain(lhs);
    if let Some(r) = rhs { lemma_coeff_shape_domain(r); }
    let expect = match rhs {
        Some(r) => combine_shape(1, shape_of(lhs), -1, shape_of(r)),
        None => shape_of(lhs),
    };
    let got = exact_homogeneous_shape(terms);
    assert forall|k: int| #[trigger] got.dom().contains(k) || #[trigger] expect.dom().contains(k)
        implies got.dom().contains(k) && expect.dom().contains(k) && got[k] == expect[k] by {
        if got.dom().contains(k) {
            let v = choose|v: usize| #[trigger] terms.dom().contains(v) && v as int == k;
            assert(v == k as usize);
            assert(int_native_coeffs(terms, v) != 0);
        } else {
            if let Some(r) = rhs {
                assert(shape_of(lhs).dom().contains(k) || shape_of(r).dom().contains(k));
            }
            assert(0 <= k <= usize::MAX);
        }
        let v = k as usize;
        assert(v as int == k);
        if let Some(r) = rhs {
            lemma_combine_shape_coeff(shape_of(lhs),shape_of(r),1,-1,k);
        }
        assert(coeff(expect, k) != 0);
        assert(int_native_coeffs(terms,v) == coeff(expect, k));
        assert(terms.dom().contains(v));
        assert(got.dom().contains(k));
    }
    assert(got =~= expect);
}

proof fn lemma_homogeneous_bounds_model(terms: Map<usize, ExactInt>)
    ensures bounded_shape(exact_homogeneous_shape(terms)) ==
        (forall|k: usize| #[trigger] terms.dom().contains(k) ==> homogeneous_value_fits(terms[k])),
{
    let mapped = exact_homogeneous_shape(terms);
    if bounded_shape(mapped) {
        assert forall|k: usize| #[trigger] terms.dom().contains(k)
            implies homogeneous_value_fits(terms[k]) by {
            assert(mapped.dom().contains(k as int));
            assert(mapped[k as int] == terms[k].view_int());
        }
    }
    if forall|k: usize| #[trigger] terms.dom().contains(k) ==> homogeneous_value_fits(terms[k]) {
        assert forall|k: int| #[trigger] mapped.dom().contains(k)
            implies a_abs(mapped[k]) <= i128::MAX by {
            let i = choose|i: usize| #[trigger] terms.dom().contains(i) && i as int == k;
            assert(mapped[k] == terms[i].view_int());
        }
    }
}

fn checked_homogeneous_coefficients(lhs: &ConstIntAffineExpr, rhs: Option<&ConstIntAffineExpr>)
    -> (res: Result<BTreeMap<usize, ExactInt>, LiaCompileError>)
    ensures
        ({
            let target = match rhs {
                Some(r) => combine_shape(1, shape_of(*lhs), -1, shape_of(*r)),
                None => shape_of(*lhs),
            };
            match res {
                Ok(out) => bounded_shape(target) && exact_homogeneous_shape(out@) == target
                    && exact_shape_map_nonzero(out@),
                Err(err) => err == LiaCompileError::ModulusPeriodOverflow && !bounded_shape(target),
            }
        }),
{
    let terms = homogeneous_coefficients(lhs, rhs);
    let ghost r = match rhs { Some(r) => Some(*r), None => None };
    proof {
        lemma_homogeneous_shape(*lhs, r, terms@);
        lemma_homogeneous_bounds_model(terms@);
    }
    if !homogeneous_coefficients_fit(&terms) {
        Err(LiaCompileError::ModulusPeriodOverflow)
    } else {
        Ok(terms)
    }
}

spec fn tail_shape(a: Shape) -> Shape {
    Map::new(a.dom().filter(|k: int| k > 0).map(|k: int| k - 1), |k: int| a[k + 1])
}

spec fn bounded_shape(a: Shape) -> bool {
    forall|k: int| a.dom().contains(k) ==> a_abs(a[k]) <= i128::MAX
}

// A vector may carry several clamped scales. Recover its effective scale by
// lcm exactly when consuming it. Each scale divides the content, so their
// lcm does too. Cardinality is charged per vector, not per insertion.
spec fn clamped_scale(a: Shape, raw: int) -> int {
    if raw == 0 { 1 } else { a.dom().fold(raw, |n: int, k: int| a_gcd(n, a[k])) }
}

spec fn shape_union(xs: Set<ScaledShape>) -> Set<int> {
    xs.fold(Set::empty(), |ks: Set<int>, x: ScaledShape| ks.union(x.0.dom()))
}

spec fn nonempty_shapes(xs: Set<ScaledShape>) -> Set<ScaledShape> {
    xs.filter(|x: ScaledShape| x.0.len() > 0)
}

spec fn summary(ok: bool, cmps: Set<ScaledShape>, mods: Set<ScaledShape>,
    forced: Set<Shape>, branch: Set<int>) -> Admission {
    let c = nonempty_shapes(cmps);
    let m = nonempty_shapes(mods);
    Admission {
        ok: ok && c.map(|x: ScaledShape| x.0).len() <= MAX_ABSTRACT_SHAPES
            && m.len() <= MAX_ABSTRACT_SHAPES
            && (forall|x: ScaledShape| c.contains(x) ==> bounded_shape(x.0))
            && (forall|x: ScaledShape| mods.contains(x) ==> x.1 > 0 && bounded_shape(x.0)),
        cmps: c, mods: m,
        forced: forced.filter(|a: Shape| a.len() > 0), branch,
    }
}

spec fn no_shapes(ok: bool) -> Admission {
    summary(ok, Set::empty(), Set::empty(), Set::empty(), Set::empty())
}

spec fn comparison_shape(a: Shape, eq: bool, branching: bool) -> Admission {
    summary(true, set![(a, 1int)], Set::empty(), if eq { set![a] } else { Set::empty() },
        if branching { a.dom() } else { Set::empty() })
}

spec fn all_shape_vars(s: Admission) -> Set<int> {
    shape_union(s.cmps).union(shape_union(s.mods)).union(s.branch)
}

spec fn merge_shapes(s: Admission, t: Admission, disj: bool) -> Admission {
    summary(s.ok && t.ok, s.cmps.union(t.cmps), s.mods.union(t.mods),
        if disj { Set::empty() } else { s.forced.union(t.forced) },
        if disj { all_shape_vars(s).union(all_shape_vars(t)) } else { s.branch.union(t.branch) })
}

spec fn clear_equalities(s: Admission, branching: bool) -> Admission {
    summary(s.ok, s.cmps, s.mods, Set::empty(), if branching { all_shape_vars(s) } else { s.branch })
}

spec fn shift_vars(vars: Set<int>) -> Set<int> {
    vars.filter(|k: int| k > 0).map(|k: int| k - 1)
}

spec fn drop_shape_var(s: Admission, independent_only: bool) -> Admission {
    let keep = |x: ScaledShape| !independent_only || coeff(x.0, 0) == 0;
    let shift = |x: ScaledShape| (tail_shape(x.0), x.1);
    summary(s.ok, s.cmps.filter(keep).map(shift), s.mods.filter(keep).map(shift),
        s.forced.filter(|a: Shape| !independent_only || coeff(a, 0) == 0).map(|a: Shape| tail_shape(a)),
        shift_vars(s.branch))
}

spec fn pivot_rhs(e: Shape) -> Shape {
    combine_shape(if coeff(e, 0) > 0 { -1 } else { 1 }, tail_shape(e), 0, Map::empty())
}

spec fn pivot_result(e: Shape, v: Shape) -> Shape {
    let c = a_abs(coeff(e, 0));
    let d = coeff(v, 0);
    let g = a_gcd(c, d);
    combine_shape(d / g, pivot_rhs(e), c / g, tail_shape(v))
}

spec fn under_pivot(e: ScaledShape, cmps: Set<ScaledShape>, mods: Set<ScaledShape>) -> Admission {
    let c = a_abs(coeff(e.0, 0));
    let shifted = mods.map(|x: ScaledShape|
        (pivot_result(e.0, x.0), c / a_gcd(c, coeff(x.0, 0)) * x.1));
    let out_c = cmps.map(|x: ScaledShape| {
        let v = pivot_result(e.0, x.0);
        (v, clamped_scale(v, e.1 * x.1))
    });
    let out_m = if c > 1 { shifted.insert((pivot_rhs(e.0), c)) } else { shifted };
    summary(c <= usize::MAX && c <= i128::MAX
            && (forall|x: ScaledShape| shifted.contains(x) ==> x.1 <= MAX_LIA_ENUM_PERIOD),
        out_c, out_m, Set::empty(), Set::empty())
}

spec fn pivot_project(s: Admission, cmps: Set<ScaledShape>, mods: Set<ScaledShape>,
    forced: Set<Shape>) -> Admission {
    let candidates = cmps.map(|x: ScaledShape| x.0).map(|a: Shape|
        (a, periods(cmps.filter(|x: ScaledShape| x.0 == a)))).filter(|x: ScaledShape|
            forall|v: Shape| forced.contains(v) ==> a_abs(coeff(x.0, 0)) / x.1 <= a_abs(coeff(v, 0)));
    let out = candidates.fold(drop_shape_var(s, true), |a: Admission, e: ScaledShape|
        merge_shapes(a, under_pivot(e, cmps, mods), false));
    summary(out.ok, out.cmps, out.mods, out.forced,
        if s.branch.contains(0) { all_shape_vars(out) } else { out.branch })
}

spec fn scaled_tail(v: Shape, l: int) -> Shape {
    let c = coeff(v, 0);
    let q = if c > 0 { l / c } else { -(l / (-c)) };
    combine_shape(q, tail_shape(v), 0, Map::empty())
}

spec fn cooper_project(s: Admission, cmps: Set<ScaledShape>, mods: Set<ScaledShape>) -> Admission {
    let l = cmps.union(mods).fold(1int, |n: int, x: ScaledShape| a_lcm(n, coeff(x.0, 0)));
    let gcs = cmps.map(|x: ScaledShape| scaled_tail(x.0, l));
    let gms = mods.map(|x: ScaledShape|
        (scaled_tail(x.0, l), l / a_abs(coeff(x.0, 0)) * x.1));
    let period = a_lcm(l, periods(gms));
    let pass = drop_shape_var(s, true);
    // The empty vector represents the constant samples at negative infinity.
    let out = gcs.insert(Map::empty()).fold(pass, |acc: Admission, cut: Shape| {
        let diff = |a: Shape| combine_shape(1, a, -1, cut);
        let c = gcs.map(|v: Shape| (diff(v), clamped_scale(diff(v), l)));
        let m = gms.map(|x: ScaledShape| (diff(x.0), x.1));
        merge_shapes(acc, summary(true, c, if l > 1 { m.insert((diff(Map::empty()), l)) } else { m },
            Set::empty(), Set::empty()), false)
    });
    summary(out.ok && period <= MAX_LIA_ENUM_PERIOD && 2 * period + 1 <= usize::MAX,
        out.cmps, out.mods, out.forced, all_shape_vars(out))
}

// binders[0] denotes the immediately enclosing binder. true denotes Project.
spec fn project_shapes(s: Admission, binders: Seq<bool>) -> Admission {
    let depends = |x: ScaledShape| coeff(x.0, 0) != 0;
    let cmps = s.cmps.filter(depends);
    let mods = s.mods.filter(depends);
    let forced = s.forced.filter(|a: Shape| coeff(a, 0) != 0);
    let vars = shape_union(s.cmps.union(s.mods));
    let symbolic = exists|k: int| vars.contains(k) && k > 0
        && (k > binders.len() || binders[k - 1]);
    let p = periods(mods);
    if !s.ok { no_shapes(false) }
    else if !vars.contains(0) { drop_shape_var(s, false) }
    else if s.branch.contains(0) && (p > MAX_LIA_ENUM_PERIOD || 2 * p + 1 > usize::MAX) {
        no_shapes(false)
    } else if !binders.contains(true) || !symbolic { no_shapes(true) }
    else if forced.len() > 0 { pivot_project(s, cmps, mods, forced) }
    else { cooper_project(s, cmps, mods) }
}

spec fn affine_summary(q: LiaQueryPlan, binders: Seq<bool>) -> Admission
    decreases q,
{
    match q {
        LiaQueryPlan::Atom(ConstIntAtom::Cmp { op, lhs, rhs }) =>
            comparison_shape(combine_shape(1, shape_of(lhs), -1, shape_of(rhs)), op == CmpOp::Eq, false),
        LiaQueryPlan::Atom(ConstIntAtom::Congr { expr, modulus, .. }) =>
            summary(modulus > 0, Set::empty(), set![(shape_of(expr), modulus as int)], Set::empty(), Set::empty()),
        LiaQueryPlan::Rel { args, .. } => {
            let forms = args@.to_set().map(|e: ConstIntAffineExpr| (shape_of(e), 1int));
            summary(true, forms, Set::empty(), Set::empty(), shape_union(forms))
        },
        LiaQueryPlan::Tp(v) => comparison_shape(Map::empty().insert(v as int, 1int), true, false),
        LiaQueryPlan::Neg(p) => match *p {
            LiaQueryPlan::Atom(ConstIntAtom::Cmp { op: CmpOp::Ne, lhs, rhs }) =>
                comparison_shape(combine_shape(1, shape_of(lhs), -1, shape_of(rhs)), true, true),
            _ => clear_equalities(affine_summary(*p, binders), true),
        },
        LiaQueryPlan::Conj(p, r) => merge_shapes(affine_summary(*p, binders), affine_summary(*r, binders), false),
        LiaQueryPlan::Disj(p, r) => merge_shapes(affine_summary(*p, binders), affine_summary(*r, binders), true),
        LiaQueryPlan::Prev(iv, p) | LiaQueryPlan::Next(iv, p)
        | LiaQueryPlan::Once(iv, p) | LiaQueryPlan::Eventually(iv, p) =>
            if iv.well_formed_spec() {
                clear_equalities(affine_summary(*p, binders),
                    matches!(q, LiaQueryPlan::Once(_, _) | LiaQueryPlan::Eventually(_, _)))
            } else { no_shapes(false) },
        LiaQueryPlan::Since(iv, p, r) | LiaQueryPlan::Until(iv, p, r) =>
            if iv.well_formed_spec() {
                merge_shapes(affine_summary(*p, binders), affine_summary(*r, binders), true)
            } else { no_shapes(false) },
        LiaQueryPlan::Adom(p) => clear_equalities(
            drop_shape_var(affine_summary(*p, seq![false] + binders), false), true),
        LiaQueryPlan::Project(p) => project_shapes(affine_summary(*p, seq![true] + binders), binders),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_single_shape_summary_ok(shape: Shape, m: Option<int>)
    ensures
        match m {
            None => comparison_shape(shape, false, false).ok == bounded_shape(shape)
                && comparison_shape(shape, true, false).ok == bounded_shape(shape),
            Some(modulus) => summary(modulus > 0, Set::empty(), set![(shape, modulus)],
                Set::empty(), Set::empty()).ok == (modulus > 0 && bounded_shape(shape)),
        },
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::map::group_map_lemmas;
    let items = set![(shape, 1int)];
    let kept = nonempty_shapes(items);
    let proj = |p: ScaledShape| p.0;
    let keys = kept.map(proj);
    assert forall|k: Shape| #[trigger] keys.contains(k) == (shape.len() > 0 && k == shape) by {
        if keys.contains(k) {
            let item = choose|p: ScaledShape| #[trigger] kept.contains(p) && proj(p) == k;
            assert(item == (shape, 1int));
        }
        if shape.len() > 0 && k == shape {
            assert(items.contains((shape, 1int)));
            assert(kept.contains((shape, 1int)));
            assert(proj((shape, 1int)) == k);
            assert(exists|p: ScaledShape| kept.contains(p) && proj(p) == k);
        }
    }
    assert(keys =~= if shape.len() > 0 { set![shape] } else { Set::<Shape>::empty() });
    assert(keys.len() <= 1 <= MAX_ABSTRACT_SHAPES);
    if shape.len() == 0 {
        assert(shape.dom() =~= Set::<int>::empty());
        assert(bounded_shape(shape));
    }
    if bounded_shape(shape) {
        assert forall|x: ScaledShape| #[trigger] kept.contains(x)
            implies bounded_shape(x.0) by {
            assert(items.contains(x));
            assert(x == (shape, 1int));
        }
    } else {
        assert(shape.len() > 0);
        assert(kept.contains((shape, 1int)));
        assert(!(forall|x: ScaledShape| #[trigger] kept.contains(x) ==> bounded_shape(x.0)));
    }
    let empty = Set::<ScaledShape>::empty();
    assert(nonempty_shapes(empty) =~= empty);
    assert(empty.len() == 0);
    assert forall|x: ScaledShape| #[trigger] empty.contains(x)
        implies x.1 > 0 && bounded_shape(x.0) by {};
    assert(comparison_shape(shape, false, false).ok == bounded_shape(shape));
    assert(comparison_shape(shape, true, false).ok == bounded_shape(shape));
    if let Some(modulus) = m {
        let cs = nonempty_shapes(set![(shape, modulus)]);
        assert(cs =~= if shape.len() > 0 { set![(shape, modulus)] } else { Set::<ScaledShape>::empty() });
        assert(cs.len() <= 1 <= MAX_ABSTRACT_SHAPES);
        let singleton = set![(shape, modulus)];
        if modulus > 0 && bounded_shape(shape) {
            assert forall|x: ScaledShape| #[trigger] singleton.contains(x)
                implies x.1 > 0 && bounded_shape(x.0) by {
                assert(x == (shape, modulus));
            }
        } else {
            assert(singleton.contains((shape, modulus)));
            assert(!(forall|x: ScaledShape| #[trigger] singleton.contains(x) ==>
                x.1 > 0 && bounded_shape(x.0)));
        }
        let empty_keys = empty.map(|x: ScaledShape| x.0);
        assert(empty_keys =~= Set::<Shape>::empty());
        assert(summary(modulus > 0, empty, singleton, Set::empty(), Set::empty()).ok
            == (modulus > 0 && bounded_shape(shape)));
    }
}

proof fn lemma_affine_atom_shape_ok(atom: ConstIntAtom, shape: Shape)
    requires shape == match atom {
        ConstIntAtom::Cmp { lhs, rhs, .. } => combine_shape(1, shape_of(lhs), -1, shape_of(rhs)),
        ConstIntAtom::Congr { expr, .. } => shape_of(expr),
    },
    ensures
        affine_summary(LiaQueryPlan::Atom(atom), Seq::empty()).ok
            == (bounded_shape(shape) && match atom {
                ConstIntAtom::Cmp { .. } => true,
                ConstIntAtom::Congr { modulus, .. } => modulus > 0,
            }),
{
    match atom {
        ConstIntAtom::Cmp { op, .. } => {
            lemma_single_shape_summary_ok(shape, None);
            assert(affine_summary(LiaQueryPlan::Atom(atom), Seq::empty())
                == comparison_shape(shape, op == CmpOp::Eq, false));
        },
        ConstIntAtom::Congr { modulus, .. } => {
            lemma_single_shape_summary_ok(shape, Some(modulus as int));
            assert(affine_summary(LiaQueryPlan::Atom(atom), Seq::empty())
                == summary(modulus > 0, Set::empty(), set![(shape, modulus as int)],
                    Set::empty(), Set::empty()));
        },
    }
}

fn checked_affine_atom_shape(atom: &ConstIntAtom)
    -> (res: Result<BTreeMap<usize, ExactInt>, LiaCompileError>)
    ensures
        res.is_ok() == affine_summary(LiaQueryPlan::Atom(*atom), Seq::empty()).ok,
        match res {
            Ok(out) => exact_shape_map_nonzero(out@) && exact_homogeneous_shape(out@) == match *atom {
                ConstIntAtom::Cmp { lhs, rhs, .. } =>
                    combine_shape(1, shape_of(lhs), -1, shape_of(rhs)),
                ConstIntAtom::Congr { expr, .. } => shape_of(expr),
            },
            Err(LiaCompileError::InvalidModulus) =>
                matches!(*atom, ConstIntAtom::Congr { modulus: 0, .. }),
            Err(err) => err == LiaCompileError::ModulusPeriodOverflow,
        },
{
    match atom {
        ConstIntAtom::Cmp { lhs, rhs, .. } => {
            proof { lemma_affine_atom_shape_ok(*atom, combine_shape(1, shape_of(*lhs), -1, shape_of(*rhs))); }
            checked_homogeneous_coefficients(lhs, Some(rhs))
        },
        ConstIntAtom::Congr { expr, modulus, .. } => {
            proof { lemma_affine_atom_shape_ok(*atom, shape_of(*expr)); }
            if *modulus == 0 {
                Err(LiaCompileError::InvalidModulus)
            } else {
                checked_homogeneous_coefficients(expr, None)
            }
        },
    }
}

// (positive moduli, conjunction-only, number of comparisons, joint period).
proof fn lemma_gcd_nonnegative(a: int, b: int)
    requires
        a >= 0,
        b >= 0,
    ensures
        a_gcd(a, b) >= 0,
        a + b > 0 ==> a_gcd(a, b) > 0
            && a % a_gcd(a, b) == 0 && b % a_gcd(a, b) == 0,
    decreases b,
{
    use vstd::arithmetic::div_mod::{
        lemma_fundamental_div_mod, lemma_mod_bound, lemma_mod_multiples_vanish, lemma_mod_self_0,
    };
    if b == 0 {
        assert(a_gcd(a, b) == a);
        if a > 0 {
            lemma_mod_self_0(a);
            lemma_mod_multiples_vanish(0, 0, a);
            assert(b % a == 0);
        }
    } else {
        let r = a % b;
        lemma_mod_bound(a, b);
        lemma_gcd_nonnegative(b, r);
        let g = a_gcd(b, r);
        assert(a_gcd(a, b) == g);
        assert(g > 0 && b % g == 0 && r % g == 0);
        lemma_fundamental_div_mod(a, b);
        lemma_fundamental_div_mod(b, g);
        let q = a / b;
        let f = b / g;
        assert(a == g * (q * f) + r) by (nonlinear_arith)
            requires a == b * q + r, b == g * f;
        lemma_mod_multiples_vanish(q * f, r, g);
        assert(a % g == r % g);
    }
}

proof fn lemma_positive_lcm_bounds(a: int, b: int)
    requires
        a > 0,
        b > 0,
    ensures
        a <= a_lcm(a, b),
        b <= a_lcm(a, b),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_small_mod};
    lemma_gcd_nonnegative(a, b);
    let g = a_gcd(a, b);
    if b < g {
        lemma_small_mod(b as nat, g as nat);
    }
    let q = a / g;
    lemma_fundamental_div_mod(a, g);
    assert(q > 0) by (nonlinear_arith)
        requires a == g * q, g > 0, a > 0;
    assert(a <= q * b && b <= q * b) by (nonlinear_arith)
        requires a == g * q, g <= b, q >= 1, b > 0;
}

fn matrix_period_gcd(a: usize, b: usize) -> (gcd: usize)
    ensures
        gcd as int == a_gcd(a as int, b as int),
{
    let mut left = a;
    let mut right = b;
    while right != 0
        invariant
            a_gcd(left as int, right as int) == a_gcd(a as int, b as int),
        decreases right,
    {
        let remainder = left % right;
        proof {
            assert(a_gcd(left as int, right as int) == a_gcd(right as int, remainder as int));
        }
        left = right;
        right = remainder;
    }
    left
}

spec fn matrix_bounded_period(period: Option<usize>, exact: int) -> bool {
    exact >= 0 && match period {
        Some(n) => n <= MAX_LIA_ENUM_PERIOD && n as int == exact,
        None => exact > MAX_LIA_ENUM_PERIOD,
    }
}

fn merge_matrix_period(left: Option<usize>, right: Option<usize>, Ghost(exact): Ghost<(int, int)>)
    -> (period: Option<usize>)
    requires
        matrix_bounded_period(left, exact.0),
        matrix_bounded_period(right, exact.1),
    ensures
        matrix_bounded_period(period, a_lcm(exact.0, exact.1)),
{
    if left == Some(0) || right == Some(0) {
        return Some(0);
    }
    proof { lemma_positive_lcm_bounds(exact.0, exact.1); }
    let (Some(a), Some(b)) = (left, right) else {
        return None;
    };
    let gcd = matrix_period_gcd(a, b);
    proof { lemma_gcd_nonnegative(exact.0, exact.1); }
    match (a / gcd).checked_mul(b) {
        Some(n) if n <= MAX_LIA_ENUM_PERIOD => Some(n),
        _ => None,
    }
}

fn bounded_shape_lcm(a: usize, b: usize) -> (period: Option<usize>)
    ensures matrix_bounded_period(period, a_lcm(a as int, b as int)),
{
    let l = if a <= MAX_LIA_ENUM_PERIOD { Some(a) } else { None };
    let r = if b <= MAX_LIA_ENUM_PERIOD { Some(b) } else { None };
    merge_matrix_period(l, r, Ghost((a as int, b as int)))
}

spec fn fold_nonzero_shape_lcm(acc: int, factors: Seq<usize>) -> int
    decreases factors.len(),
{
    if factors.len() == 0 { acc } else {
        let x = factors.first();
        let next = if x == 0 { acc } else { a_lcm(acc, x as int) };
        fold_nonzero_shape_lcm(next, factors.drop_first())
    }
}

proof fn lemma_fold_nonzero_lcm_ge(acc: int, factors: Seq<usize>)
    requires acc > 0,
    ensures fold_nonzero_shape_lcm(acc, factors) >= acc,
    decreases factors.len(),
{
    if factors.len() > 0 {
        let x = factors.first();
        if x == 0 {
            lemma_fold_nonzero_lcm_ge(acc, factors.drop_first());
        } else {
            lemma_positive_lcm_bounds(acc, x as int);
            lemma_fold_nonzero_lcm_ge(a_lcm(acc, x as int), factors.drop_first());
        }
    }
}

fn fold_bounded_shape_periods(xs: &BTreeSet<usize>) -> (res: (Option<usize>, Ghost<int>))
    ensures
        matrix_bounded_period(res.0, res.1@),
        res.1@ == xs@.fold(1int, |a: int,b: usize| a_lcm(a,shape_period_factor(b))),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = xs.iter();
    let ghost order = vstd::std_specs::btree::into_iter_btree_keys(iter);
    assert(order == iter.remaining().unref());
    let ghost target = fold_nonzero_shape_lcm(1, order);
    proof {
        broadcast use vstd::seq_lib::group_seq_properties;
        assert(xs@ == order.to_set());
        assert(order.len() == xs@.len());
        order.lemma_no_dup_set_cardinality();
        lemma_shape_period_order(order);
    }
    let mut acc = 1usize;
    loop
        invariant
            target == xs@.fold(1int, |a: int,b: usize| a_lcm(a,shape_period_factor(b))),
            iter.decrease() is Some,
            1 <= acc <= MAX_LIA_ENUM_PERIOD,
            fold_nonzero_shape_lcm(acc as int, iter.remaining().unref()) == target,
        decreases iter.decrease().unwrap(),
    {
        let ghost prior = iter.remaining();
        let Some(x) = iter.next() else {
            assert(prior.len() == 0);
            assert(matrix_bounded_period(Some(acc), target));
            return (Some(acc), Ghost(target));
        };
        assert(iter.remaining().unref() =~= prior.unref().drop_first());
        assert(prior.unref()[0] == *x);
        if *x == 0 {
            continue;
        }
        let p = bounded_shape_lcm(acc, *x);
        let ghost exact = a_lcm(acc as int, *x as int);
        proof { lemma_positive_lcm_bounds(acc as int, *x as int); }
        match p {
            Some(next) => acc = next,
            None => {
                proof {
                    lemma_fold_nonzero_lcm_ge(exact, iter.remaining().unref());
                    assert(matrix_bounded_period(None, target));
                }
                return (None, Ghost(target));
            },
        }
    }
}

spec fn shape_divides(a: int, b: int) -> bool {
    exists|k: int| #[trigger] (a * k) == b
}

proof fn lemma_shape_divides(a: int, b: int)
    requires a > 0,
    ensures shape_divides(a,b) == (b % a == 0),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish};
    if b % a == 0 {
        lemma_fundamental_div_mod(b,a);
        assert(a * (b/a) == b);
    }
    if shape_divides(a,b) {
        let q = choose|k: int| #[trigger] (a*k) == b;
        lemma_mod_multiples_vanish(q,0,a);
    }
}

proof fn lemma_shape_divides_trans(a: int, b: int, c: int)
    requires shape_divides(a,b), shape_divides(b,c),
    ensures shape_divides(a,c),
{
    let x = choose|k: int| #[trigger] (a*k) == b;
    let y = choose|k: int| #[trigger] (b*k) == c;
    assert(a*(x*y) == c) by (nonlinear_arith) requires a*x == b, b*y == c;
}

proof fn lemma_shape_divides_le(a: int,b: int)
    requires a > 0, b > 0, shape_divides(a,b),
    ensures a <= b,
{
    let x = choose|k: int| #[trigger] (a*k) == b;
    assert(x > 0 && a <= b) by (nonlinear_arith)
        requires a > 0, b > 0, a*x == b;
}

proof fn lemma_shape_gcd_bezout(a: int,b: int) -> (c: (int,int))
    requires a >= 0, b >= 0,
    ensures c.0*a + c.1*b == a_gcd(a,b),
    decreases b,
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
    if b == 0 {
        (1,0)
    } else {
        lemma_mod_bound(a,b);
        let r = a%b;
        let q = a/b;
        let (x,y) = lemma_shape_gcd_bezout(b,r);
        lemma_fundamental_div_mod(a,b);
        assert(y*a + (x-y*q)*b == x*b+y*r) by (nonlinear_arith)
            requires a == b*q+r;
        (y, x-y*q)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_positive_shape_lcm_divides(a: int, b: int, n: int)
    requires a > 0, b > 0,
    ensures
        a_lcm(a,b) > 0,
        shape_divides(a, a_lcm(a,b)),
        shape_divides(b, a_lcm(a,b)),
        shape_divides(a_lcm(a,b), n) == (shape_divides(a,n) && shape_divides(b,n)),
{
    use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
    let g = a_gcd(a,b);
    let p = a/g;
    let q = b/g;
    let l = a_lcm(a,b);
    lemma_gcd_nonnegative(a,b);
    lemma_positive_lcm_bounds(a,b);
    lemma_fundamental_div_mod(a,g);
    lemma_fundamental_div_mod(b,g);
    assert(a*q == l && b*p == l) by (nonlinear_arith)
        requires a == g*p, b == g*q, l == p*b;
    assert(shape_divides(a,l));
    assert(shape_divides(b,l));
    if shape_divides(l,n) {
        lemma_shape_divides_trans(a,l,n);
        lemma_shape_divides_trans(b,l,n);
    }
    if shape_divides(a,n) && shape_divides(b,n) {
        let x = choose|k: int| #[trigger] (a*k) == n;
        let y = choose|k: int| #[trigger] (b*k) == n;
        let (u,v) = lemma_shape_gcd_bezout(a,b);
        assert(p*u + q*v == 1) by (nonlinear_arith)
            requires a == g*p, b == g*q, g > 0, u*a+v*b == g;
        assert(p*x == q*y) by (nonlinear_arith)
            requires a == g*p, b == g*q, g > 0, a*x == b*y;
        let z = y*u+x*v;
        assert(q*z == x) by (nonlinear_arith)
            requires p*u+q*v == 1, p*x == q*y, z == y*u+x*v;
        assert(l*z == n) by (nonlinear_arith)
            requires l == a*q, a*x == n, q*z == x;
        assert(shape_divides(l,n));
    }
}

proof fn lemma_shape_lcm_commute(a: int, b: int)
    requires a > 0, b > 0,
    ensures a_lcm(a,b) == a_lcm(b,a),
{
    let l = a_lcm(a,b);
    let r = a_lcm(b,a);
    lemma_positive_shape_lcm_divides(a,b,r);
    lemma_positive_shape_lcm_divides(b,a,l);
    lemma_shape_divides_le(l,r);
    lemma_shape_divides_le(r,l);
}

proof fn lemma_shape_lcm_associative(a: int, b: int, c: int)
    requires a > 0, b > 0, c > 0,
    ensures a_lcm(a_lcm(a,b),c) == a_lcm(a,a_lcm(b,c)),
{
    let ab = a_lcm(a,b);
    let bc = a_lcm(b,c);
    let l = a_lcm(ab,c);
    let r = a_lcm(a,bc);
    lemma_positive_lcm_bounds(a,b);
    lemma_positive_lcm_bounds(b,c);
    lemma_positive_shape_lcm_divides(ab,c,r);
    lemma_positive_shape_lcm_divides(a,bc,l);
    lemma_positive_shape_lcm_divides(a,b,l);
    lemma_positive_shape_lcm_divides(b,c,r);
    lemma_positive_shape_lcm_divides(a,b,r);
    lemma_positive_shape_lcm_divides(b,c,l);
    lemma_shape_divides_le(l,r);
    lemma_shape_divides_le(r,l);
}

proof fn lemma_shape_lcm_abs(a: int, b: int)
    ensures
        a_lcm(a,b) == a_lcm(a_abs(a),a_abs(b)),
        a_lcm(a,b) >= 0,
        a != 0 && b != 0 ==> a_lcm(a,b) > 0,
{
    let aa = a_abs(a);
    let bb = a_abs(b);
    if a != 0 && b != 0 {
        assert(a_abs(aa) == aa && a_abs(bb) == bb);
        assert(a_gcd(a,b) == a_gcd(aa,bb));
        lemma_positive_lcm_bounds(aa,bb);
    }
}

proof fn lemma_shape_lcm_permute(acc: int, a: int, b: int)
    ensures a_lcm(a_lcm(acc,a),b) == a_lcm(a_lcm(acc,b),a),
{
    if acc != 0 && a != 0 && b != 0 {
        let c = a_abs(acc);
        let x = a_abs(a);
        let y = a_abs(b);
        lemma_shape_lcm_abs(acc,a);
        lemma_shape_lcm_abs(acc,b);
        lemma_shape_lcm_abs(a_lcm(acc,a),b);
        lemma_shape_lcm_abs(a_lcm(acc,b),a);
        lemma_shape_lcm_associative(c,x,y);
        lemma_shape_lcm_associative(c,y,x);
        lemma_shape_lcm_commute(x,y);
    }
}

spec fn shape_period_factor(n: usize) -> int {
    if n == 0 { 1 } else { n as int }
}

proof fn lemma_shape_lcm_one(a: int)
    requires a > 0,
    ensures a_lcm(a,1) == a,
{
    let m = a_lcm(a,1);
    lemma_positive_shape_lcm_divides(a,1,a);
    assert(a*1 == a);
    assert(1*a == a);
    assert(shape_divides(a,a) && shape_divides(1,a));
    lemma_shape_divides_le(m,a);
    lemma_shape_divides_le(a,m);
}

proof fn lemma_shape_period_alt(acc: int, xs: Seq<usize>)
    requires acc > 0,
    ensures fold_nonzero_shape_lcm(acc,xs) ==
        xs.fold_left_alt(acc, |a: int,b: usize| a_lcm(a,shape_period_factor(b))),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let x = xs.first();
        let k = shape_period_factor(x);
        lemma_positive_lcm_bounds(acc,k);
        if x == 0 { lemma_shape_lcm_one(acc); }
        lemma_shape_period_alt(a_lcm(acc,k),xs.drop_first());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_shape_period_order(xs: Seq<usize>)
    requires xs.no_duplicates(),
    ensures
        fold_nonzero_shape_lcm(1,xs) ==
            xs.to_set().fold(1int, |a: int,b: usize| a_lcm(a,shape_period_factor(b))),
{
    let conv = |a: int,b: usize| a_lcm(a, shape_period_factor(b));
    lemma_shape_period_alt(1,xs);
    xs.lemma_fold_left_alt(1int,conv);
    assert forall|acc: int, a: usize, b: usize|
        #[trigger] conv(conv(acc,a),b) == conv(conv(acc,b),a) by {
        lemma_shape_lcm_permute(acc,shape_period_factor(a),shape_period_factor(b));
    }
    assert(vstd::iset::fold::is_fun_commutative(conv));
    lemma_shape_order_fold(xs,1,conv);
}

proof fn lemma_shape_order_fold(
    xs: Seq<usize>, start: int, conv: spec_fn(int,usize) -> int,
)
    requires xs.no_duplicates(), vstd::iset::fold::is_fun_commutative(conv),
    ensures xs.fold_left(start,conv) == xs.to_set().fold(start,conv),
    decreases xs.len(),
{
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert};
    if xs.len() == 0 {
        assert(xs.to_set().to_iset() =~= vstd::iset::ISet::<usize>::empty());
        lemma_fold_empty(start,conv);
    } else {
        let pre = xs.drop_last();
        let k = xs.last();
        lemma_shape_order_fold(pre,start,conv);
        assert(pre.push(k) =~= xs);
        pre.lemma_push_to_set_commute(k);
        assert(!pre.to_set().contains(k));
        lemma_fold_insert(pre.to_set().to_iset(),start,conv,k);
        assert(xs.to_set().to_iset() =~= pre.to_set().to_iset().insert(k));
    }
}

spec fn matrix_stats(m: ParametricLiaMatrix) -> (bool, bool, int, int)
    decreases m,
{
    match m {
        ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp { .. }) => (true, true, 1, 1),
        ParametricLiaMatrix::Atom(ParametricLiaAtom::Congr { modulus, .. }) =>
            (modulus > 0, true, 0, modulus as int),
        ParametricLiaMatrix::Neg(p) => {
            let a = matrix_stats(*p);
            (a.0, false, a.2, a.3)
        },
        ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) => {
            let a = matrix_stats(*p);
            let b = matrix_stats(*q);
            (a.0 && b.0, matches!(m, ParametricLiaMatrix::Conj(_, _)) && a.1 && b.1,
                a.2 + b.2, a_lcm(a.3, b.3))
        },
    }
}

spec fn matrix_fits(m: ParametricLiaMatrix) -> bool {
    let a = matrix_stats(m);
    a.0 && a.2 <= usize::MAX && (a.1 || (a.3 <= MAX_LIA_ENUM_PERIOD
        && 2 * a.3 + 1 <= usize::MAX
        && (a.2 + 1) * (a.3 + 1) <= usize::MAX
        && (a.2 + 1) * (a.3 + 1) * vstd::layout::size_of::<ExactInt>() <= isize::MAX))
}

type MatrixFacts = (bool, bool, int, int);

spec fn matrix_facts_neg(a: MatrixFacts) -> MatrixFacts {
    (a.0, false, a.2, a.3)
}

spec fn matrix_facts_bin(a: MatrixFacts, b: MatrixFacts, conjunctive: bool) -> MatrixFacts {
    (a.0 && b.0, conjunctive && a.1 && b.1, a.2 + b.2, a_lcm(a.3, b.3))
}

struct MatrixAdmissionStats {
    valid: bool,
    pure: bool,
    cuts: Option<usize>,
    period: Option<usize>,
}

impl MatrixAdmissionStats {
    spec fn represents(self, facts: MatrixFacts) -> bool {
        self.valid == facts.0 && self.pure == facts.1
            && facts.2 >= 0
            && (match self.cuts {
                Some(n) => n as int == facts.2,
                None => facts.2 > usize::MAX,
            })
            && matrix_bounded_period(self.period, facts.3)
    }
}

fn merge_matrix_stats(
    lhs: MatrixAdmissionStats, rhs: MatrixAdmissionStats, conjunctive: bool,
    Ghost(a): Ghost<MatrixFacts>, Ghost(b): Ghost<MatrixFacts>,
) -> (out: MatrixAdmissionStats)
    requires
        lhs.represents(a),
        rhs.represents(b),
    ensures
        out.represents(matrix_facts_bin(a, b, conjunctive)),
{
    let cuts = match (lhs.cuts, rhs.cuts) {
        (Some(c), Some(d)) => c.checked_add(d),
        _ => None,
    };
    MatrixAdmissionStats {
        valid: lhs.valid && rhs.valid,
        pure: conjunctive && lhs.pure && rhs.pure,
        cuts,
        period: merge_matrix_period(lhs.period, rhs.period, Ghost((a.3, b.3))),
    }
}

enum MatrixAdmissionFrame<'a> {
    Left(&'a ParametricLiaMatrix, bool),
    Right(MatrixAdmissionStats, Ghost<MatrixFacts>, bool),
}

spec fn matrix_apply_frame(frame: MatrixAdmissionFrame, active: MatrixFacts) -> MatrixFacts {
    match frame {
        MatrixAdmissionFrame::Left(right, conjunctive) =>
            matrix_facts_bin(active, matrix_stats(*right), conjunctive),
        MatrixAdmissionFrame::Right(_, lhs, conjunctive) =>
            matrix_facts_bin(lhs@, active, conjunctive),
    }
}

spec fn matrix_context(frames: Seq<MatrixAdmissionFrame>, active: MatrixFacts) -> MatrixFacts
    decreases frames.len(),
{
    if frames.len() == 0 {
        active
    } else {
        matrix_context(frames.drop_last(), matrix_apply_frame(frames.last(), active))
    }
}

spec fn matrix_tree_size(matrix: ParametricLiaMatrix) -> nat
    decreases matrix,
{
    match matrix {
        ParametricLiaMatrix::Atom(_) => 1,
        ParametricLiaMatrix::Neg(p) => 1 + matrix_tree_size(*p),
        ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) =>
            1 + matrix_tree_size(*p) + matrix_tree_size(*q),
    }
}

spec fn matrix_frame_work(frame: MatrixAdmissionFrame) -> nat {
    match frame {
        MatrixAdmissionFrame::Left(q, _) => 2 + 3 * matrix_tree_size(*q),
        _ => 1,
    }
}

spec fn matrix_stack_work(frames: Seq<MatrixAdmissionFrame>) -> nat
    decreases frames.len(),
{
    if frames.len() == 0 {
        0
    } else {
        matrix_stack_work(frames.drop_last()) + matrix_frame_work(frames.last())
    }
}

proof fn lemma_matrix_push(frames: Seq<MatrixAdmissionFrame>, frame: MatrixAdmissionFrame, active: MatrixFacts)
    ensures
        matrix_context(frames.push(frame), active)
            == matrix_context(frames, matrix_apply_frame(frame, active)),
        matrix_stack_work(frames.push(frame)) == matrix_stack_work(frames) + matrix_frame_work(frame),
{
    assert(frames.push(frame).drop_last() =~= frames);
    assert(frames.push(frame).last() == frame);
}

spec fn matrix_active_work(matrix: Option<&ParametricLiaMatrix>) -> nat {
    match matrix {
        Some(q) => 3 * matrix_tree_size(*q),
        None => 0,
    }
}

proof fn lemma_matrix_invalid_context(frames: Seq<MatrixAdmissionFrame>, active: MatrixFacts)
    requires
        !active.0,
    ensures
        !matrix_context(frames, active).0,
    decreases frames.len(),
{
    if frames.len() > 0 {
        lemma_matrix_invalid_context(frames.drop_last(), matrix_apply_frame(frames.last(), active));
    }
}

proof fn lemma_matrix_neg_context(frames: Seq<MatrixAdmissionFrame>, active: MatrixFacts)
    ensures
        matrix_context(frames, matrix_facts_neg(active)) == matrix_facts_neg(matrix_context(frames, active)),
    decreases frames.len(),
{
    if frames.len() > 0 {
        let frame = frames.last();
        let fact = matrix_apply_frame(frame, active);
        assert(matrix_apply_frame(frame, matrix_facts_neg(active)) == matrix_facts_neg(fact));
        lemma_matrix_neg_context(frames.drop_last(), fact);
    }
}

/// Evaluate the recursive summary using heap-backed continuation frames, so
/// deeply nested matrices never recurse on the machine stack.
fn matrix_admission_stats(root: &ParametricLiaMatrix) -> (stats: Option<MatrixAdmissionStats>)
    ensures
        match stats {
            Some(info) => info.represents(matrix_stats(*root)),
            None => !matrix_stats(*root).0,
        },
{
    let mut frames: Vec<MatrixAdmissionFrame> = Vec::new();
    let mut current = Some(root);
    let mut value: Option<MatrixAdmissionStats> = None;
    let mut saw_negation = false;
    let ghost mut active = matrix_stats(*root);
    loop
        invariant
            (if saw_negation { matrix_facts_neg(matrix_context(frames@, active)) }
                else { matrix_context(frames@, active) }) == matrix_stats(*root),
            forall|i: int| 0 <= i < frames@.len() ==> match #[trigger] frames@[i] {
                MatrixAdmissionFrame::Right(stats, facts, _) => stats.represents(facts@),
                _ => true,
            },
            match current {
                Some(q) => active == matrix_stats(*q),
                None => value.is_some() && value.unwrap().represents(active),
            },
        decreases matrix_stack_work(frames@) + matrix_active_work(current),
    {
        if let Some(q) = current {
            match q {
                ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp { .. }) => {
                    current = None;
                    value = Some(MatrixAdmissionStats {
                        valid: true, pure: true, cuts: Some(1), period: Some(1),
                    });
                },
                ParametricLiaMatrix::Atom(ParametricLiaAtom::Congr { modulus, .. }) => {
                    if *modulus == 0 {
                        proof { lemma_matrix_invalid_context(frames@, active); }
                        return None;
                    }
                    let period = if *modulus <= MAX_LIA_ENUM_PERIOD { Some(*modulus) } else { None };
                    current = None;
                    value = Some(MatrixAdmissionStats {
                        valid: *modulus > 0, pure: true, cuts: Some(0), period,
                    });
                },
                ParametricLiaMatrix::Neg(p) => {
                    proof {
                        active = matrix_stats(**p);
                        lemma_matrix_neg_context(frames@, active);
                    }
                    saw_negation = true;
                    current = Some(p);
                },
                ParametricLiaMatrix::Conj(p, r) | ParametricLiaMatrix::Disj(p, r) => {
                    let conjunctive = matches!(q, ParametricLiaMatrix::Conj(_, _));
                    proof { active = matrix_stats(**p); }
                    let frame = MatrixAdmissionFrame::Left(r, conjunctive);
                    proof { lemma_matrix_push(frames@, frame, active); }
                    frames.push(frame);
                    current = Some(p);
                },
            }
        } else {
            let ghost previous = frames@;
            let mut out = value.take().unwrap();
            let Some(frame) = frames.pop() else {
                out.pure = !saw_negation && out.pure;
                return Some(out);
            };
            proof {
                assert(frames@.push(frame) =~= previous);
                lemma_matrix_push(frames@, frame, active);
            }
            match frame {
                MatrixAdmissionFrame::Left(right, conjunctive) => {
                    let frame = MatrixAdmissionFrame::Right(out, Ghost(active), conjunctive);
                    proof {
                        active = matrix_stats(*right);
                        lemma_matrix_push(frames@, frame, active);
                    }
                    frames.push(frame);
                    current = Some(right);
                },
                MatrixAdmissionFrame::Right(lhs, left_facts, conjunctive) => {
                    let ghost a = left_facts@;
                    value = Some(merge_matrix_stats(lhs, out, conjunctive, left_facts, Ghost(active)));
                    proof { active = matrix_facts_bin(a, active, conjunctive); }
                },
            }
        }
    }
}

proof fn lemma_matrix_size_multiplication(cuts: int, period: int)
    requires
        cuts >= 0,
        period >= 0,
    ensures
        cuts + 1 <= (cuts + 1) * (period + 1),
        period + 1 <= (cuts + 1) * (period + 1),
{
    assert(cuts + 1 <= (cuts + 1) * (period + 1)
        && period + 1 <= (cuts + 1) * (period + 1)) by (nonlinear_arith)
        requires cuts >= 0, period >= 0;
}

fn check_matrix_admission(matrix: &ParametricLiaMatrix) -> (ok: bool)
    ensures
        ok == matrix_fits(*matrix),
{
    let Some(summary) = matrix_admission_stats(matrix) else {
        return false;
    };
    if !summary.valid {
        return false;
    }
    let Some(cuts) = summary.cuts else {
        return false;
    };
    if summary.pure {
        return true;
    }
    let Some(period) = summary.period else {
        return false;
    };
    proof { lemma_matrix_size_multiplication(cuts as int, period as int); }
    let Some(twice) = period.checked_mul(2) else {
        return false;
    };
    if twice.checked_add(1).is_none() {
        return false;
    }
    let Some(period_p1) = period.checked_add(1) else {
        return false;
    };
    let Some(cuts_p1) = cuts.checked_add(1) else {
        return false;
    };
    let Some(max_samples) = cuts_p1.checked_mul(period_p1) else {
        return false;
    };
    let Some(bytes) = max_samples.checked_mul(std::mem::size_of::<ExactInt>()) else {
        return false;
    };
    bytes <= isize::MAX as usize
}

pub closed spec fn lia_query_wf_spec(q: LiaExecutableQuery) -> bool
    decreases q,
{
    match q {
        LiaExecutableQuery::Affine(p) => affine_summary(p, Seq::empty()).ok,
        LiaExecutableQuery::Parametric(m) => matrix_fits(m),
        LiaExecutableQuery::Neg(p) => lia_query_wf_spec(*p),
        LiaExecutableQuery::Adom(p) => lia_query_wf_spec(*p),
        LiaExecutableQuery::Conj(p, r) => lia_query_wf_spec(*p) && lia_query_wf_spec(*r),
        LiaExecutableQuery::Disj(p, r) => lia_query_wf_spec(*p) && lia_query_wf_spec(*r),
        LiaExecutableQuery::Prev(iv, p) => iv.well_formed_spec() && lia_query_wf_spec(*p),
        LiaExecutableQuery::Next(iv, p) => iv.well_formed_spec() && lia_query_wf_spec(*p),
        LiaExecutableQuery::Once(iv, p) => iv.well_formed_spec() && lia_query_wf_spec(*p),
        LiaExecutableQuery::Eventually(iv, p) => iv.well_formed_spec() && lia_query_wf_spec(*p),
        LiaExecutableQuery::Since(iv, p, r) =>
            iv.well_formed_spec() && lia_query_wf_spec(*p) && lia_query_wf_spec(*r),
        LiaExecutableQuery::Until(iv, p, r) =>
            iv.well_formed_spec() && lia_query_wf_spec(*p) && lia_query_wf_spec(*r),
    }
}

impl ParametricLiaMatrix {
    pub fn is_wf(&self) -> (ok: bool)
        ensures
            ok == lia_query_wf_spec(LiaExecutableQuery::Parametric(*self)),
    {
        check_matrix_admission(self)
    }
}

enum LiaAdmissionStep<'a> {
    Continue,
    Affine(&'a LiaQueryPlan),
    Parametric(&'a ParametricLiaMatrix),
    MalformedInterval,
    Done,
}

spec fn pending_lia_admission(stack: Seq<&LiaExecutableQuery>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> #[trigger] lia_query_wf_spec(*stack[i])
}

proof fn lemma_pending_lia_push(stack: Seq<&LiaExecutableQuery>, node: &LiaExecutableQuery)
    ensures
        pending_lia_admission(stack.push(node))
            == (pending_lia_admission(stack) && lia_query_wf_spec(*node)),
{
    let next = stack.push(node);
    if pending_lia_admission(next) {
        assert(lia_query_wf_spec(*next[stack.len() as int]));
        assert forall|i: int| 0 <= i < stack.len() implies #[trigger] lia_query_wf_spec(*stack[i]) by {
            assert(stack[i] == next[i]);
        };
    }
    if pending_lia_admission(stack) && lia_query_wf_spec(*node) {
        assert forall|i: int| 0 <= i < next.len() implies #[trigger] lia_query_wf_spec(*next[i]) by {
            if i < stack.len() {
                assert(next[i] == stack[i]);
            }
        };
    }
}

spec fn lia_admission_pending_weight(stack: Seq<&LiaExecutableQuery>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { lia_admission_pending_weight(stack.drop_last()) + lia_arity_exec_weight(*stack.last()) }
}

proof fn lemma_admission_weight_push(stack: Seq<&LiaExecutableQuery>, node: &LiaExecutableQuery)
    ensures
        lia_admission_pending_weight(stack.push(node)) ==
            lia_admission_pending_weight(stack) + lia_arity_exec_weight(*node),
{
    assert(stack.push(node).drop_last() =~= stack);
}

/// Refine the structural worklist independently of the two leaf policies.
#[inline]
fn lia_admission_step<'a>(stack: &mut Vec<&'a LiaExecutableQuery>) -> (step: LiaAdmissionStep<'a>)
    ensures
        match step {
            LiaAdmissionStep::Continue | LiaAdmissionStep::Parametric(_) | LiaAdmissionStep::Affine(_) =>
                lia_admission_pending_weight(final(stack)@) < lia_admission_pending_weight(old(stack)@),
            _ => true,
        },
        match step {
            LiaAdmissionStep::Continue => pending_lia_admission(old(stack)@)
                == pending_lia_admission(final(stack)@),
            LiaAdmissionStep::Affine(p) => pending_lia_admission(old(stack)@)
                == (affine_summary(*p, Seq::empty()).ok && pending_lia_admission(final(stack)@)),
            LiaAdmissionStep::Parametric(m) => pending_lia_admission(old(stack)@)
                == (matrix_fits(*m) && pending_lia_admission(final(stack)@)),
            LiaAdmissionStep::MalformedInterval => !pending_lia_admission(old(stack)@),
            LiaAdmissionStep::Done => old(stack)@.len() == 0 && final(stack)@.len() == 0,
        },
{
    let ghost before = stack@;
    let Some(node) = stack.pop() else {
        return LiaAdmissionStep::Done;
    };
    proof {
        assert(stack@.push(node) =~= before);
        lemma_pending_lia_push(stack@, node);
        lemma_admission_weight_push(stack@, node);
        reveal(lia_query_wf_spec);
    }
    match node {
        LiaExecutableQuery::Affine(plan) => LiaAdmissionStep::Affine(plan),
        LiaExecutableQuery::Parametric(matrix) => LiaAdmissionStep::Parametric(matrix),
        LiaExecutableQuery::Neg(p) | LiaExecutableQuery::Adom(p) => {
            proof {
                lemma_pending_lia_push(stack@, &**p);
                lemma_admission_weight_push(stack@, &**p);
            }
            stack.push(p);
            LiaAdmissionStep::Continue
        },
        LiaExecutableQuery::Conj(p, q) | LiaExecutableQuery::Disj(p, q) => {
            proof {
                lemma_pending_lia_push(stack@, &**q);
                lemma_pending_lia_push(stack@.push(&**q), &**p);
                lemma_admission_weight_push(stack@, &**q);
                lemma_admission_weight_push(stack@.push(&**q), &**p);
            }
            stack.push(q);
            stack.push(p);
            LiaAdmissionStep::Continue
        },
        LiaExecutableQuery::Prev(iv, p)
        | LiaExecutableQuery::Next(iv, p)
        | LiaExecutableQuery::Once(iv, p)
        | LiaExecutableQuery::Eventually(iv, p) => {
            if !iv.is_well_formed() {
                return LiaAdmissionStep::MalformedInterval;
            }
            proof {
                lemma_pending_lia_push(stack@, &**p);
                lemma_admission_weight_push(stack@, &**p);
            }
            stack.push(p);
            LiaAdmissionStep::Continue
        },
        LiaExecutableQuery::Since(iv, p, q) | LiaExecutableQuery::Until(iv, p, q) => {
            if !iv.is_well_formed() {
                return LiaAdmissionStep::MalformedInterval;
            }
            proof {
                lemma_pending_lia_push(stack@, &**q);
                lemma_pending_lia_push(stack@.push(&**q), &**p);
                lemma_admission_weight_push(stack@, &**q);
                lemma_admission_weight_push(stack@.push(&**q), &**p);
            }
            stack.push(q);
            stack.push(p);
            LiaAdmissionStep::Continue
        },
    }
}

// Consume the structural prefix until it reaches an affine shape check.
// A successful affine check lets the caller resume with the remaining stack.
proof fn lemma_affine_tp_admitted(plan: LiaQueryPlan)
    requires matches!(plan, LiaQueryPlan::Tp(_)),
    ensures affine_summary(plan, Seq::empty()).ok,
{
    let v = plan->Tp_0 as int;
    let shape = Map::empty().insert(v, 1int);
    assert(shape.dom() =~= set![v]);
    assert(bounded_shape(shape));
    lemma_single_shape_summary_ok(shape, None);
    assert(affine_summary(plan, Seq::empty()) == comparison_shape(shape, true, false));
}

proof fn lemma_positive_shape_gcd_divides(a: int,b: int,n: int)
    requires a > 0, b > 0,
    ensures
        a_gcd(a,b) > 0,
        shape_divides(a_gcd(a,b),a),
        shape_divides(a_gcd(a,b),b),
        n > 0 ==> shape_divides(n,a_gcd(a,b)) == (shape_divides(n,a) && shape_divides(n,b)),
{
    let g = a_gcd(a,b);
    lemma_gcd_nonnegative(a,b);
    lemma_shape_divides(g,a);
    lemma_shape_divides(g,b);
    if n > 0 {
        if shape_divides(n,g) {
            lemma_shape_divides_trans(n,g,a);
            lemma_shape_divides_trans(n,g,b);
        }
        if shape_divides(n,a) && shape_divides(n,b) {
            let x = choose|x: int| #[trigger] (n*x) == a;
            let y = choose|y: int| #[trigger] (n*y) == b;
            let (j,k) = lemma_shape_gcd_bezout(a,b);
            assert(n*(j*x+k*y) == g) by (nonlinear_arith)
                requires n*x == a, n*y == b, j*a+k*b == g;
            assert(shape_divides(n,g));
        }
    }
}

spec fn shape_lcm_fold<X>(s: Set<X>,f: spec_fn(X) -> int) -> int {
    s.fold(1int, |a: int,x: X| a_lcm(a,f(x)))
}

#[verifier::spinoff_prover]
proof fn lemma_positive_set_lcm<X>(s: Set<X>, factor: spec_fn(X) -> int, n: int)
    requires forall|x: X| #[trigger] s.contains(x) ==> factor(x) > 0,
    ensures
        shape_lcm_fold(s,factor) > 0,
        shape_divides(shape_lcm_fold(s,factor), n)
            == (forall|x: X| #[trigger] s.contains(x) ==> shape_divides(factor(x),n)),
    decreases s.len(),
{
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert};
    let op = |a: int,x: X| a_lcm(a, factor(x));
    assert forall|acc: int, x: X, y: X| #[trigger] op(op(acc,x),y) == op(op(acc,y),x) by {
        lemma_shape_lcm_permute(acc,factor(x),factor(y));
    }
    assert(vstd::iset::fold::is_fun_commutative(op));
    if s.len() == 0 {
        assert(s =~= Set::<X>::empty());
        assert(s.to_iset() =~= vstd::iset::ISet::<X>::empty());
        lemma_fold_empty(1int,op);
        assert(1*n == n);
        assert(shape_divides(1,n));
    } else {
        let x = s.choose();
        let rest = s.remove(x);
        assert(rest.insert(x) =~= s);
        assert forall|y: X| #[trigger] rest.contains(y) implies factor(y) > 0 by {
            assert(s.contains(y));
        }
        lemma_positive_set_lcm(rest,factor,n);
        lemma_fold_insert(rest.to_iset(),1int,op,x);
        assert(rest.to_iset().insert(x) =~= s.to_iset());
        let a = rest.fold(1int,op);
        let b = factor(x);
        lemma_positive_shape_lcm_divides(a,b,n);
        if shape_divides(a,n) && shape_divides(b,n) {
            assert forall|y: X| #[trigger] s.contains(y) implies shape_divides(factor(y),n) by {
                if y != x { assert(rest.contains(y)); }
            }
        }
        if forall|y: X| #[trigger] s.contains(y) ==> shape_divides(factor(y),n) {
            assert(shape_divides(b,n));
            assert forall|y: X| #[trigger] rest.contains(y) implies shape_divides(factor(y),n) by {
                assert(s.contains(y));
            }
            assert(shape_divides(a,n));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_positive_lcm_image<X,Y>(s: Set<X>, image: spec_fn(X) -> Y, factor: spec_fn(Y) -> int)
    requires forall|x: X| #[trigger] s.contains(x) ==> factor(image(x)) > 0,
    ensures shape_lcm_fold(s,|x: X|factor(image(x))) == shape_lcm_fold(s.map(image),factor),
{
    let s2 = s.map(image);
    let factor1 = |x: X| factor(image(x));
    let l = shape_lcm_fold(s,factor1);
    let r = shape_lcm_fold(s2,factor);
    assert forall|y: Y| #[trigger] s2.contains(y) implies factor(y) > 0 by {
        let x = choose|x: X| #[trigger] s.contains(x) && y == image(x);
        assert(factor1(x) > 0);
    }
    lemma_positive_set_lcm(s,factor1,l);
    lemma_positive_set_lcm(s2,factor,l);
    lemma_positive_set_lcm(s,factor1,r);
    lemma_positive_set_lcm(s2,factor,r);
    use vstd::arithmetic::div_mod::lemma_mod_self_0;
    lemma_mod_self_0(l);
    lemma_mod_self_0(r);
    lemma_shape_divides(l,l);
    lemma_shape_divides(r,r);
    assert forall|y: Y| #[trigger] s2.contains(y) implies shape_divides(factor(y),l) by {
        let x = choose|x: X| #[trigger] s.contains(x) && y == image(x);
        assert(shape_divides(factor1(x),l));
    }
    assert forall|x: X| #[trigger] s.contains(x) implies shape_divides(factor1(x),r) by {
        assert(s2.contains(image(x)));
    }
    lemma_shape_divides_le(l,r);
    lemma_shape_divides_le(r,l);
}

proof fn lemma_shape_set_fold_seed<X,T>(s: Set<X>, op: spec_fn(T,X) -> T,z:T,v:X)
    requires vstd::iset::fold::is_fun_commutative(op),
    ensures op(s.fold(z,op),v) == s.fold(op(z,v),op),
    decreases s.len(),
{
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert, is_fun_commutative};
    if s.len() == 0 {
        assert(s.to_iset() =~= vstd::iset::ISet::<X>::empty());
        lemma_fold_empty(z,op);
        lemma_fold_empty(op(z,v),op);
    } else {
        let x = s.choose();
        assert(s.contains(x));
        let tail = s.remove(x);
        assert(tail.to_iset().insert(x) =~= s.to_iset());
        lemma_fold_insert(tail.to_iset(),z,op,x);
        lemma_fold_insert(tail.to_iset(),op(z,v),op,x);
        lemma_shape_set_fold_seed(tail,op,z,v);
        reveal(is_fun_commutative);
        let t = tail.fold(z,op);
        assert(op(op(t,x),v) == op(op(t,v),x));
    }
}

proof fn lemma_shape_gcd_sign(a: int,b: int)
    ensures a_gcd(a,b) == a_gcd(a_abs(a),a_abs(b)),
{
    if b != 0 { reveal_with_fuel(a_gcd,1); }
}

proof fn lemma_shape_nonnegative_gcd_divides(a: int,b: int,n: int)
    requires a >= 0, b >= 0,
    ensures
        a_gcd(a,b) >= 0,
        shape_divides(a_gcd(a,b),a),
        shape_divides(a_gcd(a,b),b),
        n > 0 ==> shape_divides(n,a_gcd(a,b)) == (shape_divides(n,a) && shape_divides(n,b)),
        a_gcd(a,b) == 0 <==> (a == 0 && b == 0),
{
    let g = a_gcd(a,b);
    lemma_gcd_nonnegative(a,b);
    if a+b > 0 {
        lemma_shape_divides(g,a);
        lemma_shape_divides(g,b);
    } else {
        assert(0int*0 == 0);
        assert(exists|k: int| #[trigger] (0int*k) == 0);
    }
    if n > 0 {
        if shape_divides(n,g) {
            lemma_shape_divides_trans(n,g,a);
            lemma_shape_divides_trans(n,g,b);
        }
        if shape_divides(n,a) && shape_divides(n,b) {
            let x = choose|x: int| #[trigger] (n*x) == a;
            let y = choose|y: int| #[trigger] (n*y) == b;
            let (j,k) = lemma_shape_gcd_bezout(a,b);
            assert(n*(j*x+k*y) == g) by (nonlinear_arith)
                requires n*x == a, n*y == b, j*a+k*b == g;
            assert(shape_divides(n,g));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_shape_gcd_permute(acc: int,x: int,y: int)
    ensures a_gcd(a_gcd(acc,x),y) == a_gcd(a_gcd(acc,y),x),
{
    let a = a_abs(acc);
    let b = a_abs(x);
    let c = a_abs(y);
    let l = a_gcd(a,b);
    let r = a_gcd(a,c);
    let ll = a_gcd(l,c);
    let rr = a_gcd(r,b);
    lemma_shape_gcd_sign(acc,x);
    lemma_shape_gcd_sign(acc,y);
    lemma_shape_nonnegative_gcd_divides(a,b,1);
    lemma_shape_nonnegative_gcd_divides(a,c,1);
    lemma_shape_nonnegative_gcd_divides(l,c,1);
    lemma_shape_nonnegative_gcd_divides(r,b,1);
    lemma_shape_gcd_sign(l,y);
    lemma_shape_gcd_sign(r,x);
    if ll == 0 || rr == 0 {
        assert(a == 0 && b == 0 && c == 0);
    } else {
        lemma_shape_divides_trans(ll,l,a);
        lemma_shape_divides_trans(ll,l,b);
        lemma_shape_divides_trans(rr,r,a);
        lemma_shape_divides_trans(rr,r,c);
        lemma_shape_nonnegative_gcd_divides(a,c,ll);
        lemma_shape_nonnegative_gcd_divides(a,b,rr);
        lemma_shape_nonnegative_gcd_divides(r,b,ll);
        lemma_shape_nonnegative_gcd_divides(l,c,rr);
        lemma_shape_divides_le(ll,rr);
        lemma_shape_divides_le(rr,ll);
    }
}

#[verifier::spinoff_prover]
fn exact_shape_clamped_scale(xs: &BTreeMap<usize,ExactInt>, raw: &ExactInt) -> (out: ExactInt)
    requires raw.view_int() >= 0,
    ensures
        out.view_int() == clamped_scale(exact_homogeneous_shape(xs@),raw.view_int()),
        out.view_int() > 0,
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    #[cfg(verus_keep_ghost)]
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert, is_fun_commutative};
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::set::group_set_lemmas;
    let ghost a = exact_homogeneous_shape(xs@);
    let ghost op = |n: int,k: int| a_gcd(n,a[k]);
    let ghost idx = |k: usize| k as int;
    if raw.is_zero() {
        return ExactInt::one();
    }
    proof {
        assert forall|acc: int,k: int,j: int| #[trigger] op(op(acc,k),j) == op(op(acc,j),k) by {
            lemma_shape_gcd_permute(acc,a[k],a[j]);
        };
        assert(is_fun_commutative(op));
    }
    let mut keys = xs.keys();
    let mut accumulated = raw.clone_int();
    let ghost source = keys.remaining().unref().to_set();
    assert(source.map(idx) =~= a.dom());
    let ghost expected = a.dom().fold(raw.view_int(),op);
    loop
        invariant
            keys.decrease() is Some,
            is_fun_commutative(op),
            a == exact_homogeneous_shape(xs@),
            op == (|n: int,k: int| a_gcd(n,a[k])),
            idx == (|k: usize| k as int),
            source == xs@.dom(),
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(source),
            keys.remaining().unref().to_set().map(idx).fold(accumulated.view_int(),op) == expected,
            expected == a.dom().fold(raw.view_int(),op),
            raw.view_int() > 0,
            accumulated.view_int() > 0,
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost old = accumulated.view_int();
        let Some(k) = keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(prior.unref().to_set().map(idx) =~= Set::<int>::empty());
                assert(prior.unref().to_set().map(idx).to_iset() =~= vstd::iset::ISet::<int>::empty());
                lemma_fold_empty(old,op);
            }
            return accumulated;
        };
        assert(prior[0] == k && prior.unref()[0] == *k);
        proof {
            prior.unref().to_set_ensures();
            assert(prior.unref().to_set().contains(*k));
        }
        let c = xs.get(k).unwrap();
        accumulated = exact_shape_gcd(&accumulated,c);
        proof {
            let tail = keys.remaining().unref();
            let step = seq![*k];
            assert(prior.unref() =~= step + tail);
            vstd::seq_lib::seq_to_set_distributes_over_add(step,tail);
            assert(prior.unref().to_set() =~= tail.to_set().insert(*k));
            tail.to_set_ensures();
            assert(!tail.to_set().contains(*k)) by {
                if tail.contains(*k) {
                    let i = choose|i: int| 0 <= i < tail.len() && #[trigger] tail[i] == *k;
                    assert(prior[i+1] == prior[0]);
                    assert(false);
                }
            };
            let rest = tail.to_set().map(idx);
            let v = *k as int;
            assert(!rest.contains(v));
            tail.to_set().lemma_set_map_insert_commute(*k,idx);
            assert(prior.unref().to_set().map(idx) =~= rest.insert(v));
            assert(rest.to_iset().insert(v) =~= prior.unref().to_set().map(idx).to_iset());
            assert(a.dom().contains(v));
            assert(a[v] == c.view_int());
            assert(prior.unref().to_set().map(idx).fold(old,op) == expected);
            lemma_fold_insert(rest.to_iset(),old,op,v);
            lemma_shape_set_fold_seed(rest,op,old,v);
            assert(op(old,v) == accumulated.view_int());
            assert(rest.fold(accumulated.view_int(),op) == expected);
            let sign = a_abs(c.view_int());
            lemma_shape_gcd_sign(old,c.view_int());
            lemma_shape_nonnegative_gcd_divides(old,sign,1);
        }
    }
}

fn exact_shape_gcd(x: &ExactInt, y: &ExactInt) -> (out: ExactInt)
    ensures out.view_int() == a_gcd(x.view_int(),y.view_int()),
{
    let mut a = x.abs_int();
    let mut b = y.abs_int();
    assert(a_gcd(a.view_int(),b.view_int()) == a_gcd(x.view_int(),y.view_int())) by {
        if y.view_int() != 0 {
            reveal_with_fuel(a_gcd,1);
        }
    };
    while !b.is_zero()
        invariant a.view_int() >= 0, b.view_int() >= 0,
            a_gcd(a.view_int(),b.view_int()) == a_gcd(x.view_int(),y.view_int()),
        decreases b.view_int(),
    {
        let (_, r) = a.div_rem_euclid_pos(&b);
        assert(a_gcd(a.view_int(),b.view_int()) == a_gcd(b.view_int(),r.view_int()));
        a = b;
        b = r;
    }
    a
}

fn exact_shape_lcm(a: &ExactInt,b: &ExactInt) -> (out: ExactInt)
    requires a.view_int() > 0, b.view_int() > 0,
    ensures out.view_int() == a_lcm(a.view_int(),b.view_int()), out.view_int() > 0,
{
    let g = exact_shape_gcd(a,b);
    proof {
        lemma_positive_shape_gcd_divides(a.view_int(),b.view_int(),1);
        lemma_positive_shape_lcm_divides(a.view_int(),b.view_int(),1);
    }
    let (a_piece, _) = a.div_rem_euclid_pos(&g);
    a_piece.mul(b)
}

spec fn exact_shape_map_nonzero(xs: Map<usize, ExactInt>) -> bool {
    forall|k: usize| #[trigger] xs.contains_key(k) ==> xs[k].view_int() != 0
}

proof fn lemma_exact_shape_map_eq(xs: Map<usize, ExactInt>, s: Shape)
    requires
        exact_shape_map_nonzero(xs),
        forall|v: int| #[trigger] s.dom().contains(v) ==> 0 <= v <= usize::MAX && s[v] != 0,
        forall|k: usize| #[trigger] int_native_coeffs(xs,k) == coeff(s,k as int),
    ensures exact_homogeneous_shape(xs) == s,
{
    broadcast use vstd::set::group_set_lemmas;
    let a = exact_homogeneous_shape(xs);
    assert forall|i: int| #[trigger] a.dom().contains(i) implies s.dom().contains(i) && a[i] == s[i] by {
        let k = choose|k: usize| #[trigger] xs.dom().contains(k) && k as int == i;
        assert(xs.contains_key(k));
        assert(a[i] == int_native_coeffs(xs,k));
        assert(xs[k].view_int() != 0);
    };
    assert forall|i: int| #[trigger] s.dom().contains(i) implies a.dom().contains(i) by {
        let k = i as usize;
        assert(int_native_coeffs(xs,k) == s[i]);
        assert(xs.dom().contains(k));
    };
    assert(a =~= s);
}

proof fn lemma_exact_shape_combination(
    out: Map<usize, ExactInt>, a: Map<usize, ExactInt>, b: Map<usize, ExactInt>, c: int, d: int,
)
    requires
        exact_shape_map_nonzero(out),
        forall|k: usize| #[trigger] int_native_coeffs(out,k)
            == c * int_native_coeffs(a,k) + d * int_native_coeffs(b,k),
    ensures
        exact_homogeneous_shape(out)
            == combine_shape(c,exact_homogeneous_shape(a),d,exact_homogeneous_shape(b)),
{
    broadcast use vstd::set::group_set_lemmas;
    let x = exact_homogeneous_shape(a);
    let y = exact_homogeneous_shape(b);
    let z = combine_shape(c,x,d,y);
    assert forall|v: int| #[trigger] z.dom().contains(v) implies
        0 <= v <= usize::MAX && z[v] != 0 by {
        if x.dom().contains(v) {
            let k = choose|k: usize| #[trigger] a.dom().contains(k) && k as int == v;
        } else {
            let k = choose|k: usize| #[trigger] b.dom().contains(k) && k as int == v;
        }
    };
    assert forall|k: usize| #[trigger] int_native_coeffs(out,k) == coeff(z,k as int) by {
        lemma_combine_shape_coeff(x,y,c,d,k as int);
        assert(a.dom().contains(k) == x.dom().contains(k as int));
        assert(b.dom().contains(k) == y.dom().contains(k as int));
    };
    lemma_exact_shape_map_eq(out,z);
}

#[verifier::spinoff_prover]
fn exact_shape_add_scaled(dest: &mut BTreeMap<usize, ExactInt>, more: &BTreeMap<usize, ExactInt>,
    factor: &ExactInt,
)
    requires exact_shape_map_nonzero(old(dest)@),
    ensures
        exact_shape_map_nonzero(final(dest)@),
        forall|k: usize| #[trigger] int_native_coeffs(final(dest)@,k)
            == int_native_coeffs(old(dest)@,k) + factor.view_int() * int_native_coeffs(more@,k),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let c = factor;
    if c.is_zero() {
        assert forall|k: usize| #[trigger] int_native_coeffs(dest@,k)
            == int_native_coeffs(old(dest)@,k) + factor.view_int() * int_native_coeffs(more@,k) by {
            assert(factor.view_int() * int_native_coeffs(more@,k) == 0) by (nonlinear_arith)
                requires factor.view_int() == 0;
        };
        return;
    }
    let mut iter = more.keys();
    let ghost source = iter.remaining();
    let ghost original = dest@;
    loop
        invariant
            original == old(dest)@,
            c == factor,
            iter.decrease() is Some,
            source.unref().to_set() == more@.dom(),
            iter.remaining().no_duplicates(),
            exact_shape_map_nonzero(dest@),
            forall|k: usize| #[trigger] iter.remaining().unref().to_set().contains(k) ==> more@.dom().contains(k),
            forall|k: usize| #[trigger] int_native_coeffs(dest@,k) == int_native_coeffs(original,k)
                + if !iter.remaining().unref().to_set().contains(k) { c.view_int() * int_native_coeffs(more@,k) } else { 0 },
        decreases iter.decrease().unwrap(),
    {
        let ghost prior = iter.remaining();
        let ghost old_dest = dest@;
        let Some(k) = iter.next() else {
            assert(prior.unref() =~= Seq::<usize>::empty());
            assert(prior.unref().to_set() =~= Set::<usize>::empty());
            assert forall|k: usize| #[trigger] int_native_coeffs(dest@,k)
                == int_native_coeffs(old(dest)@,k) + factor.view_int() * int_native_coeffs(more@,k) by {
                assert(!prior.unref().to_set().contains(k));
                assert(int_native_coeffs(dest@,k) == int_native_coeffs(original,k)
                    + c.view_int() * int_native_coeffs(more@,k));
            };
            return;
        };
        assert(prior[0] == k && prior.unref()[0] == *k);
        proof { prior.unref().to_set_ensures(); }
        assert(prior.unref().to_set().contains(*k));
        assert(more@.dom().contains(*k));
        let product = c.mul(more.get(k).unwrap());
        let next = if let Some(old) = dest.get(k) { old.add(&product) } else { product };
        assert(next.view_int() == int_native_coeffs(old_dest,*k) + c.view_int() * int_native_coeffs(more@,*k));
        if next.is_zero() {
            dest.remove(k);
        } else {
            dest.insert(*k,next);
        }
        let ghost remaining = iter.remaining();
        proof {
            assert(remaining.unref() =~= prior.unref().drop_first());
            let head = seq![*k];
            assert(prior.unref() =~= head + remaining.unref());
            vstd::seq_lib::seq_to_set_distributes_over_add(head, remaining.unref());
            assert(prior.unref().to_set() =~= remaining.unref().to_set().insert(*k));
            assert forall|k: usize| #[trigger] remaining.unref().to_set().contains(k)
                implies more@.dom().contains(k) by {
                assert(prior.unref().to_set().contains(k));
            };
            remaining.unref().to_set_ensures();
            assert(!remaining.unref().to_set().contains(*k)) by {
                if remaining.unref().contains(*k) {
                    let i = choose|i: int| 0 <= i < remaining.len() && #[trigger] remaining.unref()[i] == *k;
                    assert(prior[i+1] == prior[0]);
                    assert(false);
                }
            };
            assert forall|j: usize| #[trigger] int_native_coeffs(dest@,j) == int_native_coeffs(original,j)
                + if !remaining.unref().to_set().contains(j) { c.view_int() * int_native_coeffs(more@,j) } else { 0 } by {
                assert(int_native_coeffs(old_dest,j) == int_native_coeffs(original,j)
                    + if !prior.unref().to_set().contains(j) { c.view_int() * int_native_coeffs(more@,j) } else { 0 });
                if j != *k { assert(prior.unref().to_set().contains(j) == remaining.unref().to_set().contains(j)); }
            };
        }
    }
}

fn exact_shape_combine(a: &BTreeMap<usize,ExactInt>, b: &BTreeMap<usize,ExactInt>,
    c: &ExactInt, d: &ExactInt,
) -> (out: Result<BTreeMap<usize,ExactInt>,LiaCompileError>)
    ensures
        out is Ok <==> bounded_shape(combine_shape(c.view_int(), exact_homogeneous_shape(a@),
            d.view_int(),exact_homogeneous_shape(b@))),
        out is Ok ==> exact_shape_map_nonzero(out->Ok_0@)
            && exact_homogeneous_shape(out->Ok_0@) == combine_shape(c.view_int(),exact_homogeneous_shape(a@),
                d.view_int(),exact_homogeneous_shape(b@)),
{
    let mut out = BTreeMap::new();
    exact_shape_add_scaled(&mut out,a,c);
    let ghost initial = out@;
    exact_shape_add_scaled(&mut out,b,d);
    proof {
        assert forall|k: usize| #[trigger] int_native_coeffs(out@,k)
            == c.view_int() * int_native_coeffs(a@,k) + d.view_int() * int_native_coeffs(b@,k) by {
            assert(int_native_coeffs(initial,k) == c.view_int() * int_native_coeffs(a@,k));
        };
        lemma_exact_shape_combination(out@,a@,b@,c.view_int(),d.view_int());
    }
    if homogeneous_coefficients_fit(&out) {
        proof { lemma_homogeneous_bounds_model(out@); }
        Ok(out)
    } else {
        proof { lemma_homogeneous_bounds_model(out@); }
        Err(LiaCompileError::ModulusPeriodOverflow)
    }
}

fn exact_shape_to_usize(value: &ExactInt) -> (out: Option<usize>)
    ensures
        match out {
            Some(u) => u as int == value.view_int(),
            None => value.view_int() < 0 || value.view_int() > usize::MAX,
        },
{
    let n = match value {
        ExactInt::Small(n) => *n,
        ExactInt::Big(_) => match value.to_signed_limbs().try_to_i128() {
            Some(n) => n,
            None => return None,
        },
    };
    if 0 <= n && n <= usize::MAX as i128 {
        Some(n as usize)
    } else {
        None
    }
}

fn exact_positive_quotient(value: &ExactInt,d: &ExactInt) -> (out: ExactInt)
    requires d.view_int() > 0,
    ensures out.view_int() == value.view_int() / d.view_int(),
{
    value.div_rem_euclid_pos(d).0
}

type ShapeKeyPart = (usize, i128);
type ShapeKeyEdge = (usize, usize, i128);

// Intern the sorted sparse coefficient vector one coefficient at a time.
// The ordered map keys consist entirely of primitive integers.
struct ShapeKeyIndex {
    edges: BTreeMap<ShapeKeyEdge, usize>,
    nodes: Vec<ShapeKeyEdge>,
    keys: Ghost<Seq<Seq<ShapeKeyPart>>>,
}

impl ShapeKeyIndex {
    spec fn wf(self) -> bool {
        &&& self.keys@.len() == self.nodes@.len()
        &&& self.nodes@.len() > 0
        &&& self.keys@[0] == Seq::<ShapeKeyPart>::empty()
        &&& forall|i: int, j: int| 0 <= i < j < self.keys@.len()
            && #[trigger] self.keys@[i] == #[trigger] self.keys@[j] ==> false
        &&& forall|e: ShapeKeyEdge| #[trigger] self.edges@.dom().contains(e) ==> {
            let child = self.edges@[e];
            e.0 < child < self.nodes@.len()
                && self.keys@[child as int] == self.keys@[e.0 as int].push((e.1,e.2))
        }
        &&& forall|i: int| 0 < i < self.keys@.len() ==> {
            let e = #[trigger] self.nodes@[i];
            &&& self.edges@.dom().contains(e)
            &&& self.edges@[e] == i
            &&& self.keys@[i] == self.keys@[e.0 as int].push((e.1,e.2))
        }
    }

    fn new() -> (out: Self)
        ensures out.wf(),
    {
        let ghost keys = seq![Seq::<ShapeKeyPart>::empty()];
        let mut nodes = Vec::new();
        nodes.push((0,0,0));
        Self { edges: BTreeMap::new(), nodes, keys: Ghost(keys) }
    }

    proof fn lemma_new_edge(old: Self, e: ShapeKeyEdge, updated: Self)
        requires
            old.wf(), e.0 < old.nodes@.len() <= usize::MAX, !old.edges@.contains_key(e),
            updated.nodes@ == old.nodes@.push(e),
            updated.keys@ == old.keys@.push(old.keys@[e.0 as int].push((e.1,e.2))),
            updated.edges@ == old.edges@.insert(e,old.nodes@.len() as usize),
        ensures updated.wf(),
    {
        let w = old.keys@[e.0 as int].push((e.1,e.2));
        assert forall|i: int| 0 <= i < old.keys@.len() implies #[trigger] old.keys@[i] != w by {
            if old.keys@[i] == w {
                assert(w.len() > 0);
                assert(i != 0);
                let ex = old.nodes@[i];
                assert(old.edges@.dom().contains(ex));
                assert(ex.0 < i);
                let a = old.keys@[e.0 as int];
                let b = old.keys@[ex.0 as int];
                assert(w == a.push((e.1,e.2)));
                assert(w == b.push((ex.1,ex.2)));
                assert(a.len() + 1 == w.len() && b.len() + 1 == w.len());
                assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k] == b[k] by {
                    assert(a.push((e.1,e.2))[k] == a[k]);
                    assert(b.push((ex.1,ex.2))[k] == b[k]);
                };
                assert(a =~= b);
                assert(w[a.len() as int] == (e.1,e.2));
                assert(w[b.len() as int] == (ex.1,ex.2));
                assert(e.0 == ex.0);
                assert(ex == e);
                assert(false);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < updated.keys@.len()
            && #[trigger] updated.keys@[i] == #[trigger] updated.keys@[j] implies false by {
            if j < old.keys@.len() {
                assert(old.keys@[i] == old.keys@[j]);
            } else {
                assert(old.keys@[i] == w);
            }
        };
        assert forall|x: ShapeKeyEdge| #[trigger] updated.edges@.dom().contains(x) implies {
            let child = updated.edges@[x];
            x.0 < child < updated.nodes@.len()
                && updated.keys@[child as int] == updated.keys@[x.0 as int].push((x.1,x.2))
        } by {
            if x != e {
                assert(old.edges@.dom().contains(x));
                let child = old.edges@[x];
                assert(x.0 < child < old.nodes@.len());
                assert(old.keys@[child as int] == old.keys@[x.0 as int].push((x.1,x.2)));
            } else {
                assert(updated.edges@[x] as int == old.nodes@.len());
            }
        };
        assert forall|i: int| 0 < i < updated.keys@.len() implies {
            let x = #[trigger] updated.nodes@[i];
            &&& updated.edges@.dom().contains(x)
            &&& updated.edges@[x] == i
            &&& updated.keys@[i] == updated.keys@[x.0 as int].push((x.1,x.2))
        } by {
            if i == old.nodes@.len() {
                assert(updated.nodes@[i] == e);
                assert(updated.edges@.dom().contains(e));
            } else {
                let x = old.nodes@[i];
                assert(updated.nodes@[i] == x);
                assert(old.edges@.dom().contains(x));
                assert(x != e);
            }
        };
        assert(updated.keys@[0] == old.keys@[0]);
    }

    fn intern(&mut self, parts: &[(usize,i128)]) -> (out: usize)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            old(self).keys@.is_prefix_of(final(self).keys@),
            out < final(self).nodes@.len(),
            final(self).keys@[out as int] == parts@,
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        broadcast use vstd::laws_cmp::group_laws_cmp;
        let mut i = 0;
        let mut prefix = 0;
        while i < parts.len()
            invariant
                self.wf(), old(self).keys@.is_prefix_of(self.keys@),
                i <= parts.len(), prefix < self.nodes@.len(),
                self.keys@[prefix as int] == parts@.take(i as int),
            decreases parts.len() - i,
        {
            let (var,coef) = parts[i];
            let edge = (prefix,var,coef);
            let ghost prior = *self;
            if let Some(child) = self.edges.get(&edge) {
                prefix = *child;
            } else {
                let idx = self.nodes.len();
                self.nodes.push(edge);
                self.edges.insert(edge,idx);
                self.keys = Ghost(prior.keys@.push(prior.keys@[prefix as int].push((var,coef))));
                proof { Self::lemma_new_edge(prior,edge,*self); }
                prefix = idx;
            }
            proof {
                assert(parts@.take(i as int).push(parts@[i as int]) =~= parts@.take(i as int + 1));
                assert(old(self).keys@.is_prefix_of(self.keys@));
            }
            i += 1;
        }
        assert(parts@.take(parts@.len() as int) =~= parts@);
        prefix
    }
}

spec fn shape_as_key_set(a: Shape) -> Set<ShapeKeyPart> {
    a.dom().map(|k: int| (k as usize, a[k] as i128))
}

spec fn shape_key_ordered(parts: Seq<ShapeKeyPart>) -> bool {
    forall|i: int,j: int| 0 <= i < j < parts.len() ==> #[trigger] parts[i].0 < #[trigger] parts[j].0
}

#[verifier::spinoff_prover]
fn checked_shape_key_parts(coeffs: &BTreeMap<usize,ExactInt>) -> (out: Result<Vec<ShapeKeyPart>,LiaCompileError>)
    ensures
        out is Ok <==> bounded_shape(exact_homogeneous_shape(coeffs@)),
        out is Ok ==> out->Ok_0@.to_set() == shape_as_key_set(exact_homogeneous_shape(coeffs@))
            && shape_key_ordered(out->Ok_0@)
            && out->Ok_0@.len() == coeffs@.dom().len(),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::set::group_set_lemmas;
    let mut iter = coeffs.iter();
    let ghost src = iter.remaining();
    let ghost native_keys = src.map_values(|p: (&usize,&ExactInt)| *p.0);
    let ghost reorder = src.map_values(|p: (&usize,&ExactInt)| (*p.0,p.1.view_int() as i128));
    let ghost a = exact_homogeneous_shape(coeffs@);
    let mut result = Vec::new();
    loop
        invariant
            src.len() == coeffs@.dom().len(),
            src.len() == result@.len() + iter.remaining().len(),
            iter.remaining() == src.skip(result@.len() as int),
            iter.decrease() is Some,
            src.unref().to_set() == coeffs@.kv_pairs(),
            reorder == src.map_values(|p: (&usize,&ExactInt)| (*p.0,p.1.view_int() as i128)),
            native_keys == src.map_values(|p: (&usize,&ExactInt)| *p.0),
            vstd::std_specs::btree::increasing_seq(native_keys),
            a == exact_homogeneous_shape(coeffs@),
            result@ == reorder.take(result@.len() as int),
            forall|i: int| 0 <= i < result@.len() ==> a_abs(#[trigger] src[i].1.view_int()) <= i128::MAX,
        decreases iter.decrease().unwrap(),
    {
        let ghost pos = result@.len() as int;
        let ghost pending = iter.remaining();
        let Some((var, coef)) = iter.next() else {
            proof {
                assert(pending.len() == 0);
                assert(pos == src.len());
                assert(result@ =~= reorder);
                assert forall|k: int| #[trigger] a.dom().contains(k) implies a_abs(a[k]) <= i128::MAX by {
                    let v = choose|v: usize| #[trigger] coeffs@.dom().contains(v) && v as int == k;
                    assert(coeffs@.kv_pairs().contains((v,coeffs@[v])));
                    assert(src.unref().contains((v,coeffs@[v])));
                    let i = choose|i: int| 0 <= i < src.len() && #[trigger] src.unref()[i] == (v,coeffs@[v]);
                    assert(src[i].1.view_int() == a[k]);
                };
                assert forall|p: ShapeKeyPart| #[trigger] result@.to_set().contains(p)
                    == shape_as_key_set(a).contains(p) by {
                    if result@.to_set().contains(p) {
                        let j = choose|j: int| 0 <= j < result@.len() && #[trigger] result@[j] == p;
                        let (v,c) = (*src[j].0, *src[j].1);
                        assert(src.unref()[j] == (v,c));
                        assert(src.unref().contains((v,c)));
                        assert(src.unref().to_set().contains((v,c)));
                        assert(coeffs@.kv_pairs().contains((v,c)));
                        assert(a.dom().contains(v as int));
                        assert(a[v as int] == c.view_int());
                        assert(shape_as_key_set(a).contains(p));
                    }
                    if shape_as_key_set(a).contains(p) {
                        let k = choose|k: int| #[trigger] a.dom().contains(k) && p == (k as usize,a[k] as i128);
                        let v = choose|v: usize| #[trigger] coeffs@.dom().contains(v) && v as int == k;
                        assert(coeffs@.kv_pairs().contains((v,coeffs@[v])));
                        assert(src.unref().to_set().contains((v,coeffs@[v])));
                        assert(src.unref().contains((v,coeffs@[v])));
                        let j = choose|j: int| 0 <= j < src.len() && #[trigger] src.unref()[j] == (v,coeffs@[v]);
                        assert(result@[j] == p);
                    }
                };
                assert(result@.to_set() =~= shape_as_key_set(a));
                assert forall|i: int, j: int| 0 <= i < j < result@.len()
                    implies #[trigger] result@[i].0 < #[trigger] result@[j].0 by {
                    use vstd::std_specs::cmp::OrdSpec;
                    assert(native_keys[i].cmp_spec(&native_keys[j]) is Less);
                    assert(native_keys[i] == result@[i].0 && native_keys[j] == result@[j].0);
                };
            }
            return Ok(result);
        };
        proof {
            assert(pending[0] == src[pos]);
            assert(src[pos] == (var,coef));
            assert(src.unref()[pos] == (*var,*coef));
            vstd::seq_lib::lemma_seq_contains(src.unref(), (*var,*coef));
            assert(src.unref().contains((*var,*coef)));
            assert(src.unref().to_set().contains((*var,*coef)));
            assert(coeffs@.kv_pairs().contains((*var,*coef)));
            assert(a.dom().contains(*var as int));
            assert(a[*var as int] == coef.view_int());
        }
        let c = match coef {
            ExactInt::Small(n) => *n,
            ExactInt::Big(_) => match coef.to_signed_limbs().try_to_i128() {
                Some(x) => x,
                None => return Err(LiaCompileError::ModulusPeriodOverflow),
            },
        };
        if c == i128::MIN {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        result.push((*var,c));
        proof {
            assert(reorder[pos] == (*var,c));
            assert(result@ =~= reorder.take(pos+1));
            assert(iter.remaining() =~= src.skip(pos+1));
        }
    }
}

proof fn lemma_shape_key_no_duplicates(x: Seq<ShapeKeyPart>)
    requires shape_key_ordered(x),
    ensures x.no_duplicates(),
{
    assert forall|i: int,j: int| 0 <= i < x.len() && 0 <= j < x.len() && i != j
        implies #[trigger] x[i] != #[trigger] x[j] by {
        if i < j { assert(x[i].0 < x[j].0); }
        else { assert(x[j].0 < x[i].0); }
    };
}

proof fn lemma_shape_key_unique(x: Seq<ShapeKeyPart>, y: Seq<ShapeKeyPart>)
    requires shape_key_ordered(x), shape_key_ordered(y), x.to_set() == y.to_set(),
    ensures x == y,
{
    use vstd::seq_lib::{lemma_sorted_unique, group_to_multiset_ensures};
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use group_to_multiset_ensures;
    broadcast use vstd::seq_lib::group_seq_properties;
    x.to_set_ensures();
    y.to_set_ensures();
    let le = |u: ShapeKeyPart,v: ShapeKeyPart| u.0 < v.0 || u.0 == v.0 && u.1 <= v.1;
    assert(vstd::relations::total_ordering(le));
    assert(vstd::relations::sorted_by(x,le));
    assert(vstd::relations::sorted_by(y,le));
    lemma_shape_key_no_duplicates(x);
    lemma_shape_key_no_duplicates(y);
    x.lemma_multiset_has_no_duplicates();
    y.lemma_multiset_has_no_duplicates();
    assert forall|k: ShapeKeyPart| #[trigger] x.to_multiset().count(k) == y.to_multiset().count(k) by {
        assert(x.contains(k) == x.to_set().contains(k));
        assert(y.contains(k) == y.to_set().contains(k));
        assert(x.contains(k) == y.contains(k));
    };
    assert(x.to_multiset() =~= y.to_multiset());
    lemma_sorted_unique(x,y,le);
}

spec fn shape_key_representable(a: Shape) -> bool {
    &&& bounded_shape(a)
    &&& forall|k: int| #[trigger] a.dom().contains(k) ==> 0 <= k <= usize::MAX
}

proof fn lemma_shape_key_representation(a: Shape, b: Shape)
    requires shape_key_representable(a), shape_key_representable(b),
        shape_as_key_set(a) == shape_as_key_set(b),
    ensures a == b,
{
    broadcast use vstd::set::group_set_lemmas;
    assert forall|k: int| #[trigger] a.dom().contains(k) implies b.dom().contains(k) && a[k] == b[k] by {
        let v = (k as usize, a[k] as i128);
        assert(a.dom().contains(k));
        assert(a_abs(a[k]) <= i128::MAX);
        assert(shape_as_key_set(a).contains(v));
        let j = choose|j: int| #[trigger] b.dom().contains(j) && (j as usize,b[j] as i128) == v;
        assert(0 <= j <= usize::MAX);
        assert(a_abs(b[j]) <= i128::MAX);
        assert(k == j && b[j] == a[k]);
    };
    assert forall|k: int| #[trigger] b.dom().contains(k) implies a.dom().contains(k) by {
        let v = (k as usize, b[k] as i128);
        assert(b.dom().contains(k));
        assert(shape_as_key_set(b).contains(v));
        let j = choose|j: int| #[trigger] a.dom().contains(j) && (j as usize,a[j] as i128) == v;
        assert(0 <= j <= usize::MAX);
        assert(j == k);
    };
    assert(a =~= b);
}

spec fn indexed_shapes_wf(idx: ShapeKeyIndex, model: Map<usize,Shape>) -> bool {
    &&& idx.wf()
    &&& forall|key: usize| #[trigger] model.dom().contains(key) ==> {
        &&& key < idx.keys@.len()
        &&& shape_key_ordered(idx.keys@[key as int])
        &&& shape_key_representable(model[key])
        &&& idx.keys@[key as int].to_set() == shape_as_key_set(model[key])
    }
}

proof fn lemma_indexed_shapes_insert(
    idx: ShapeKeyIndex, prev: ShapeKeyIndex, model: Map<usize,Shape>, key: usize, shape: Shape,
)
    requires
        indexed_shapes_wf(prev,model),
        idx.wf(), prev.keys@.is_prefix_of(idx.keys@),
        key < idx.keys@.len(),
        shape_key_representable(shape),
        shape_key_ordered(idx.keys@[key as int]),
        idx.keys@[key as int].to_set() == shape_as_key_set(shape),
    ensures
        indexed_shapes_wf(idx,model.insert(key,shape)),
        model.insert(key,shape).values() == model.values().insert(shape),
        model.insert(key,shape).values().len() == model.insert(key,shape).dom().len(),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::map::group_map_lemmas;
    let next = model.insert(key,shape);
    if model.dom().contains(key) {
        assert(prev.keys@[key as int] == idx.keys@[key as int]);
        lemma_shape_key_representation(shape, model[key]);
        assert(next =~= model);
    }
    assert forall|j: usize| #[trigger] next.dom().contains(j) implies {
        &&& j < idx.keys@.len()
        &&& shape_key_ordered(idx.keys@[j as int])
        &&& shape_key_representable(next[j])
        &&& idx.keys@[j as int].to_set() == shape_as_key_set(next[j])
    } by {
        if j != key {
            assert(model.dom().contains(j));
            assert(prev.keys@[j as int] == idx.keys@[j as int]);
        }
    };
    assert(indexed_shapes_wf(idx,next));
    assert forall|u: usize,v: usize| #[trigger] next.dom().contains(u)
        && #[trigger] next.dom().contains(v) && next[u] == next[v] implies u == v by {
        if u != v {
            lemma_shape_key_unique(idx.keys@[u as int],idx.keys@[v as int]);
        }
    };
    assert(next.is_injective());
    next.lemma_injective_values_len();
    assert forall|a: Shape| #[trigger] next.values().contains(a)
        == model.values().insert(shape).contains(a) by {
        if next.values().contains(a) {
            let j = choose|j: usize| #[trigger] next.dom().contains(j) && next[j] == a;
            if j != key { assert(model.dom().contains(j) && model[j] == a); }
        }
        if model.values().insert(shape).contains(a) {
            if a == shape {
                assert(next.dom().contains(key) && next[key] == a);
            } else {
                let j = choose|j: usize| #[trigger] model.dom().contains(j) && model[j] == a;
                assert(j != key);
                assert(next.dom().contains(j) && next[j] == a);
            }
        }
    };
    assert(next.values() =~= model.values().insert(shape));
}

spec fn relation_nonempty_shapes(args: Seq<ConstIntAffineExpr>) -> Set<Shape> {
    args.to_set().map(|a: ConstIntAffineExpr| shape_of(a)).filter(|a: Shape| a.len() > 0)
}

proof fn lemma_relation_append_shape(args: Seq<ConstIntAffineExpr>, e: ConstIntAffineExpr)
    ensures relation_nonempty_shapes(args.push(e)) ==
        if shape_of(e).len() == 0 { relation_nonempty_shapes(args) }
        else { relation_nonempty_shapes(args).insert(shape_of(e)) },
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let a = args.to_set();
    assert(args.push(e).to_set() =~= a.insert(e));
    let f = |x: ConstIntAffineExpr| shape_of(x);
    a.lemma_set_map_insert_commute(e,f);
    let ext = relation_nonempty_shapes(args.push(e));
    let base = relation_nonempty_shapes(args);
    let add = shape_of(e);
    assert forall|t: Shape| #[trigger] ext.contains(t)
        == (base.contains(t) || add.len() > 0 && t == add) by {
        assert(ext.contains(t) == (a.map(f).insert(add).contains(t) && t.len() > 0));
    };
    if add.len() == 0 { assert(ext =~= base); } else { assert(ext =~= base.insert(add)); }
}

proof fn lemma_relation_shape_admission(q: LiaQueryPlan, binders: Seq<bool>)
    requires q is Rel,
    ensures affine_summary(q,binders).ok == (
        relation_nonempty_shapes(q->Rel_args@).len() <= MAX_ABSTRACT_SHAPES
            && forall|i: int| 0 <= i < q->Rel_args@.len()
                ==> bounded_shape(shape_of(#[trigger] q->Rel_args@[i]))),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::map::group_map_lemmas;
    reveal_with_fuel(affine_summary,1);
    let arg = q->Rel_args@;
    let forms = arg.to_set().map(|e: ConstIntAffineExpr| (shape_of(e),1int));
    let fixed = nonempty_shapes(forms);
    let shapes = relation_nonempty_shapes(arg);
    let keys = fixed.map(|x: ScaledShape| x.0);
    let mods = Set::<ScaledShape>::empty();
    assert(nonempty_shapes(mods) =~= mods);
    assert(affine_summary(q,binders) == summary(true,forms,mods,Set::empty(),shape_union(forms)));
    assert(affine_summary(q,binders).ok ==
        (keys.len() <= MAX_ABSTRACT_SHAPES
            && forall|x: ScaledShape| #[trigger] fixed.contains(x) ==> bounded_shape(x.0)));
    assert forall|a: Shape| #[trigger] keys.contains(a)
        == shapes.contains(a) by {
        if shapes.contains(a) {
            let e = choose|e: ConstIntAffineExpr| #[trigger] arg.to_set().contains(e) && a == shape_of(e);
            assert(forms.contains((a,1int)));
            assert(fixed.contains((a,1int)));
        }
        if keys.contains(a) {
            let x = choose|x: ScaledShape| #[trigger] fixed.contains(x) && x.0 == a;
            let e = choose|e: ConstIntAffineExpr| #[trigger] arg.to_set().contains(e) && x == (shape_of(e),1int);
            assert(shapes.contains(a));
        }
    };
    assert(keys =~= shapes);
    assert forall|i: int| affine_summary(q,binders).ok && 0 <= i < arg.len()
        implies bounded_shape(shape_of(#[trigger] arg[i])) by {
        let a = shape_of(arg[i]);
        if a.len() > 0 {
            assert(arg.to_set().contains(arg[i]));
            assert(forms.contains((a,1int)) && fixed.contains((a,1int)));
        } else {
            assert(a.dom() =~= Set::<int>::empty());
        }
    };
    if forall|i: int| 0 <= i < arg.len() ==> bounded_shape(shape_of(#[trigger] arg[i])) {
        assert forall|x: ScaledShape| #[trigger] fixed.contains(x) implies bounded_shape(x.0) by {
            let e = choose|e: ConstIntAffineExpr| #[trigger] arg.to_set().contains(e) && x == (shape_of(e),1int);
            let j = choose|j: int| 0 <= j < arg.len() && #[trigger] arg[j] == e;
            assert(bounded_shape(shape_of(arg[j])));
        };
    }
}

#[verifier::spinoff_prover]
fn lia_check_relation_shapes(args: &[ConstIntAffineExpr]) -> (out: Result<(),LiaCompileError>)
    ensures
        out is Ok <==> (relation_nonempty_shapes(args@).len() <= MAX_ABSTRACT_SHAPES
            && forall|i: int| 0 <= i < args@.len() ==> bounded_shape(shape_of(#[trigger] args@[i]))),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::map::group_map_lemmas;
    let mut keys = ShapeKeyIndex::new();
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let ghost mut model = Map::<usize,Shape>::empty();
    let mut i = 0;
    assert(args@.take(0) =~= Seq::<ConstIntAffineExpr>::empty());
    assert(relation_nonempty_shapes(args@.take(0)) =~= Set::<Shape>::empty());
    while i < args.len()
        invariant
            i <= args.len(),
            indexed_shapes_wf(keys,model),
            model.dom() == seen@,
            model.values() == relation_nonempty_shapes(args@.take(i as int)),
            relation_nonempty_shapes(args@.take(i as int)).len() <= MAX_ABSTRACT_SHAPES,
            forall|j: int| 0 <= j < i ==> bounded_shape(shape_of(#[trigger] args@[j])),
        decreases args.len() - i,
    {
        let e = &args[i];
        let coeff = homogeneous_coefficients(e,None);
        proof { lemma_homogeneous_shape(*e,None,coeff@); }
        let parts = checked_shape_key_parts(&coeff)?;
        let ghost prior = keys;
        let ghost shape = shape_of(*e);
        let ghost prefix = args@.take(i as int+1);
        proof {
            assert(args@.take(i as int + 1) =~= args@.take(i as int).push(*e));
            lemma_relation_append_shape(args@.take(i as int),*e);
        }
        if parts.len() > 0 {
            let key = keys.intern(parts.as_slice());
            seen.insert(key);
            proof {
                lemma_coeff_shape_domain(*e);
                lemma_indexed_shapes_insert(keys,prior,model,key,shape);
                assert(coeff@.dom().len() > 0);
                assert(shape.len() > 0) by {
                    let k = coeff@.dom().choose();
                    assert(coeff@.dom().contains(k));
                    assert(exact_homogeneous_shape(coeff@).dom().contains(k as int));
                    assert(shape.dom().contains(k as int));
                };
                model = model.insert(key,shape);
                assert(seen@ == model.dom());
                assert(model.values() == relation_nonempty_shapes(prefix));
                assert(seen@.len() == relation_nonempty_shapes(prefix).len());
            }
            if seen.len() > MAX_ABSTRACT_SHAPES {
                proof {
                    let a = args@.take(i as int + 1);
                    assert(a.to_set().subset_of(args@.to_set()));
                    assert forall|s: Shape| #[trigger] relation_nonempty_shapes(a).contains(s)
                        implies relation_nonempty_shapes(args@).contains(s) by {
                        let j = choose|j: ConstIntAffineExpr| #[trigger] a.to_set().contains(j) && shape_of(j) == s;
                        assert(args@.to_set().contains(j));
                    };
                    assert(relation_nonempty_shapes(a).subset_of(relation_nonempty_shapes(args@)));
                    vstd::set_lib::lemma_len_subset(relation_nonempty_shapes(a),relation_nonempty_shapes(args@));
                }
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
        } else {
            proof {
                assert(coeff@.dom() =~= Set::<usize>::empty());
                assert(exact_homogeneous_shape(coeff@).dom() =~= Set::<int>::empty());
                assert(shape.len() == 0);
                assert(model.values() == relation_nonempty_shapes(prefix));
            }
        }
        i += 1;
    }
    assert(args@.take(i as int) =~= args@);
    Ok(())
}

spec fn admitted_shapes_wf(s: Admission) -> bool {
    s.ok ==> (s.cmps.map(|x: ScaledShape| x.0).len() <= MAX_ABSTRACT_SHAPES
        && s.mods.len() <= MAX_ABSTRACT_SHAPES
        && (forall|x: ScaledShape| #[trigger] s.cmps.contains(x) ==> bounded_shape(x.0))
        && (forall|x: ScaledShape| #[trigger] s.mods.contains(x) ==> x.1 > 0 && bounded_shape(x.0)))
}

proof fn lemma_filtered_shape_wf(ok: bool, cmps: Set<ScaledShape>, mods: Set<ScaledShape>,
    forced: Set<Shape>, branch: Set<int>,
)
    ensures admitted_shapes_wf(summary(ok,cmps,mods,forced,branch)),
{
    let s = summary(ok,cmps,mods,forced,branch);
    if s.ok {
        assert forall|x: ScaledShape| #[trigger] s.mods.contains(x)
            implies x.1 > 0 && bounded_shape(x.0) by {
            assert(mods.contains(x));
        }
    }
}

proof fn lemma_projected_shape_wf(s: Admission, binders: Seq<bool>)
    ensures admitted_shapes_wf(project_shapes(s, binders)),
{
    broadcast use vstd::set::group_set_lemmas;
    let depends = |x: ScaledShape| coeff(x.0, 0) != 0;
    let cmps = s.cmps.filter(depends);
    let mods = s.mods.filter(depends);
    let forced = s.forced.filter(|a: Shape| coeff(a, 0) != 0);
    let vars = shape_union(s.cmps.union(s.mods));
    let symbolic = exists|k: int| vars.contains(k) && k > 0
        && (k > binders.len() || binders[k - 1]);
    let p = periods(mods);
    let value = project_shapes(s,binders);
    if !s.ok {
        assert(!value.ok);
    } else if !vars.contains(0) {
        reveal(drop_shape_var);
    } else if s.branch.contains(0) && (p > MAX_LIA_ENUM_PERIOD || 2 * p + 1 > usize::MAX) {
        assert(!value.ok);
    } else if !binders.contains(true) || !symbolic {
        assert(value == no_shapes(true));
        lemma_filtered_shape_wf(true, Set::empty(), Set::empty(), Set::empty(), Set::empty());
    } else if forced.len() > 0 {
        reveal(pivot_project);
    } else {
        reveal(cooper_project);
    }
    assert forall|x: ScaledShape| value.ok && #[trigger] value.mods.contains(x)
        implies x.1 > 0 && bounded_shape(x.0) by {};
}

#[verifier::spinoff_prover]
proof fn lemma_affine_shapes_wf(p: LiaQueryPlan, binders: Seq<bool>)
    ensures admitted_shapes_wf(affine_summary(p,binders)),
{
    let s = affine_summary(p,binders);
    match p {
        LiaQueryPlan::Project(_) => {
            let child = p->Project_0;
            lemma_projected_shape_wf(affine_summary(*child, seq![true] + binders),binders);
        },
        LiaQueryPlan::Neg(q) => {
            match *q {
                LiaQueryPlan::Atom(ConstIntAtom::Cmp { op: CmpOp::Ne, .. }) => {},
                _ => reveal(clear_equalities),
            }
        },
        _ => {},
    }
    assert forall|x: ScaledShape| s.ok && #[trigger] s.mods.contains(x)
        implies x.1 > 0 && bounded_shape(x.0) by {};
}

proof fn lemma_clear_shape_keeps_valid(s: Admission, branching: bool)
    requires admitted_shapes_wf(s),
    ensures clear_equalities(s, branching).ok == s.ok,
{
    broadcast use vstd::set::group_set_lemmas;
    let c = nonempty_shapes(s.cmps).map(|x: ScaledShape| x.0);
    let p = s.cmps.map(|x: ScaledShape| x.0);
    assert forall|a: Shape| #[trigger] c.contains(a) implies p.contains(a) by {
        let v = choose|x: ScaledShape| #[trigger] nonempty_shapes(s.cmps).contains(x) && x.0 == a;
        assert(s.cmps.contains(v));
        assert(exists|x: ScaledShape| s.cmps.contains(x) && x.0 == a);
    }
    assert(c.subset_of(p));
    vstd::set_lib::lemma_len_subset(c,p);
    assert(nonempty_shapes(s.mods).subset_of(s.mods));
    vstd::set_lib::lemma_len_subset(nonempty_shapes(s.mods),s.mods);
    assert forall|x: ScaledShape| s.ok && #[trigger] nonempty_shapes(s.cmps).contains(x)
        implies bounded_shape(x.0) by { assert(s.cmps.contains(x)); }
}

proof fn lemma_affine_tail_bounded(a: Shape)
    requires bounded_shape(a),
    ensures bounded_shape(tail_shape(a)),
{
    broadcast use vstd::set::group_set_lemmas;
    let tail = tail_shape(a);
    assert forall|k: int| #[trigger] tail.dom().contains(k)
        implies a_abs(tail[k]) <= i128::MAX by {
        let w = choose|i: int| #[trigger] a.dom().contains(i) && 0 < i && i - 1 == k;
        assert(w == k + 1);
    };
}

#[verifier::spinoff_prover]
proof fn lemma_drop_shape_keeps_valid(s: Admission, indep: bool)
    requires admitted_shapes_wf(s),
    ensures
        drop_shape_var(s,indep).ok == s.ok,
        admitted_shapes_wf(drop_shape_var(s,indep)),
{
    broadcast use vstd::set::group_set_lemmas;
    let keep = |x: ScaledShape| !indep || coeff(x.0, 0) == 0;
    let shift = |x: ScaledShape| (tail_shape(x.0), x.1);
    let cmps = s.cmps.filter(keep).map(shift);
    let mods = s.mods.filter(keep).map(shift);
    let proj = |x: ScaledShape| x.0;
    let from = s.cmps.map(proj);
    let tails = from.map(|a: Shape| tail_shape(a));
    let out_c = nonempty_shapes(cmps).map(proj);
    let out_m = nonempty_shapes(mods);
    if s.ok {
        assert forall|a: Shape| #[trigger] out_c.contains(a) implies tails.contains(a) by {
            let item = choose|x: ScaledShape| #[trigger] nonempty_shapes(cmps).contains(x)
                && x.0 == a;
            assert(cmps.contains(item));
            let original = choose|x: ScaledShape| #[trigger] s.cmps.filter(keep).contains(x)
                && shift(x) == item;
            assert(s.cmps.contains(original));
            assert(from.contains(original.0));
            assert(tails.contains(tail_shape(original.0)));
        };
        assert(out_c.subset_of(tails));
        vstd::set_lib::lemma_len_subset(out_c,tails);
        vstd::set_lib::lemma_map_size_bound(from,tails,|a: Shape| tail_shape(a));
        vstd::set_lib::lemma_len_subset(s.mods.filter(keep),s.mods);
        vstd::set_lib::lemma_map_size_bound(s.mods.filter(keep),mods,shift);
        vstd::set_lib::lemma_len_subset(out_m,mods);
        assert forall|x: ScaledShape| #[trigger] nonempty_shapes(cmps).contains(x)
            implies bounded_shape(x.0) by {
            assert(cmps.contains(x));
            let old = choose|z: ScaledShape| #[trigger] s.cmps.filter(keep).contains(z) && shift(z) == x;
            assert(s.cmps.contains(old));
            lemma_affine_tail_bounded(old.0);
        };
        assert forall|x: ScaledShape| #[trigger] mods.contains(x)
            implies x.1 > 0 && bounded_shape(x.0) by {
            let old = choose|z: ScaledShape| #[trigger] s.mods.filter(keep).contains(z) && shift(z) == x;
            assert(s.mods.contains(old));
            lemma_affine_tail_bounded(old.0);
        };
    }
    assert forall|x: ScaledShape| drop_shape_var(s,indep).ok && #[trigger] out_m.contains(x)
        implies x.1 > 0 && bounded_shape(x.0) by {
        assert(mods.contains(x));
    };
}

spec fn affine_binder_view(binders: Seq<BinderKind>) -> Seq<bool> {
    Seq::new(binders.len(), |i: int| binders[binders.len() - 1 - i] == BinderKind::Project)
}

proof fn lemma_neg_shape_keeps_valid(p: LiaQueryPlan, binders: Seq<bool>)
    ensures affine_summary(LiaQueryPlan::Neg(Box::new(p)),binders).ok
        == affine_summary(p,binders).ok,
{
    match p {
        LiaQueryPlan::Atom(ConstIntAtom::Cmp { op: CmpOp::Ne, lhs, rhs }) => {
            let shape = combine_shape(1, shape_of(lhs), -1, shape_of(rhs));
            lemma_single_shape_summary_ok(shape,None);
            assert(comparison_shape(shape, true, true).ok == comparison_shape(shape, true, false).ok);
        },
        _ => {
            let a = affine_summary(p, binders);
            lemma_affine_shapes_wf(p, binders);
            lemma_clear_shape_keeps_valid(a,true);
        },
    }
}

#[cfg(verus_keep_ghost)]
ghost struct ShapeFootprint {
    cmp: Set<Shape>,
    mods: Set<ScaledShape>,
}

spec fn shape_footprint(s: Admission) -> ShapeFootprint {
    ShapeFootprint {
        cmp: nonempty_shapes(s.cmps).map(|p: ScaledShape| p.0),
        mods: nonempty_shapes(s.mods),
    }
}

spec fn shape_footprint_cap(s: ShapeFootprint) -> bool {
    s.cmp.len() <= MAX_ABSTRACT_SHAPES && s.mods.len() <= MAX_ABSTRACT_SHAPES
}

spec fn shape_footprint_empty() -> ShapeFootprint {
    ShapeFootprint { cmp: Set::empty(), mods: Set::empty() }
}

spec fn shape_footprint_union(a: ShapeFootprint,b: ShapeFootprint) -> ShapeFootprint {
    ShapeFootprint { cmp: a.cmp.union(b.cmp), mods: a.mods.union(b.mods) }
}

proof fn lemma_shape_footprint_union_bound(a: ShapeFootprint,b: ShapeFootprint)
    ensures shape_footprint_cap(shape_footprint_union(a,b))
        ==> shape_footprint_cap(a) && shape_footprint_cap(b),
{
    let both = shape_footprint_union(a,b);
    vstd::set_lib::lemma_len_subset(a.cmp,both.cmp);
    vstd::set_lib::lemma_len_subset(a.mods,both.mods);
    vstd::set_lib::lemma_len_subset(b.cmp,both.cmp);
    vstd::set_lib::lemma_len_subset(b.mods,both.mods);
}

proof fn lemma_nonempty_shapes_union(a: Set<ScaledShape>, b: Set<ScaledShape>)
    ensures nonempty_shapes(a.union(b)) == nonempty_shapes(a).union(nonempty_shapes(b)),
{
    broadcast use vstd::set::group_set_lemmas;
    assert(nonempty_shapes(a.union(b)) =~= nonempty_shapes(a).union(nonempty_shapes(b)));
}

proof fn lemma_nonempty_shapes_idem(a: Set<ScaledShape>)
    ensures nonempty_shapes(nonempty_shapes(a)) == nonempty_shapes(a),
{
    broadcast use vstd::set::group_set_lemmas;
    assert(nonempty_shapes(nonempty_shapes(a)) =~= nonempty_shapes(a));
}

#[verifier::spinoff_prover]
proof fn lemma_merge_shape_footprint(a: Admission,b: Admission,branching: bool)
    requires admitted_shapes_wf(a), admitted_shapes_wf(b),
    ensures
        shape_footprint(merge_shapes(a,b,branching))
            == shape_footprint_union(shape_footprint(a),shape_footprint(b)),
        merge_shapes(a,b,branching).ok == (a.ok && b.ok
            && shape_footprint_cap(shape_footprint_union(shape_footprint(a),shape_footprint(b)))),
{
    broadcast use vstd::set::group_set_lemmas;
    let c = a.cmps.union(b.cmps);
    let m = a.mods.union(b.mods);
    let u = merge_shapes(a,b,branching);
    let p = |x: ScaledShape| x.0;
    assert(u.cmps == nonempty_shapes(c));
    assert(u.mods == nonempty_shapes(m));
    lemma_nonempty_shapes_idem(c);
    lemma_nonempty_shapes_idem(m);
    lemma_nonempty_shapes_union(a.cmps,b.cmps);
    lemma_nonempty_shapes_union(a.mods,b.mods);
    nonempty_shapes(a.cmps).lemma_map_union_commute(nonempty_shapes(b.cmps),p);
    if a.ok && b.ok {
        assert forall|x: ScaledShape| #[trigger] nonempty_shapes(c).contains(x)
            implies bounded_shape(x.0) by {
            assert(a.cmps.contains(x) || b.cmps.contains(x));
        };
        assert forall|x: ScaledShape| #[trigger] m.contains(x) implies x.1 > 0 && bounded_shape(x.0) by {
            assert(a.mods.contains(x) || b.mods.contains(x));
        };
    }
}

proof fn lemma_clear_shape_footprint(a: Admission,branching: bool)
    ensures shape_footprint(clear_equalities(a,branching)) == shape_footprint(a),
{
    lemma_nonempty_shapes_idem(a.cmps);
    lemma_nonempty_shapes_idem(a.mods);
}

spec fn pending_lia_footprint(work: Seq<&LiaQueryPlan>, binders: Seq<bool>) -> (bool, ShapeFootprint)
    decreases work.len(),
{
    if work.len() == 0 { (true,shape_footprint_empty()) }
    else {
        let f = affine_summary(*work.last(),binders);
        let pending = pending_lia_footprint(work.drop_last(),binders);
        (f.ok && pending.0,shape_footprint_union(shape_footprint(f),pending.1))
    }
}

proof fn lemma_pending_lia_footprint_push(work: Seq<&LiaQueryPlan>, q: &LiaQueryPlan, binders: Seq<bool>)
    ensures
        pending_lia_footprint(work.push(q),binders).0
            == (affine_summary(*q,binders).ok && pending_lia_footprint(work,binders).0),
        pending_lia_footprint(work.push(q),binders).1
            == shape_footprint_union(shape_footprint(affine_summary(*q,binders)),pending_lia_footprint(work,binders).1),
{
    assert(work.push(q).drop_last() =~= work);
}

spec fn footprint_pending_admission(
    work: Seq<&LiaQueryPlan>, binders: Seq<bool>, done: ShapeFootprint,
) -> bool {
    let todo = pending_lia_footprint(work,binders);
    todo.0 && shape_footprint_cap(shape_footprint_union(todo.1,done))
}

proof fn lemma_shape_footprint_assoc(a: ShapeFootprint,b: ShapeFootprint,c: ShapeFootprint)
    ensures
        shape_footprint_union(shape_footprint_union(a,b),c) == shape_footprint_union(a,shape_footprint_union(b,c)),
        shape_footprint_union(a,b) == shape_footprint_union(b,a),
{
    assert(a.cmp.union(b.cmp).union(c.cmp) =~= a.cmp.union(b.cmp.union(c.cmp)));
    assert(a.mods.union(b.mods).union(c.mods) =~= a.mods.union(b.mods.union(c.mods)));
    assert(a.cmp.union(b.cmp) =~= b.cmp.union(a.cmp));
    assert(a.mods.union(b.mods) =~= b.mods.union(a.mods));
}

proof fn lemma_lia_footprint_consume(
    work: Seq<&LiaQueryPlan>, q: &LiaQueryPlan, binders: Seq<bool>, done: ShapeFootprint,
)
    requires affine_summary(*q,binders).ok,
    ensures footprint_pending_admission(work.push(q),binders,done)
        == footprint_pending_admission(work,binders,shape_footprint_union(done,shape_footprint(affine_summary(*q,binders)))),
{
    lemma_pending_lia_footprint_push(work,q,binders);
    let qf = shape_footprint(affine_summary(*q,binders));
    let wf = pending_lia_footprint(work,binders).1;
    lemma_shape_footprint_assoc(qf,wf,done);
    lemma_shape_footprint_assoc(wf,qf,done);
    lemma_shape_footprint_assoc(qf,done,wf);
}

proof fn lemma_shape_footprint_accepted(s: Admission)
    requires s.ok, admitted_shapes_wf(s),
    ensures shape_footprint_cap(shape_footprint(s)),
{
    lemma_clear_shape_keeps_valid(s,false);
}

proof fn lemma_lia_footprint_start(q: &LiaQueryPlan, binders: Seq<bool>)
    ensures footprint_pending_admission(seq![q],binders,shape_footprint_empty())
        == affine_summary(*q,binders).ok,
{
    lemma_pending_lia_footprint_push(Seq::empty(),q,binders);
    let s = affine_summary(*q,binders);
    if s.ok {
        lemma_affine_shapes_wf(*q,binders);
        lemma_shape_footprint_accepted(s);
    }
    let obs = shape_footprint(s);
    assert(obs.cmp.union(Set::empty()) =~= obs.cmp);
    assert(obs.mods.union(Set::empty()) =~= obs.mods);
}

proof fn lemma_lia_footprint_replace(
    work: Seq<&LiaQueryPlan>, x: &LiaQueryPlan, y: &LiaQueryPlan, b: Seq<bool>, done: ShapeFootprint,
)
    requires
        affine_summary(*x,b).ok == affine_summary(*y,b).ok,
        shape_footprint(affine_summary(*x,b)) == shape_footprint(affine_summary(*y,b)),
    ensures footprint_pending_admission(work.push(x),b,done) == footprint_pending_admission(work.push(y),b,done),
{
    lemma_pending_lia_footprint_push(work,x,b);
    lemma_pending_lia_footprint_push(work,y,b);
}

proof fn lemma_lia_footprint_expand_binary(
    work: Seq<&LiaQueryPlan>, q: &LiaQueryPlan, x: &LiaQueryPlan, y: &LiaQueryPlan,
    b: Seq<bool>, done: ShapeFootprint, disj: bool,
)
    requires
        affine_summary(*q,b) == merge_shapes(affine_summary(*x,b),affine_summary(*y,b),disj),
    ensures footprint_pending_admission(work.push(q),b,done)
        == footprint_pending_admission(work.push(y).push(x),b,done),
{
    let l = affine_summary(*x,b);
    let r = affine_summary(*y,b);
    let lf = shape_footprint(l);
    let rf = shape_footprint(r);
    let both = shape_footprint_union(lf,rf);
    let outer = pending_lia_footprint(work,b).1;
    let tail = shape_footprint_union(outer,done);
    lemma_affine_shapes_wf(*x,b);
    lemma_affine_shapes_wf(*y,b);
    lemma_merge_shape_footprint(l,r,disj);
    lemma_pending_lia_footprint_push(work,q,b);
    lemma_pending_lia_footprint_push(work,y,b);
    lemma_pending_lia_footprint_push(work.push(y),x,b);
    lemma_shape_footprint_assoc(lf,rf,outer);
    lemma_shape_footprint_assoc(both,outer,done);
    lemma_shape_footprint_union_bound(both,tail);
}

proof fn lemma_lia_footprint_neg(q: LiaQueryPlan,b: Seq<bool>)
    ensures shape_footprint(affine_summary(LiaQueryPlan::Neg(Box::new(q)),b))
        == shape_footprint(affine_summary(q,b)),
{
    lemma_neg_shape_keeps_valid(q,b);
    match q {
        LiaQueryPlan::Atom(ConstIntAtom::Cmp { op: CmpOp::Ne, lhs, rhs }) => {},
        _ => lemma_clear_shape_footprint(affine_summary(q,b),true),
    }
}

proof fn lemma_footprint_comparison_single(item: Shape,eq: bool,branch: bool)
    ensures shape_footprint(comparison_shape(item,eq,branch)) == footprint_single(item,None),
{
    broadcast use vstd::set::group_set_lemmas;
    let q = comparison_shape(item,eq,branch);
    let src = set![(item,1int)];
    let kept = nonempty_shapes(src);
    let keys = shape_footprint(q).cmp;
    lemma_nonempty_shapes_idem(src);
    assert(q.cmps == kept);
    assert forall|s: Shape| #[trigger] keys.contains(s) == (s == item && item.len() > 0) by {
        if keys.contains(s) {
            let p = choose|p: ScaledShape| #[trigger] kept.contains(p) && p.0 == s;
            assert(src.contains(p));
        }
        if s == item && item.len() > 0 {
            assert(src.contains((s,1int)));
            assert(kept.contains((s,1int)));
            assert(keys.contains(s));
        }
    };
    assert(keys =~= if item.len() == 0 { Set::<Shape>::empty() } else { set![item] });
    assert(shape_footprint(q).mods =~= Set::<ScaledShape>::empty());
}

proof fn lemma_lia_footprint_single_atom(a: ConstIntAtom,b: Seq<bool>)
    ensures
        shape_footprint(affine_summary(LiaQueryPlan::Atom(a),b)) == match a {
            ConstIntAtom::Cmp { lhs, rhs, .. } =>
                footprint_single(combine_shape(1,shape_of(lhs),-1,shape_of(rhs)),None),
            ConstIntAtom::Congr { expr, modulus, .. } =>
                footprint_single(shape_of(expr),Some(modulus as usize)),
        },
{
    broadcast use vstd::set::group_set_lemmas;
    let s = affine_summary(LiaQueryPlan::Atom(a),b);
    match a {
        ConstIntAtom::Cmp{lhs,rhs,op} => {
            let item = combine_shape(1,shape_of(lhs),-1,shape_of(rhs));
            lemma_footprint_comparison_single(item,op == CmpOp::Eq,false);
        },
        ConstIntAtom::Congr{expr,modulus,..} => {
            let item = shape_of(expr);
            let src = set![(item,modulus as int)];
            lemma_nonempty_shapes_idem(src);
            let cs = shape_footprint(s).cmp;
            let ms = shape_footprint(s).mods;
            assert(cs =~= Set::<Shape>::empty());
            assert(ms =~= if item.len() == 0 { Set::<ScaledShape>::empty() } else { src });
        },
    }
}

spec fn pending_flat_weight(steps: Seq<&LiaQueryPlan>) -> nat
    decreases steps.len(),
{
    if steps.len() == 0 { 0 }
    else { pending_flat_weight(steps.drop_last()) + lia_arity_query_weight(*steps.last()) }
}

proof fn lemma_pending_flat_weight(steps: Seq<&LiaQueryPlan>, q: &LiaQueryPlan)
    ensures pending_flat_weight(steps.push(q)) == pending_flat_weight(steps) + lia_arity_query_weight(*q),
{
    assert(steps.push(q).drop_last() =~= steps);
}
struct FlatShapeSet {
    keys: ShapeKeyIndex,
    comparisons: BTreeSet<usize>,
    congruences: BTreeSet<(usize,usize)>,
    #[cfg(verus_keep_ghost)]
    model: Ghost<Map<usize,Shape>>,
}

impl FlatShapeSet {
    spec fn wf(self) -> bool {
        &&& indexed_shapes_wf(self.keys,self.model@)
        &&& forall|id: usize| #[trigger] self.model@.dom().contains(id) ==> self.model@[id].len()>0
        &&& self.comparisons@.subset_of(self.model@.dom())
        &&& self.model@.dom() == self.comparisons@.union(self.congruences@.map(|p: (usize,usize)| p.1))
        &&& forall|mk: (usize,usize)| #[trigger] self.congruences@.contains(mk)
            ==> self.model@.dom().contains(mk.1) && mk.0 > 0
    }

    spec fn footprint(self) -> ShapeFootprint {
        ShapeFootprint {
            cmp: self.comparisons@.map(|k: usize| self.model@[k]),
            mods: self.congruences@.map(|mk: (usize,usize)| (self.model@[mk.1],mk.0 as int)),
        }
    }

    fn new() -> (out: Self)
        ensures out.wf(), out.footprint() == shape_footprint_empty(),
            out.model@ == Map::<usize,Shape>::empty(),
            out.comparisons@ == Set::<usize>::empty(),
            out.congruences@ == Set::<(usize,usize)>::empty(),
    {
        let ghost model = Map::<usize,Shape>::empty();
        let out = Self {
            keys: ShapeKeyIndex::new(),
            comparisons: BTreeSet::new(),
            congruences: BTreeSet::new(),
            #[cfg(verus_keep_ghost)]
            model: Ghost(model),
        };
        proof {
            assert(out.footprint().cmp =~= Set::<Shape>::empty());
            assert(out.model@.dom() =~= Set::<usize>::empty());
            assert(out.comparisons@.union(out.congruences@.map(|p: (usize,usize)| p.1)) =~= Set::<usize>::empty());
            assert(out.footprint().mods =~= Set::<ScaledShape>::empty());
        }
        out
    }

    fn within_limits(&self) -> (valid: bool)
        requires self.wf(),
        ensures valid == shape_footprint_cap(self.footprint()),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        broadcast use vstd::laws_cmp::group_laws_cmp;
        let ghost cmps = self.comparisons@;
        let ghost mods = self.congruences@;
        let ghost cmp_key = |id: usize| self.model@[id];
        let ghost mod_key = |mk: (usize,usize)| (self.model@[mk.1],mk.0 as int);
        proof {
            assert forall|i: usize, j: usize| #[trigger] cmps.contains(i)
                && #[trigger] cmps.contains(j) && cmp_key(i) == cmp_key(j) implies i == j by {
                lemma_flat_shape_no_alias(*self,i,j);
            };
            assert forall|i: (usize,usize), j: (usize,usize)| #[trigger] mods.contains(i)
                && #[trigger] mods.contains(j) && mod_key(i) == mod_key(j) implies i == j by {
                lemma_flat_shape_no_alias(*self,i.1,j.1);
            };
            vstd::set_lib::lemma_map_size(cmps,self.footprint().cmp,cmp_key);
            vstd::set_lib::lemma_map_size(mods,self.footprint().mods,mod_key);
        }
        self.comparisons.len() <= MAX_ABSTRACT_SHAPES && self.congruences.len() <= MAX_ABSTRACT_SHAPES
    }
}

proof fn lemma_flat_shape_no_alias(db: FlatShapeSet, a: usize,b: usize)
    requires db.wf(), db.model@.dom().contains(a), db.model@.dom().contains(b),
        db.model@[a] == db.model@[b],
    ensures a == b,
{
    if a != b {
        lemma_shape_key_unique(db.keys.keys@[a as int],db.keys.keys@[b as int]);
    }
}

spec fn footprint_single(shape: Shape, modulus: Option<usize>) -> ShapeFootprint {
    if shape.len() == 0 { shape_footprint_empty() }
    else {
        match modulus {
            None => ShapeFootprint { cmp: set![shape], mods: Set::empty() },
            Some(m) => ShapeFootprint { cmp: Set::empty(), mods: set![(shape,m as int)] },
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flat_shape_insert(a: FlatShapeSet, b: FlatShapeSet, id:usize, shape:Shape, mod_: Option<usize>)
    requires
        a.wf(), b.keys.wf(), a.keys.keys@.is_prefix_of(b.keys.keys@),
        id < b.keys.keys@.len(),
        shape_key_representable(shape),
        shape_key_ordered(b.keys.keys@[id as int]),
        b.keys.keys@[id as int].to_set() == shape_as_key_set(shape),
        shape.len() > 0,
        mod_ is Some ==> mod_->0 > 0,
        b.model@ == a.model@.insert(id,shape),
        mod_ is None ==> b.comparisons@ == a.comparisons@.insert(id),
        mod_ is Some ==> b.comparisons@ == a.comparisons@,
        mod_ is Some ==> b.congruences@ == a.congruences@.insert((mod_->0,id)),
        mod_ is None ==> b.congruences@ == a.congruences@,
    ensures b.wf(), b.footprint() == shape_footprint_union(a.footprint(),footprint_single(shape,mod_)),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::map::group_map_lemmas;
    lemma_indexed_shapes_insert(b.keys,a.keys,a.model@,id,shape);
    assert forall|k: usize| #[trigger] b.model@.dom().contains(k) implies b.model@[k].len()>0 by {
        if k != id { assert(a.model@.dom().contains(k)); }
    };
    if a.model@.dom().contains(id) {
        assert(a.keys.keys@[id as int] == b.keys.keys@[id as int]);
        lemma_shape_key_representation(shape,a.model@[id]);
    }
    assert forall|k: usize| #[trigger] a.model@.dom().contains(k) implies b.model@[k] == a.model@[k] by {};
    assert forall|pair: (usize,usize)| #[trigger] b.congruences@.contains(pair)
        implies b.model@.dom().contains(pair.1) && pair.0 > 0 by {
        if mod_ is None || pair != (mod_->0,id) {
            assert(a.congruences@.contains(pair));
        }
    };
    assert(b.comparisons@.subset_of(b.model@.dom()));
    if let Some(m) = mod_ {
        a.congruences@.lemma_set_map_insert_commute((m,id),|p: (usize,usize)| p.1);
    }
    assert(b.model@.dom() =~= b.comparisons@.union(b.congruences@.map(|p: (usize,usize)| p.1)));
    let aa = a.footprint();
    let bb = b.footprint();
    let next = shape_footprint_union(aa,footprint_single(shape,mod_));
    assert forall|s: Shape| #[trigger] bb.cmp.contains(s) == next.cmp.contains(s) by {
        if bb.cmp.contains(s) {
            let k = choose|k: usize| #[trigger] b.comparisons@.contains(k) && b.model@[k] == s;
            if a.comparisons@.contains(k) {
                assert(a.model@.dom().contains(k));
                assert(a.model@[k] == s);
                assert(aa.cmp.contains(s));
            } else {
                assert(mod_ is None && k == id && s == shape);
            }
        }
        if next.cmp.contains(s) {
            if aa.cmp.contains(s) {
                let k = choose|k: usize| #[trigger] a.comparisons@.contains(k) && a.model@[k] == s;
                assert(a.model@.dom().contains(k));
                assert(b.comparisons@.contains(k) && b.model@[k] == s);
            } else {
                assert(mod_ is None && s == shape);
                assert(b.comparisons@.contains(id) && b.model@[id] == s);
            }
        }
    };
    assert(bb.cmp =~= next.cmp);
    assert forall|s: ScaledShape| #[trigger] bb.mods.contains(s) == next.mods.contains(s) by {
        if bb.mods.contains(s) {
            let p = choose|p: (usize,usize)| #[trigger] b.congruences@.contains(p)
                && (b.model@[p.1],p.0 as int) == s;
            if a.congruences@.contains(p) {
                assert(a.model@.dom().contains(p.1));
                assert((a.model@[p.1],p.0 as int) == s);
                assert(aa.mods.contains(s));
            } else {
                assert(mod_ is Some && p == (mod_->0,id) && s == (shape,mod_->0 as int));
            }
        }
        if next.mods.contains(s) {
            if aa.mods.contains(s) {
                let p = choose|p: (usize,usize)| #[trigger] a.congruences@.contains(p)
                    && (a.model@[p.1],p.0 as int) == s;
                assert(a.model@.dom().contains(p.1));
                assert(b.congruences@.contains(p));
                assert((b.model@[p.1],p.0 as int) == s);
            } else {
                assert(mod_ is Some && s == (shape,mod_->0 as int));
                assert(b.congruences@.contains((mod_->0,id)));
                assert((b.model@[id],mod_->0 as int) == s);
            }
        }
    };
    assert(bb.mods =~= next.mods);
}

#[verifier::spinoff_prover]
fn lia_flat_insert_coefficients(
    state: &mut FlatShapeSet, coeff: &BTreeMap<usize,ExactInt>, modulus: Option<usize>,
) -> (out: Result<Option<usize>,LiaCompileError>)
    requires old(state).wf(), modulus is Some ==> modulus->0 > 0,
    ensures
        final(state).wf(),
        forall|j: usize| #[trigger] old(state).model@.dom().contains(j)
            ==> final(state).model@.dom().contains(j) && final(state).model@[j] == old(state).model@[j],
        out is Err || (out is Ok && out->Ok_0 is None) ==> *final(state) == *old(state),
        out is Ok && out->Ok_0 is Some ==> {
            let key = out->Ok_0->0;
            &&& final(state).model@ == old(state).model@.insert(key,exact_homogeneous_shape(coeff@))
            &&& final(state).comparisons@ == if modulus is None {
                old(state).comparisons@.insert(key)
            } else { old(state).comparisons@ }
            &&& final(state).congruences@ == if modulus is Some {
                old(state).congruences@.insert((modulus->0,key))
            } else { old(state).congruences@ }
        },
        out is Ok <==> bounded_shape(exact_homogeneous_shape(coeff@)),
        out is Ok ==> (out->Ok_0 is None) == (exact_homogeneous_shape(coeff@).len() == 0),
        out is Ok ==> final(state).footprint() == shape_footprint_union(old(state).footprint(),
            footprint_single(exact_homogeneous_shape(coeff@),modulus)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::laws_cmp::group_laws_cmp;
    broadcast use vstd::set::group_set_lemmas;
    let parts = checked_shape_key_parts(coeff)?;
    let ghost prev = *state;
    let ghost shape = exact_homogeneous_shape(coeff@);
    if parts.len() != 0 {
        let id = state.keys.intern(parts.as_slice());
        match modulus {
            Some(m) => { state.congruences.insert((m,id)); },
            None => { state.comparisons.insert(id); },
        }
        #[cfg(verus_keep_ghost)]
        { state.model = Ghost(prev.model@.insert(id,shape)); }
        proof {
            assert(shape.len() > 0) by {
                let k = coeff@.dom().choose();
                assert(coeff@.dom().contains(k));
                assert(shape.dom().contains(k as int));
            };
            assert forall|k: int| #[trigger] shape.dom().contains(k) implies 0 <= k <= usize::MAX by {
                let x = choose|x: usize| #[trigger] coeff@.dom().contains(x) && x as int == k;
            };
            lemma_flat_shape_insert(prev,*state,id,shape,modulus);
            if prev.model@.dom().contains(id) {
                assert(prev.keys.keys@[id as int] == state.keys.keys@[id as int]);
                lemma_shape_key_representation(shape,prev.model@[id]);
            }
            assert forall|j: usize| #[trigger] prev.model@.dom().contains(j) implies
                state.model@.dom().contains(j) && state.model@[j] == prev.model@[j] by {};

        }
        return Ok(Some(id));
    } else {
        proof {
            assert(coeff@.dom() =~= Set::<usize>::empty());
            assert(shape.dom() =~= Set::<int>::empty());
            assert(state.footprint().cmp.union(Set::empty()) =~= state.footprint().cmp);
            assert(state.footprint().mods.union(Set::empty()) =~= state.footprint().mods);
        }
    }
    Ok(None)
}

struct IndexedShapeSummary {
    flat: FlatShapeSet,
    rows: BTreeMap<usize, BTreeMap<usize,ExactInt>>,
    scales: BTreeMap<usize, ExactInt>,
    forced: BTreeSet<usize>,
    branch: BTreeSet<usize>,
}

impl IndexedShapeSummary {
    spec fn wf(self) -> bool {
        &&& self.flat.wf()
        &&& self.rows@.dom() == self.flat.model@.dom()
        &&& self.scales@.dom() == self.flat.comparisons@
        &&& self.forced@.subset_of(self.flat.comparisons@)
        &&& forall|k: usize| #[trigger] self.rows@.dom().contains(k) ==>
            exact_homogeneous_shape(self.rows@[k]@) == self.flat.model@[k]
                && exact_shape_map_nonzero(self.rows@[k]@)
        &&& forall|k: usize| #[trigger] self.scales@.dom().contains(k) ==>
            self.scales@[k].view_int() > 0
    }

    fn new() -> (out: Self)
        ensures out.wf(), out.flat.footprint() == shape_footprint_empty(),
            out.flat.comparisons@ == Set::<usize>::empty(),
            out.flat.congruences@ == Set::<(usize,usize)>::empty(),
            out.forced@ == Set::<usize>::empty(),
            out.branch@ == Set::<usize>::empty(),
    {
        Self {
            flat: FlatShapeSet::new(),
            rows: BTreeMap::new(),
            scales: BTreeMap::new(),
            forced: BTreeSet::new(),
            branch: BTreeSet::new(),
        }
    }

    fn add_comparison(&mut self, coefficients: BTreeMap<usize,ExactInt>, raw: &ExactInt)
        -> (out: Result<Option<usize>,LiaCompileError>)
        requires old(self).wf(), raw.view_int() >= 0, exact_shape_map_nonzero(coefficients@),
        ensures
            final(self).wf(),
            final(self).flat.footprint().mods == old(self).flat.footprint().mods,
            out is Ok && out->Ok_0 is None ==> *final(self) == *old(self) && exact_homogeneous_shape(coefficients@).len() == 0,
            forall|j: usize| #[trigger] old(self).flat.model@.dom().contains(j)
                ==> final(self).flat.model@.dom().contains(j)
                    && final(self).flat.model@[j] == old(self).flat.model@[j],
            out is Ok <==> bounded_shape(exact_homogeneous_shape(coefficients@)),
            out is Ok ==> (out->Ok_0 is None) == (exact_homogeneous_shape(coefficients@).len() == 0),
            out is Ok && out->Ok_0 is None ==> *final(self) == *old(self),
            out is Ok ==> final(self).flat.footprint() == shape_footprint_union(old(self).flat.footprint(),
                footprint_single(exact_homogeneous_shape(coefficients@),None)),
            final(self).forced@ == old(self).forced@ && final(self).branch@ == old(self).branch@,
            out is Ok && out->Ok_0 is Some ==> {
                let key = out->Ok_0->0;
                let glyph = exact_homogeneous_shape(coefficients@);
                let scale = clamped_scale(glyph,raw.view_int());
                &&& final(self).flat.model@ == old(self).flat.model@.insert(key,glyph)
                &&& final(self).flat.comparisons@ == old(self).flat.comparisons@.insert(key)
                &&& final(self).scales@[key].view_int() == if old(self).scales@.dom().contains(key) {
                    a_lcm(old(self).scales@[key].view_int(),scale)
                } else { scale }
                &&& final(self).scales@ == old(self).scales@.insert(key,final(self).scales@[key])
            },
            out is Ok && out->Ok_0 is None ==> final(self).scales@ == old(self).scales@,
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        let ghost prior = *self;
        let ghost glyph = exact_homogeneous_shape(coefficients@);
        match lia_flat_insert_coefficients(&mut self.flat,&coefficients,None)? {
            None => Ok(None),
            Some(key) => {
                let reduced = exact_shape_clamped_scale(&coefficients,raw);
                let value = match self.scales.get(&key) {
                    None => reduced,
                    Some(existing) => exact_shape_lcm(existing,&reduced),
                };
                self.rows.insert(key,coefficients);
                self.scales.insert(key,value);
                proof { Self::lemma_indexed_summary_update(prior,*self,key,glyph,true); }
                Ok(Some(key))
            },
        }
    }

    fn add_congruence(&mut self, coefficients: BTreeMap<usize,ExactInt>, modulus: usize)
        -> (out: Result<(),LiaCompileError>)
        requires old(self).wf(), modulus > 0, exact_shape_map_nonzero(coefficients@),
        ensures
            final(self).wf(),
            final(self).flat.footprint().cmp == old(self).flat.footprint().cmp,
            forall|id: usize| #[trigger] old(self).flat.model@.dom().contains(id) ==>
                final(self).flat.model@.dom().contains(id) && final(self).flat.model@[id] == old(self).flat.model@[id],
            out is Ok <==> bounded_shape(exact_homogeneous_shape(coefficients@)),
            out is Ok ==> final(self).flat.footprint() == shape_footprint_union(old(self).flat.footprint(),
                footprint_single(exact_homogeneous_shape(coefficients@),Some(modulus))),
            final(self).scales@ == old(self).scales@,
            final(self).forced@ == old(self).forced@ && final(self).branch@ == old(self).branch@,
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        let ghost prior = *self;
        let ghost glyph = exact_homogeneous_shape(coefficients@);
        if let Some(key) = lia_flat_insert_coefficients(&mut self.flat,&coefficients,Some(modulus))? {
            self.rows.insert(key,coefficients);
            proof { Self::lemma_indexed_summary_update(prior,*self,key,glyph,false); }
        }
        Ok(())
    }

    proof fn lemma_indexed_summary_update(prior: Self, updated: Self,key: usize,glyph: Shape, add_cmp: bool)
        requires
            prior.wf(),
            updated.flat.wf(),
            updated.flat.model@ == prior.flat.model@.insert(key,glyph),
            updated.flat.comparisons@ == if add_cmp { prior.flat.comparisons@.insert(key) } else { prior.flat.comparisons@ },
            updated.forced@ == prior.forced@,
            updated.rows@.dom() == prior.rows@.dom().insert(key),
            forall|k: usize| k != key ==> #[trigger] updated.rows@[k] == prior.rows@[k],
            exact_homogeneous_shape(updated.rows@[key]@) == glyph,
            exact_shape_map_nonzero(updated.rows@[key]@),
            add_cmp ==> updated.scales@.dom() == prior.scales@.dom().insert(key)
                && updated.scales@[key].view_int() > 0
                && forall|k: usize| k != key ==> #[trigger] updated.scales@[k] == prior.scales@[k],
            !add_cmp ==> updated.scales@ == prior.scales@,
        ensures updated.wf(),
    {
        let q = updated.flat.model@;
        assert forall|k: usize| #[trigger] updated.rows@.dom().contains(k) implies
            exact_homogeneous_shape(updated.rows@[k]@) == q[k]
                && exact_shape_map_nonzero(updated.rows@[k]@) by {
            if k != key {
                assert(prior.rows@.dom().contains(k));
            }
        };
        assert forall|k: usize| #[trigger] updated.scales@.dom().contains(k)
            implies updated.scales@[k].view_int() > 0 by {
            if !add_cmp || k != key { assert(prior.scales@.dom().contains(k)); }
        };
    }
}

spec fn cmp_scale_factor() -> spec_fn(ScaledShape) -> int {
    |p: ScaledShape| p.1
}

spec fn scaled_cmp_items(cmps: Set<ScaledShape>, a: Shape) -> Set<ScaledShape> {
    cmps.filter(|p: ScaledShape| p.0 == a)
}

spec fn cmp_scale_of(cmps: Set<ScaledShape>, a: Shape) -> int {
    shape_lcm_fold(scaled_cmp_items(cmps,a),cmp_scale_factor())
}

proof fn lemma_periods_shape_lcm_fold(s: Set<ScaledShape>)
    ensures periods(s) == shape_lcm_fold(s,|x: ScaledShape| x.1),
{
    let f = |x: ScaledShape| x.1;
    let a = |n: int,x: ScaledShape| a_lcm(n,x.1);
    let b = |n: int,x: ScaledShape| a_lcm(n,f(x));
    assert(a =~= b);
    assert(periods(s) == s.fold(1int,a));
    assert(shape_lcm_fold(s,f) == s.fold(1int,b));
}

spec fn positive_cmp_scales(cmps: Set<ScaledShape>) -> bool {
    forall|p: ScaledShape| #[trigger] cmps.contains(p) ==> p.1 > 0
}

spec fn indexed_comparison_scales(s: IndexedShapeSummary, cmps: Set<ScaledShape>) -> bool {
    &&& positive_cmp_scales(cmps)
    &&& s.flat.footprint().cmp == cmps.map(|p: ScaledShape| p.0)
    &&& forall|key: usize| #[trigger] s.scales@.dom().contains(key)
        ==> s.scales@[key].view_int() == cmp_scale_of(cmps,s.flat.model@[key])
}

proof fn lemma_positive_set_lcm_union<X>(s: Set<X>, t: Set<X>, factor: spec_fn(X) -> int)
    requires
        forall|x: X| #[trigger] s.contains(x) ==> factor(x) > 0,
        forall|x: X| #[trigger] t.contains(x) ==> factor(x) > 0,
    ensures shape_lcm_fold(s.union(t),factor) == a_lcm(shape_lcm_fold(s,factor),shape_lcm_fold(t,factor)),
{
    broadcast use vstd::set::group_set_lemmas;
    let u = s.union(t);
    let r = shape_lcm_fold(u,factor);
    let l = shape_lcm_fold(s,factor);
    let m = shape_lcm_fold(t,factor);
    let j = a_lcm(l,m);
    assert forall|x: X| #[trigger] u.contains(x) implies factor(x) > 0 by {
        assert(s.contains(x) || t.contains(x));
    };
    lemma_positive_set_lcm(u,factor,r);
    lemma_positive_set_lcm(u,factor,j);
    lemma_positive_set_lcm(s,factor,r);
    lemma_positive_set_lcm(t,factor,r);
    lemma_positive_set_lcm(s,factor,j);
    lemma_positive_set_lcm(t,factor,j);
    lemma_positive_shape_lcm_divides(l,m,j);
    lemma_positive_shape_lcm_divides(l,m,r);
    vstd::arithmetic::div_mod::lemma_mod_self_0(r);
    lemma_shape_divides(r,r);
    assert forall|x: X| #[trigger] s.contains(x) implies shape_divides(factor(x),r) by {
        assert(u.contains(x));
    };
    assert forall|x: X| #[trigger] t.contains(x) implies shape_divides(factor(x),r) by {
        assert(u.contains(x));
    };
    assert forall|x: X| #[trigger] u.contains(x) implies shape_divides(factor(x),j) by {
        if s.contains(x) {} else { assert(t.contains(x)); }
    };
    lemma_shape_divides_le(r,j);
    lemma_shape_divides_le(j,r);
}

proof fn lemma_positive_singleton_lcm<X>(item:X,factor:spec_fn(X)->int)
    requires factor(item)>0,
    ensures shape_lcm_fold(set![item],factor) == factor(item),
{
    let s = set![item];
    let out = shape_lcm_fold(s,factor);
    let v = factor(item);
    assert forall|x:X| #[trigger] s.contains(x) implies factor(x)>0 by { assert(x == item); }
    lemma_positive_set_lcm(s,factor,out);
    lemma_positive_set_lcm(s,factor,v);
    vstd::arithmetic::div_mod::lemma_mod_self_0(v);
    vstd::arithmetic::div_mod::lemma_mod_self_0(out);
    lemma_shape_divides(v,v);
    lemma_shape_divides(out,out);
    assert forall|x:X| #[trigger] s.contains(x) implies shape_divides(factor(x),v) by {
        assert(x == item);
    };
    lemma_shape_divides_le(out,v);
    assert(s.contains(item));
    assert(shape_divides(factor(item),out));
    lemma_shape_divides_le(v,out);
}

proof fn lemma_cmp_scale_insert(cmps: Set<ScaledShape>, a: Shape, k: int, b: Shape)
    requires positive_cmp_scales(cmps), k > 0,
    ensures cmp_scale_of(cmps.insert((a,k)),b) ==
        if a == b { a_lcm(cmp_scale_of(cmps,b),k) } else { cmp_scale_of(cmps,b) },
{
    broadcast use vstd::set::group_set_lemmas;
    let factor = cmp_scale_factor();
    let q = scaled_cmp_items(cmps,b);
    let r = scaled_cmp_items(cmps.insert((a,k)),b);
    if b == a {
        let added = set![(a,k)];
        assert(r =~= q.union(added));
        assert forall|x: ScaledShape| #[trigger] q.contains(x) implies factor(x)>0 by {
            assert(cmps.contains(x));
        };
        assert forall|x: ScaledShape| #[trigger] added.contains(x) implies factor(x)>0 by {
            assert(x == (a,k));
        };
        lemma_positive_set_lcm_union(q,added,factor);
        lemma_positive_singleton_lcm((a,k),factor);
        assert(cmp_scale_of(cmps.insert((a,k)),b) == shape_lcm_fold(r,factor));
        assert(cmp_scale_of(cmps,b) == shape_lcm_fold(q,factor));
    } else {
        assert(r =~= q);
    }
}

proof fn lemma_cmp_scale_insert_first(c: Set<ScaledShape>, a: Shape,k: int)
    requires positive_cmp_scales(c), k>0,
        !c.map(|p: ScaledShape| p.0).contains(a),
    ensures cmp_scale_of(c.insert((a,k)),a) == k,
{
    let q = scaled_cmp_items(c.insert((a,k)),a);
    let s = set![(a,k)];
    assert forall|x: ScaledShape| #[trigger] q.contains(x) == s.contains(x) by {
        if q.contains(x) && x != (a,k) {
            assert(c.contains(x));
            assert(c.map(|p: ScaledShape| p.0).contains(a));
        }
    };
    assert(q =~= s);
    let factor = |p:ScaledShape| p.1;
    lemma_positive_singleton_lcm((a,k),factor);
    assert(cmp_scale_of(c.insert((a,k)),a) == shape_lcm_fold(q,factor));
}

proof fn lemma_shape_divides_absolute(n: int,a: int)
    ensures shape_divides(n,a_abs(a)) == shape_divides(n,a),
{
    if a < 0 {
        if shape_divides(n,a) {
            let q = choose|q: int| #[trigger] (n*q) == a;
            assert(n*(-q) == -a) by (nonlinear_arith) requires n*q == a;
        }
        if shape_divides(n,-a) {
            let q = choose|q: int| #[trigger] (n*q) == -a;
            assert(n*(-q) == a) by (nonlinear_arith) requires n*q == -a;
        }
    }
}

spec fn shape_clamp_on_keys(s: Shape, ks: Set<int>, raw: int) -> int {
    ks.fold(raw,|acc: int,k:int| a_gcd(acc,s[k]))
}

#[verifier::spinoff_prover]
proof fn lemma_shape_clamp_divides(s: Shape, ks: Set<int>, init: int, n: int)
    requires ks.subset_of(s.dom()), init > 0,
    ensures
        shape_clamp_on_keys(s,ks,init) > 0,
        shape_divides(shape_clamp_on_keys(s,ks,init),init),
        forall|k: int| #[trigger] ks.contains(k)
            ==> shape_divides(shape_clamp_on_keys(s,ks,init),s[k]),
        n > 0 ==> shape_divides(n,shape_clamp_on_keys(s,ks,init)) ==
            (shape_divides(n,init) && forall|k: int| #[trigger] ks.contains(k) ==> shape_divides(n,s[k])),
    decreases ks.len(),
{
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert, is_fun_commutative};
    let op = |n: int, k: int| a_gcd(n,s[k]);
    assert forall|acc: int,u: int,v: int| #[trigger] op(op(acc,u),v) == op(op(acc,v),u) by {
        lemma_shape_gcd_permute(acc,s[u],s[v]);
    };
    assert(is_fun_commutative(op));
    if ks.len() == 0 {
        assert(ks.to_iset() =~= vstd::iset::ISet::<int>::empty());
        lemma_fold_empty(init,op);
        vstd::arithmetic::div_mod::lemma_mod_self_0(init);
        lemma_shape_divides(init,init);
    } else {
        let k = ks.choose();
        assert(ks.contains(k));
        let tail = ks.remove(k);
        assert(tail.subset_of(s.dom()));
        assert(tail.to_iset().insert(k) =~= ks.to_iset());
        let next = a_gcd(init,s[k]);
        let coeff = a_abs(s[k]);
        lemma_shape_gcd_sign(init,s[k]);
        lemma_shape_nonnegative_gcd_divides(init,coeff,n);
        lemma_shape_divides_absolute(n,s[k]);
        assert(next > 0);
        lemma_shape_clamp_divides(s,tail,next,n);
        lemma_fold_insert(tail.to_iset(),init,op,k);
        lemma_shape_set_fold_seed(tail,op,init,k);
        let value = shape_clamp_on_keys(s,ks,init);
        assert(value == shape_clamp_on_keys(s,tail,next));
        lemma_shape_divides_trans(value,next,init);
        lemma_shape_divides_trans(value,next,coeff);
        lemma_shape_divides_absolute(value,s[k]);
        assert forall|x: int| #[trigger] ks.contains(x)
            implies shape_divides(value,s[x]) by {
            if x != k { assert(tail.contains(x)); }
        };
        if n > 0 && shape_divides(n,value) {
            assert forall|x: int| #[trigger] ks.contains(x) implies shape_divides(n,s[x]) by {
                if x != k { assert(tail.contains(x)); }
            };
        }
        if n > 0 && shape_divides(n,init)
            && (forall|x: int| #[trigger] ks.contains(x) ==> shape_divides(n,s[x])) {
            assert forall|x: int| #[trigger] tail.contains(x) implies shape_divides(n,s[x]) by {
                assert(ks.contains(x));
            };
            assert(shape_divides(n,s[k]));
            assert(shape_divides(n,next));
            assert(shape_divides(n,value));
        }
    }
}

proof fn lemma_clamped_scale_valid(s: Shape, raw: int)
    requires raw>=0,
    ensures
        clamped_scale(s,raw)>0,
        forall|k: int| #[trigger] s.dom().contains(k) ==> shape_divides(clamped_scale(s,raw),s[k]),
{
    if raw == 0 {
        assert forall|k: int| #[trigger] s.dom().contains(k) implies shape_divides(1,s[k]) by {
            assert(1*s[k] == s[k]);
            assert(exists|q: int| #[trigger] (1int*q)==s[k]);
        };
    } else {
        lemma_shape_clamp_divides(s,s.dom(),raw,1);
        assert(clamped_scale(s,raw) == shape_clamp_on_keys(s,s.dom(),raw));
    }
}

proof fn lemma_clamped_scale_preserves_valid(s: Shape,k: int)
    requires k>0,
        forall|i: int| #[trigger] s.dom().contains(i) ==> shape_divides(k,s[i]),
    ensures clamped_scale(s,k) == k,
{
    assert(k > 0);
    lemma_shape_clamp_divides(s,s.dom(),k,k);
    let value = clamped_scale(s,k);
    assert(value == shape_clamp_on_keys(s,s.dom(),k));
    vstd::arithmetic::div_mod::lemma_mod_self_0(k);
    lemma_shape_divides(k,k);
    assert forall|i: int| #[trigger] s.dom().contains(i) implies shape_divides(k,s[i]) by {};
    assert(shape_divides(k,value));
    lemma_shape_divides_le(k,value);
    lemma_shape_divides_le(value,k);
}

proof fn lemma_exact_shape_tail(
    from: Map<usize,ExactInt>, into: Map<usize,ExactInt>,
)
    requires
        exact_shape_map_nonzero(from), exact_shape_map_nonzero(into),
        forall|v: usize| #[trigger] int_native_coeffs(into,v) == if v < usize::MAX {
            int_native_coeffs(from,(v as int+1) as usize)
        } else { 0 },
    ensures exact_homogeneous_shape(into) == tail_shape(exact_homogeneous_shape(from)),
{
    broadcast use vstd::set::group_set_lemmas;
    let before = exact_homogeneous_shape(from);
    let after = tail_shape(before);
    let positive = before.dom().filter(|v: int| v > 0);
    assert forall|k: int| #[trigger] after.dom().contains(k)
        implies 0 <= k < usize::MAX && after[k] != 0 by {
        let v = choose|v: int| #[trigger] positive.contains(v) && k == v-1;
        assert(before.dom().contains(v));
        let w = choose|w: usize| #[trigger] from.dom().contains(w) && v == w as int;
        assert(0 <= k < usize::MAX);
        assert(from[w].view_int() != 0);
        assert(after[k] == before[v] && before[v] == from[w].view_int());
    };
    assert forall|v: usize| #[trigger] int_native_coeffs(into,v) == coeff(after,v as int) by {
        if v < usize::MAX {
            let w = (v as int+1) as usize;
            if from.dom().contains(w) {
                assert(before.dom().contains(w as int));
                assert(positive.contains(w as int));
                assert(after.dom().contains(v as int));
                assert(after[v as int] == from[w].view_int());
            } else {
                if after.dom().contains(v as int) {
                    let k = choose|k: int| #[trigger] positive.contains(k) && k-1 == v as int;
                    assert(before.dom().contains(k));
                    let j = choose|j: usize| #[trigger] from.dom().contains(j) && j as int == k;
                    assert(j == w);
                    assert(false);
                }
            }
        }
    };
    lemma_exact_shape_map_eq(into,after);
}

#[verifier::spinoff_prover]
fn exact_shape_shift(xs: &BTreeMap<usize,ExactInt>) -> (out: BTreeMap<usize,ExactInt>)
    requires exact_shape_map_nonzero(xs@),
    ensures exact_shape_map_nonzero(out@),
        exact_homogeneous_shape(out@) == tail_shape(exact_homogeneous_shape(xs@)),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let mut out = BTreeMap::new();
    let mut keys = xs.keys();
    let ghost source = keys.remaining().unref().to_set();
    loop
        invariant
            source == xs@.dom(),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(source),
            exact_shape_map_nonzero(out@), exact_shape_map_nonzero(xs@),
            forall|v: usize| #[trigger] int_native_coeffs(out@,v) == if v < usize::MAX
                && !keys.remaining().unref().to_set().contains((v as int+1) as usize) {
                int_native_coeffs(xs@,(v as int+1) as usize)
            } else { 0 },
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prev_out = out@;
        let Some(k) = keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(prior.unref().to_set() =~= Set::<usize>::empty());
                lemma_exact_shape_tail(xs@,out@);
            }
            return out;
        };
        let ghost tail = keys.remaining().unref();
        proof {
            let head = seq![*k];
            assert(prior.unref() =~= head + tail);
            vstd::seq_lib::seq_to_set_distributes_over_add(head,tail);
            head.to_set_ensures();
            assert forall|i: usize| #[trigger] head.to_set().contains(i) == (i == *k) by {
                assert(head.to_set().contains(i) == head.contains(i));
                vstd::seq_lib::lemma_seq_contains(head,i);
                if head.contains(i) {
                    let j = choose|j: int| 0 <= j < head.len() && #[trigger] head[j] == i;
                    assert(j == 0 && head[j] == *k);
                }
                if i == *k {
                    assert(head[0] == i);
                    assert(head.contains(i));
                }
            };
            assert(head.to_set() =~= set![*k]);
            assert(prior.unref().to_set() =~= tail.to_set().insert(*k));
            tail.to_set_ensures();
            assert(!tail.to_set().contains(*k)) by {
                if tail.contains(*k) {
                    let i = choose|i: int| 0 <= i < tail.len() && #[trigger] tail[i] == *k;
                    assert(prior[i+1] == prior[0]);
                    assert(false);
                }
            };
            assert(tail.to_set().subset_of(source));
            assert(xs@.dom().contains(*k));
        }
        if *k > 0 {
            let c = xs.get(k).unwrap();
            let copy = c.clone_int();
            assert(c.view_int() != 0);
            out.insert(*k-1,copy);
            proof {
                assert forall|v: usize| #[trigger] out@.contains_key(v) implies out@[v].view_int() != 0 by {
                    if v != *k-1 {
                        assert(prev_out.contains_key(v) && out@[v] == prev_out[v]);
                    }
                };
            }
        }
        proof {
            assert forall|v: usize| #[trigger] int_native_coeffs(out@,v) ==
                if v < usize::MAX && !tail.to_set().contains((v as int+1) as usize) {
                    int_native_coeffs(xs@,(v as int+1) as usize)
                } else { 0 } by {
                let w = if v < usize::MAX { (v as int+1) as usize } else { 0 };
                if v < usize::MAX && w == *k {
                    assert(*k > 0);
                } else {
                    assert(int_native_coeffs(out@,v) == int_native_coeffs(prev_out,v));
                    if v < usize::MAX {
                        assert(tail.to_set().contains(w) == prior.unref().to_set().contains(w));
                    }
                }
            };
        }
    }
}

spec fn admitted_cmp_insert(cmps: Set<ScaledShape>, a: Shape, raw: int) -> Set<ScaledShape> {
    if a.len() == 0 { cmps } else { cmps.insert((a,clamped_scale(a,raw))) }
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_comparison_insert(
    old: IndexedShapeSummary, new: IndexedShapeSummary, source: Set<ScaledShape>,
    key: usize, glyph: Shape, raw: int,
)
    requires
        old.wf(), new.wf(), indexed_comparison_scales(old,source),
        new.flat.footprint() == shape_footprint_union(old.flat.footprint(),footprint_single(glyph,None)),
        glyph.len() > 0, raw >= 0,
        new.flat.model@ == old.flat.model@.insert(key,glyph),
        new.flat.comparisons@ == old.flat.comparisons@.insert(key),
        forall|j: usize| #[trigger] old.flat.model@.dom().contains(j)
            ==> new.flat.model@[j] == old.flat.model@[j],
        new.scales@ == old.scales@.insert(key,new.scales@[key]),
        new.scales@[key].view_int() == if old.scales@.dom().contains(key) {
            a_lcm(old.scales@[key].view_int(),clamped_scale(glyph,raw))
        } else { clamped_scale(glyph,raw) },
    ensures indexed_comparison_scales(new,admitted_cmp_insert(source,glyph,raw)),
{
    broadcast use vstd::set::group_set_lemmas;
    let reduced = clamped_scale(glyph,raw);
    lemma_clamped_scale_valid(glyph,raw);
    let next = admitted_cmp_insert(source,glyph,raw);
    assert(next == source.insert((glyph,reduced)));
    assert forall|x: ScaledShape| #[trigger] next.contains(x) implies x.1 > 0 by {
        if x != (glyph,reduced) {
            assert(source.contains(x));
        }
    };
    let pick = |p: ScaledShape| p.0;
    source.lemma_set_map_insert_commute((glyph,reduced),pick);
    assert(new.flat.footprint().cmp =~= next.map(pick));
    assert(new.flat.model@.dom().contains(key));
    assert(new.flat.model@[key] == glyph);
    assert forall|j: usize| #[trigger] new.scales@.dom().contains(j)
        implies new.scales@[j].view_int() == cmp_scale_of(next,new.flat.model@[j]) by {
        if j != key {
            assert(old.scales@.dom().contains(j));
            assert(old.flat.model@.dom().contains(j));
            let g = new.flat.model@[j];
            if g == glyph {
                lemma_flat_shape_no_alias(new.flat,key,j);
            }
            lemma_cmp_scale_insert(source,glyph,reduced,g);
            assert(old.scales@[j].view_int() == cmp_scale_of(source,old.flat.model@[j]));
        } else if old.scales@.dom().contains(key) {
            assert(old.flat.model@.dom().contains(key));
            assert(old.flat.model@[key] == glyph);
            lemma_cmp_scale_insert(source,glyph,reduced,glyph);
        } else {
            if source.map(pick).contains(glyph) {
                let j = choose|j: usize| #[trigger] old.flat.comparisons@.contains(j)
                    && old.flat.model@[j] == glyph;
                assert(old.flat.model@.dom().contains(j));
                assert(new.flat.model@.dom().contains(j));
                lemma_flat_shape_no_alias(new.flat,key,j);
                assert(old.scales@.dom().contains(key));
                assert(false);
            }
            lemma_cmp_scale_insert_first(source,glyph,reduced);
        }
    };
}

#[verifier::spinoff_prover]
fn lia_indexed_cmp_insert(
    state: &mut IndexedShapeSummary,
    coeff: BTreeMap<usize,ExactInt>,
    raw: &ExactInt,
    Ghost(before_cmp): Ghost<Set<ScaledShape>>,
) -> (out: Result<Option<usize>,LiaCompileError>)
    requires old(state).wf(), exact_shape_map_nonzero(coeff@), raw.view_int() >= 0,
        indexed_comparison_scales(*old(state),before_cmp),
    ensures final(state).wf(),
        final(state).flat.footprint().mods == old(state).flat.footprint().mods,
        final(state).forced@ == old(state).forced@,
        final(state).branch@ == old(state).branch@,
        forall|id: usize| #[trigger] old(state).flat.model@.dom().contains(id) ==>
            final(state).flat.model@.dom().contains(id) && final(state).flat.model@[id] == old(state).flat.model@[id],
        out is Ok && out->Ok_0 is Some ==> final(state).flat.comparisons@.contains(out->Ok_0->0)
            && final(state).flat.model@[out->Ok_0->0] == exact_homogeneous_shape(coeff@),
        out is Ok && out->Ok_0 is None ==> exact_homogeneous_shape(coeff@).len() == 0,
        out is Ok <==> bounded_shape(exact_homogeneous_shape(coeff@)),
        out is Ok ==> indexed_comparison_scales(*final(state),
            admitted_cmp_insert(before_cmp,exact_homogeneous_shape(coeff@),raw.view_int())),
{
    let ghost prev = *state;
    let ghost shape = exact_homogeneous_shape(coeff@);
    let out = state.add_comparison(coeff,raw);
    proof {
        if out is Ok && out->Ok_0 is Some {
            lemma_indexed_comparison_insert(prev,*state,before_cmp,out->Ok_0->0,shape,raw.view_int());
        }
    }
    out
}

spec fn cmp_scales_divide_rows(cmps: Set<ScaledShape>) -> bool {
    forall|p: ScaledShape| #[trigger] cmps.contains(p) ==> p.1 > 0
        && forall|i: int| #[trigger] p.0.dom().contains(i) ==> shape_divides(p.1,p.0[i])
}

spec fn comparison_scales_agree(a: Set<ScaledShape>, b: Set<ScaledShape>) -> bool {
    &&& a.map(|p: ScaledShape| p.0) == b.map(|p: ScaledShape| p.0)
    &&& forall|shape: Shape| #[trigger] cmp_scale_of(a,shape) == cmp_scale_of(b,shape)
}

proof fn lemma_cmp_scale_union(a: Set<ScaledShape>,b: Set<ScaledShape>,s: Shape)
    requires positive_cmp_scales(a), positive_cmp_scales(b),
    ensures cmp_scale_of(a.union(b),s) == a_lcm(cmp_scale_of(a,s),cmp_scale_of(b,s)),
{
    broadcast use vstd::set::group_set_lemmas;
    let x = scaled_cmp_items(a,s);
    let y = scaled_cmp_items(b,s);
    let g = scaled_cmp_items(a.union(b),s);
    assert(g =~= x.union(y));
    let f = cmp_scale_factor();
    assert forall|i:ScaledShape| #[trigger] x.contains(i) implies f(i)>0 by { assert(a.contains(i)); }
    assert forall|i:ScaledShape| #[trigger] y.contains(i) implies f(i)>0 by { assert(b.contains(i)); }
    lemma_positive_set_lcm_union(x,y,f);
}

proof fn lemma_cmp_scale_divides_glyph(cmps: Set<ScaledShape>, s: Shape)
    requires cmp_scales_divide_rows(cmps),
    ensures cmp_scale_of(cmps,s)>0,
        forall|i:int| #[trigger] s.dom().contains(i) ==> shape_divides(cmp_scale_of(cmps,s),s[i]),
{
    broadcast use vstd::set::group_set_lemmas;
    let group = scaled_cmp_items(cmps,s);
    let f = cmp_scale_factor();
    assert forall|p: ScaledShape| #[trigger] group.contains(p) implies f(p) > 0 by {
        assert(cmps.contains(p));
    };
    lemma_positive_set_lcm(group,f,1);
    assert forall|i: int| #[trigger] s.dom().contains(i)
        implies shape_divides(cmp_scale_of(cmps,s),s[i]) by {
        lemma_positive_set_lcm(group,f,s[i]);
        assert forall|p: ScaledShape| #[trigger] group.contains(p)
            implies shape_divides(f(p),s[i]) by {
            assert(cmps.contains(p) && p.0 == s);
        };
    };
}

#[verifier::spinoff_prover]
proof fn lemma_cmp_group_aggregate(prior: Set<ScaledShape>, src: Set<ScaledShape>, s: Shape)
    requires
        positive_cmp_scales(prior), cmp_scales_divide_rows(src),
        s.len() > 0, scaled_cmp_items(src,s).len() > 0,
    ensures comparison_scales_agree(
        admitted_cmp_insert(prior,s,cmp_scale_of(src,s)), prior.union(scaled_cmp_items(src,s))),
{
    broadcast use vstd::set::group_set_lemmas;
    let g = scaled_cmp_items(src,s);
    let k = cmp_scale_of(src,s);
    let next = admitted_cmp_insert(prior,s,k);
    let union = prior.union(g);
    let proj = |p: ScaledShape| p.0;
    lemma_cmp_scale_divides_glyph(src,s);
    lemma_clamped_scale_preserves_valid(s,k);
    assert(next == prior.insert((s,k)));
    let item = g.choose();
    assert(g.contains(item));
    assert(g.map(proj) =~= set![s]);
    prior.lemma_set_map_insert_commute((s,k),proj);
    prior.lemma_map_union_commute(g,proj);
    assert(next.map(proj) == union.map(proj));
    assert forall|x: ScaledShape| #[trigger] g.contains(x) implies x.1 > 0 by {
        assert(src.contains(x));
    };
    assert forall|a: Shape| #[trigger] cmp_scale_of(next,a) == cmp_scale_of(union,a) by {
        lemma_cmp_scale_insert(prior,s,k,a);
        if a == s {
            assert(scaled_cmp_items(g,a) =~= g);
            assert(cmp_scale_of(g,a) == k);
            lemma_cmp_scale_union(prior,g,a);
        } else {
            assert(scaled_cmp_items(union,a) =~= scaled_cmp_items(prior,a));
        }
    };
}

proof fn lemma_indexed_compare_retarget(s: IndexedShapeSummary,a: Set<ScaledShape>,b: Set<ScaledShape>)
    requires s.wf(), indexed_comparison_scales(s,a), positive_cmp_scales(b),
        comparison_scales_agree(a,b),
    ensures indexed_comparison_scales(s,b),
{
    assert forall|k: usize| #[trigger] s.scales@.dom().contains(k)
        implies s.scales@[k].view_int() == cmp_scale_of(b,s.flat.model@[k]) by {
        assert(s.scales@[k].view_int() == cmp_scale_of(a,s.flat.model@[k]));
    };
}

#[verifier::spinoff_prover]
proof fn lemma_shape_union_member(xs: Set<ScaledShape>, v: int)
    ensures shape_union(xs).contains(v)
        == (exists|x: ScaledShape| #[trigger] xs.contains(x) && x.0.dom().contains(v)),
    decreases xs.len(),
{
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert, is_fun_commutative};
    let op = |ks: Set<int>, x: ScaledShape| ks.union(x.0.dom());
    assert forall|acc: Set<int>,a: ScaledShape,b: ScaledShape|
        #[trigger] op(op(acc,a),b) == op(op(acc,b),a) by {
        assert(op(op(acc,a),b) =~= op(op(acc,b),a));
    };
    assert(is_fun_commutative(op));
    if xs.len() == 0 {
        assert(xs =~= Set::<ScaledShape>::empty());
        assert(xs.to_iset() =~= vstd::iset::ISet::<ScaledShape>::empty());
        lemma_fold_empty(Set::<int>::empty(),op);
    } else {
        let x = xs.choose();
        assert(xs.contains(x));
        let tail = xs.remove(x);
        assert(tail.to_iset().insert(x) =~= xs.to_iset());
        lemma_shape_union_member(tail,v);
        lemma_fold_insert(tail.to_iset(),Set::<int>::empty(),op,x);
        assert(shape_union(xs) == shape_union(tail).union(x.0.dom()));
        if shape_union(xs).contains(v) {
            if x.0.dom().contains(v) {
                assert(exists|w: ScaledShape| #[trigger] xs.contains(w) && w.0.dom().contains(v));
            } else {
                let w = choose|w: ScaledShape| #[trigger] tail.contains(w) && w.0.dom().contains(v);
                assert(xs.contains(w));
            }
        }
        if exists|w: ScaledShape| #[trigger] xs.contains(w) && w.0.dom().contains(v) {
            let w = choose|w: ScaledShape| #[trigger] xs.contains(w) && w.0.dom().contains(v);
            if w != x { assert(tail.contains(w)); }
        }
    }
}

#[verifier::spinoff_prover]
fn lia_union_usize_set(out: &mut BTreeSet<usize>, src: &BTreeSet<usize>)
    ensures final(out)@ == old(out)@.union(src@),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost initial = out@;
    let mut keys = src.iter();
    proof { assert((src@).difference(keys.remaining().unref().to_set()) =~= Set::<usize>::empty()); }
    loop
        invariant
            initial == old(out)@,
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src@),
            out@ == initial.union((src@).difference(keys.remaining().unref().to_set())),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prior_ids = prior.unref().to_set();
        let Some(k) = keys.next() else {
            assert(prior.unref() =~= Seq::<usize>::empty());
            assert(prior_ids =~= Set::<usize>::empty());
            assert((src@).difference(prior_ids) =~= src@);
            return;
        };
        out.insert(*k);
        proof {
            let rem = keys.remaining();
            let todo = rem.unref().to_set();
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*k);
            assert(todo.subset_of(prior_ids));
            assert(out@ =~= initial.union((src@).difference(todo)));
        }
    }
}

#[verifier::spinoff_prover]
fn lia_union_shape_vars(out: &mut BTreeSet<usize>, src: &BTreeMap<usize,ExactInt>)
    ensures final(out)@ == old(out)@.union(src@.dom()),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost initial = out@;
    let mut keys = src.keys();
    proof { assert((src@.dom()).difference(keys.remaining().unref().to_set()) =~= Set::<usize>::empty()); }
    loop
        invariant
            initial == old(out)@,
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src@.dom()),
            out@ == initial.union((src@.dom()).difference(keys.remaining().unref().to_set())),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prior_ids = prior.unref().to_set();
        let Some(k) = keys.next() else {
            assert(prior.unref() =~= Seq::<usize>::empty());
            assert(prior_ids =~= Set::<usize>::empty());
            assert((src@.dom()).difference(prior_ids) =~= src@.dom());
            return;
        };
        out.insert(*k);
        proof {
            let rem = keys.remaining();
            let todo = rem.unref().to_set();
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*k);
            assert(todo.subset_of(prior_ids));
            assert(out@ =~= initial.union((src@.dom()).difference(todo)));
        }
    }
}

impl IndexedShapeSummary {
    spec fn forced_shapes(self) -> Set<Shape> {
        self.forced@.map(|id: usize| self.flat.model@[id])
    }

    spec fn branch_indices(self) -> Set<int> {
        self.branch@.map(|index: usize| index as int)
    }

    spec fn realizes(self, summary: Admission) -> bool {
        &&& self.wf()
        &&& summary.ok
        &&& indexed_comparison_scales(self, summary.cmps)
        &&& cmp_scales_divide_rows(summary.cmps)
        &&& self.flat.footprint().mods == summary.mods
        &&& self.forced_shapes() == summary.forced
        &&& self.branch_indices() == summary.branch
    }
}

proof fn lemma_indexed_summary_empty(out: IndexedShapeSummary)
    requires out.wf(), out.flat.footprint() == shape_footprint_empty(),
        out.flat.comparisons@ == Set::<usize>::empty(),
        out.forced@ == Set::<usize>::empty(), out.branch@ == Set::<usize>::empty(),
    ensures out.realizes(no_shapes(true)),
{
    broadcast use vstd::set::group_set_lemmas;
    assert(out.flat.footprint().cmp =~= Set::<Shape>::empty());
    assert(out.forced_shapes() =~= Set::<Shape>::empty());
    assert(out.branch_indices() =~= Set::<int>::empty());
    assert(no_shapes(true).cmps =~= Set::<ScaledShape>::empty());
    assert(no_shapes(true).mods =~= Set::<ScaledShape>::empty());
    assert(no_shapes(true).forced =~= Set::<Shape>::empty());
    assert(no_shapes(true).branch =~= Set::<int>::empty());
    assert(no_shapes(true).cmps.map(|p: ScaledShape| p.0) =~= Set::<Shape>::empty());
    assert(no_shapes(true).ok);
}

#[verifier::spinoff_prover]
fn clone_exact_shape(xs: &BTreeMap<usize,ExactInt>) -> (out: BTreeMap<usize,ExactInt>)
    ensures out@ == xs@,
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let mut out = BTreeMap::new();
    let mut keys = xs.keys();
    let ghost source = keys.remaining().unref().to_set();
    loop
        invariant
            source == xs@.dom(),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(source),
            out@ == xs@.restrict(source.difference(keys.remaining().unref().to_set())),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prev_out = out@;
        let Some(k) = keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(prior.unref().to_set() =~= Set::<usize>::empty());
                assert(out@ =~= xs@);
            }
            return out;
        };
        let ghost tail = keys.remaining().unref();
        proof {
            let head = seq![*k];
            assert(prior.unref() =~= head + tail);
            vstd::seq_lib::seq_to_set_distributes_over_add(head,tail);
            head.to_set_ensures();
            assert forall|i: usize| #[trigger] head.to_set().contains(i) == (i == *k) by {
                assert(head.to_set().contains(i) == head.contains(i));
                vstd::seq_lib::lemma_seq_contains(head,i);
                if head.contains(i) {
                    let j = choose|j: int| 0 <= j < head.len() && #[trigger] head[j] == i;
                    assert(j == 0 && head[j] == *k);
                }
                if i == *k {
                    assert(head[0] == i);
                    assert(head.contains(i));
                }
            };
            assert(head.to_set() =~= set![*k]);
            assert(prior.unref().to_set() =~= tail.to_set().insert(*k));
            tail.to_set_ensures();
            assert(!tail.to_set().contains(*k)) by {
                if tail.contains(*k) {
                    let i = choose|i: int| 0 <= i < tail.len() && #[trigger] tail[i] == *k;
                    assert(prior[i+1] == prior[0]);
                    assert(false);
                }
            };
            assert(tail.to_set().subset_of(source));
            assert(xs@.dom().contains(*k));
        }
        let c = xs.get(k).unwrap().clone_int();
        out.insert(*k,c);
        proof {
            assert(out@ =~= xs@.restrict(source.difference(tail.to_set())));
        }
    }
}

#[derive(Clone, Copy)]
enum SummaryTransfer {
    Merge,
    Shift,
    ShiftIndependent,
}

spec fn transfer_shape(out: SummaryTransfer, shape: Shape) -> Option<Shape> {
    match out {
        SummaryTransfer::Merge => Some(shape),
        SummaryTransfer::Shift => if tail_shape(shape).len() == 0 { None } else { Some(tail_shape(shape)) },
        SummaryTransfer::ShiftIndependent =>
            if coeff(shape, 0) != 0 || tail_shape(shape).len() == 0 { None }
            else { Some(tail_shape(shape)) },
    }
}

spec fn transfer_scaled(out: SummaryTransfer, items: Set<ScaledShape>) -> Set<ScaledShape> {
    items.filter(|x: ScaledShape| transfer_shape(out,x.0).is_some())
        .map(|x: ScaledShape| (transfer_shape(out,x.0).unwrap(),x.1))
}

spec fn transfer_forced(out: SummaryTransfer, items: Set<Shape>) -> Set<Shape> {
    items.filter(|x: Shape| transfer_shape(out,x).is_some())
        .map(|x: Shape| transfer_shape(out,x).unwrap())
}

spec fn summary_cmp_subset(src: Set<ScaledShape>, glyphs: Set<Shape>) -> Set<ScaledShape> {
    src.filter(|x: ScaledShape| glyphs.contains(x.0))
}

proof fn lemma_index_ids_head<K>(prior: Seq<&K>, tail: Seq<&K>, key: K)
    requires prior.no_duplicates(), prior.len() > 0, *prior[0] == key,
        tail =~= prior.drop_first(),
    ensures prior.unref().to_set() == tail.unref().to_set().insert(key),
        !tail.unref().to_set().contains(key),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::set::group_set_lemmas;
    let a = prior.unref();
    let b = tail.unref();
    assert(a =~= seq![key] + b);
    vstd::seq_lib::seq_to_set_distributes_over_add(seq![key], b);
    assert(seq![key].to_set() =~= set![key]);
    assert(a.to_set() =~= b.to_set().insert(key));
    assert(!b.to_set().contains(key)) by {
        if b.to_set().contains(key) {
            b.to_set_ensures();
            let j = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == key;
            assert(*prior[j+1] == *prior[0]);
            assert(prior[j+1] == prior[0]);
        }
    };
}

proof fn lemma_transfer_scaled_union(out: SummaryTransfer, a: Set<ScaledShape>, b: Set<ScaledShape>)
    ensures transfer_scaled(out,a.union(b)) == transfer_scaled(out,a).union(transfer_scaled(out,b)),
{
    broadcast use vstd::set::group_set_lemmas;
    let keep = |x: ScaledShape| transfer_shape(out,x.0).is_some();
    let f = |x: ScaledShape| (transfer_shape(out,x.0).unwrap(),x.1);
    assert(a.union(b).filter(keep) =~= a.filter(keep).union(b.filter(keep)));
    a.filter(keep).lemma_map_union_commute(b.filter(keep),f);
}

#[verifier::spinoff_prover]
proof fn lemma_transfer_cmp_group(
    mode: SummaryTransfer, source: Set<ScaledShape>, row: Shape, into: Shape,
    prior: Set<ScaledShape>,
)
    requires
        row.len() > 0,
        bounded_shape(row),
        transfer_shape(mode,row) == Some(into),
        cmp_scales_divide_rows(source), scaled_cmp_items(source,row).len() > 0,
        positive_cmp_scales(prior),
    ensures
        into.len()>0 && bounded_shape(into),
        comparison_scales_agree(admitted_cmp_insert(prior,into,cmp_scale_of(source,row)),
            prior.union(transfer_scaled(mode,scaled_cmp_items(source,row)))),
        positive_cmp_scales(prior.union(transfer_scaled(mode,scaled_cmp_items(source,row)))),
{
    broadcast use vstd::set::group_set_lemmas;
    let group = scaled_cmp_items(source,row);
    let dst_group = transfer_scaled(mode,group);
    let f = cmp_scale_factor();
    let xfer = |x: ScaledShape| (into,x.1);
    assert(group.filter(|x: ScaledShape| transfer_shape(mode,x.0).is_some()) =~= group);
    assert(dst_group =~= group.map(xfer)) by {
        assert forall|x: ScaledShape| #[trigger] group.contains(x) implies transfer_shape(mode,x.0)==Some(into) by {};
    };
    assert(dst_group.len() > 0) by {
        let x = group.choose();
        assert(group.contains(x));
        assert(dst_group.contains(xfer(x)));
    };
    assert(into.len() > 0);
    if into != row {
        assert(into == tail_shape(row));
        lemma_affine_tail_bounded(row);
    }
    assert(cmp_scales_divide_rows(dst_group)) by {
        assert forall|x: ScaledShape| #[trigger] dst_group.contains(x) implies
            x.1 > 0 && forall|i: int| #[trigger] x.0.dom().contains(i) ==> shape_divides(x.1,x.0[i]) by {
            let item = choose|item: ScaledShape| #[trigger] group.contains(item) && xfer(item) == x;
            assert(source.contains(item) && item.0 == row && item.1 == x.1 && x.0 == into);
            assert forall|i: int| #[trigger] into.dom().contains(i)
                implies shape_divides(x.1,into[i]) by {
                if into != row {
                    assert(row.dom().contains(i+1));
                    assert(into[i]==row[i+1]);
                }
            };
        };
    };
    assert forall|x: ScaledShape| #[trigger] dst_group.contains(x) implies x.0 == into by {
        let item = choose|item: ScaledShape| #[trigger] group.contains(item) && xfer(item) == x;
    };
    assert(scaled_cmp_items(dst_group,into) =~= dst_group);
    let a = shape_lcm_fold(group,f);
    let b = shape_lcm_fold(dst_group,f);
    lemma_positive_set_lcm(group,f,a);
    lemma_positive_set_lcm(dst_group,f,b);
    vstd::arithmetic::div_mod::lemma_mod_self_0(a);
    vstd::arithmetic::div_mod::lemma_mod_self_0(b);
    lemma_shape_divides(a,a);
    lemma_positive_set_lcm(dst_group,f,b);
    lemma_shape_divides(b,b);
    lemma_positive_set_lcm(group,f,b);
    lemma_positive_set_lcm(dst_group,f,a);
    assert forall|x: ScaledShape| #[trigger] group.contains(x) implies shape_divides(f(x),b) by {
        assert(dst_group.contains(xfer(x)) && f(xfer(x)) == f(x));
    };
    assert forall|x: ScaledShape| #[trigger] dst_group.contains(x) implies shape_divides(f(x),a) by {
        let item = choose|item: ScaledShape| #[trigger] group.contains(item) && xfer(item) == x;
        assert(f(item) == f(x));
    };
    lemma_shape_divides_le(a,b);
    lemma_shape_divides_le(b,a);
    assert(cmp_scale_of(source,row)==cmp_scale_of(dst_group,into));
    lemma_cmp_group_aggregate(prior,dst_group,into);
}

proof fn lemma_summary_cmp_subset_insert(src: Set<ScaledShape>, before: Set<Shape>, row: Shape)
    ensures summary_cmp_subset(src,before.insert(row)) == summary_cmp_subset(src,before).union(scaled_cmp_items(src,row)),
{
    broadcast use vstd::set::group_set_lemmas;
    assert(summary_cmp_subset(src,before.insert(row)) =~= summary_cmp_subset(src,before).union(scaled_cmp_items(src,row)));
}

spec fn transferred_cmp_prefix(
    src: IndexedShapeSummary, cmps: Set<ScaledShape>, todo: Set<usize>, mode: SummaryTransfer,
) -> Set<ScaledShape> {
    transfer_scaled(mode,summary_cmp_subset(cmps,
       src.flat.comparisons@.difference(todo).map(|id: usize| src.flat.model@[id])))
}

#[verifier::spinoff_prover]
fn lia_transfer_shape(
    row: &BTreeMap<usize,ExactInt>, mode: SummaryTransfer,
) -> (out: Option<BTreeMap<usize,ExactInt>>)
    requires exact_shape_map_nonzero(row@), exact_homogeneous_shape(row@).len() > 0,
    ensures
        out is Some <==> transfer_shape(mode,exact_homogeneous_shape(row@)) is Some,
        out is Some ==> exact_shape_map_nonzero(out.unwrap()@)
            && exact_homogeneous_shape(out.unwrap()@) == transfer_shape(mode,exact_homogeneous_shape(row@)).unwrap(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::map::group_map_lemmas;
    let ghost a = exact_homogeneous_shape(row@);
    if matches!(mode, SummaryTransfer::Merge) {
        return Some(clone_exact_shape(row));
    }
    let has_var0 = row.contains_key(&0);
    proof {
        assert(a.dom().contains(0) == row@.dom().contains(0usize)) by {
            if a.dom().contains(0) {
                let key = choose|key: usize| #[trigger] row@.dom().contains(key) && key as int == 0;
                assert(key == 0);
            }
        };
        assert((coeff(a,0) != 0) == has_var0);
    }
    if matches!(mode, SummaryTransfer::ShiftIndependent) && has_var0 {
        return None;
    }
    let res = exact_shape_shift(row);
    proof {
        assert((res@.dom().len() == 0) == (tail_shape(a).dom().len() == 0)) by {
            if res@.dom().len() != 0 {
                let k = res@.dom().choose();
                assert(res@.dom().contains(k));
                assert(tail_shape(a).dom().contains(k as int));
            }
            if tail_shape(a).dom().len() != 0 {
                let v = tail_shape(a).dom().choose();
                assert(tail_shape(a).dom().contains(v));
                let k = choose|k: usize| #[trigger] res@.dom().contains(k) && k as int == v;
                assert(res@.dom().contains(k));
            }
        };
    }
    if res.is_empty() { None } else { Some(res) }
}
proof fn lemma_cmp_id_prefix(
    src: IndexedShapeSummary, cmps: Set<ScaledShape>, tail: Set<usize>, id: usize,
    mode: SummaryTransfer,
)
    requires
        src.wf(), tail.subset_of(src.flat.comparisons@), !tail.contains(id),
        src.flat.comparisons@.contains(id),
    ensures
        transferred_cmp_prefix(src,cmps,tail,mode)
            == transferred_cmp_prefix(src,cmps,tail.insert(id),mode)
                .union(transfer_scaled(mode,scaled_cmp_items(cmps,src.flat.model@[id]))),
{
    broadcast use vstd::set::group_set_lemmas;
    let a = src.flat.comparisons@.difference(tail.insert(id));
    let b = src.flat.comparisons@.difference(tail);
    let select = |k: usize| src.flat.model@[k];
    assert(b =~= a.insert(id));
    a.lemma_set_map_insert_commute(id,select);
    lemma_summary_cmp_subset_insert(cmps,a.map(select),src.flat.model@[id]);
    lemma_transfer_scaled_union(mode,summary_cmp_subset(cmps,a.map(select)),
        scaled_cmp_items(cmps,src.flat.model@[id]));
}

proof fn lemma_indexed_comparison_group(
    src: IndexedShapeSummary, cmps: Set<ScaledShape>, id: usize,
)
    requires src.wf(), indexed_comparison_scales(src,cmps), src.flat.comparisons@.contains(id),
    ensures
        scaled_cmp_items(cmps,src.flat.model@[id]).len() > 0,
        src.flat.model@[id].len()>0,
        src.scales@[id].view_int()==cmp_scale_of(cmps,src.flat.model@[id]),
        src.rows@.dom().contains(id),
{
    let s = src.flat.model@[id];
    assert(src.flat.footprint().cmp.contains(s));
    assert(cmps.map(|p: ScaledShape| p.0).contains(s));
    let x = choose|x: ScaledShape| #[trigger] cmps.contains(x) && x.0 == s;
    assert(scaled_cmp_items(cmps,s).contains(x));
    assert(src.flat.model@.dom().contains(id));
}
spec fn transferred_forced_prefix(
    src: IndexedShapeSummary, todo: Set<usize>, mode: SummaryTransfer,
) -> Set<Shape> {
    transfer_forced(mode,src.forced@.difference(todo).map(|id: usize| src.flat.model@[id]))
}

proof fn lemma_indexed_forced_insert(
    old: IndexedShapeSummary, out: IndexedShapeSummary, id: usize,
)
    requires old.wf(), out.flat == old.flat, old.flat.comparisons@.contains(id),
        out == (IndexedShapeSummary { forced: out.forced, ..old }),
        out.forced@ == old.forced@.insert(id),
    ensures out.wf(), out.forced_shapes() == old.forced_shapes().insert(old.flat.model@[id]),
{
    old.forced@.lemma_set_map_insert_commute(id, |k: usize| old.flat.model@[k]);
}

proof fn lemma_transferred_forced_prefix(
    src: IndexedShapeSummary, todo: Set<usize>, id: usize, mode: SummaryTransfer,
)
    requires !todo.contains(id),
    ensures
        transferred_forced_prefix(src,todo,mode)
            == if src.forced@.contains(id) && transfer_shape(mode,src.flat.model@[id]).is_some() {
                transferred_forced_prefix(src,todo.insert(id),mode)
                    .insert(transfer_shape(mode,src.flat.model@[id]).unwrap())
            } else { transferred_forced_prefix(src,todo.insert(id),mode) },
{
    broadcast use vstd::set::group_set_lemmas;
    let a = src.forced@.difference(todo.insert(id));
    let b = src.forced@.difference(todo);
    let key_shape = |k: usize| src.flat.model@[k];
    let row = src.flat.model@[id];
    let keep = |s: Shape| transfer_shape(mode,s).is_some();
    let shift = |s: Shape| transfer_shape(mode,s).unwrap();
    if src.forced@.contains(id) {
        assert(b =~= a.insert(id));
        a.lemma_set_map_insert_commute(id,key_shape);
        let x = a.map(key_shape);
        let y = b.map(key_shape);
        if keep(row) {
            assert(y.filter(keep) =~= x.filter(keep).insert(row));
            x.filter(keep).lemma_set_map_insert_commute(row,shift);
        } else {
            assert(y.filter(keep) =~= x.filter(keep));
        }
    } else {
        assert(a =~= b);
    }
}

proof fn lemma_transfer_group_removed(mode: SummaryTransfer, source: Set<ScaledShape>, row: Shape)
    requires transfer_shape(mode,row).is_none(),
    ensures transfer_scaled(mode,scaled_cmp_items(source,row)) == Set::<ScaledShape>::empty(),
{
    broadcast use vstd::set::group_set_lemmas;
    let group = scaled_cmp_items(source,row);
    let keep = |x: ScaledShape| transfer_shape(mode,x.0).is_some();
    assert(group.filter(keep) =~= Set::<ScaledShape>::empty());
    assert(transfer_scaled(mode,group) =~= Set::<ScaledShape>::empty());
}

#[verifier::spinoff_prover]
fn lia_transfer_comparisons(
    dest: &mut IndexedShapeSummary,
    src: &IndexedShapeSummary,
    mode: SummaryTransfer,
    Ghost(seed): Ghost<Set<ScaledShape>>,
    Ghost(source): Ghost<Set<ScaledShape>>,
)
    requires
        old(dest).wf(), src.wf(),
        indexed_comparison_scales(*old(dest),seed),
        indexed_comparison_scales(*src,source),
        cmp_scales_divide_rows(source),
    ensures
        final(dest).wf(),
        indexed_comparison_scales(*final(dest),seed.union(transfer_scaled(mode,source))),
        final(dest).forced_shapes() == old(dest).forced_shapes().union(transfer_forced(mode,src.forced_shapes())),
        final(dest).branch@ == old(dest).branch@,
        final(dest).flat.footprint().mods == old(dest).flat.footprint().mods,
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let ghost initial = *dest;
    let mut keys = src.flat.comparisons.iter();
    let ghost mut todo_ids = src.flat.comparisons@;
    proof {
        let n = keys.remaining().unref().to_set();
        assert(n == src.flat.comparisons@);
        assert(src.flat.comparisons@.difference(n) =~= Set::<usize>::empty());
        assert(src.forced@.difference(n) =~= Set::<usize>::empty());
        assert(transferred_cmp_prefix(*src,source,n,mode) =~= Set::<ScaledShape>::empty());
        assert(seed.union(transferred_cmp_prefix(*src,source,n,mode)) =~= seed);
        assert(transferred_forced_prefix(*src,n,mode) =~= Set::<Shape>::empty());
    }
    loop
        invariant
            initial == *old(dest),
            dest.wf(), src.wf(),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            todo_ids == keys.remaining().unref().to_set(),
            todo_ids.subset_of(src.flat.comparisons@),
            indexed_comparison_scales(*src,source),
            cmp_scales_divide_rows(source),
            indexed_comparison_scales(*dest,seed.union(transferred_cmp_prefix(*src,source,
                keys.remaining().unref().to_set(),mode))),
            dest.forced_shapes() == initial.forced_shapes().union(transferred_forced_prefix(*src,
                keys.remaining().unref().to_set(),mode)),
            dest.branch@ == initial.branch@,
            dest.flat.footprint().mods == initial.flat.footprint().mods,
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost dest_before = *dest;
        let ghost prior_ids = todo_ids;
        let ghost cmps = seed.union(transferred_cmp_prefix(*src,source,prior_ids,mode));
        let Some(id) = keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(prior_ids =~= Set::<usize>::empty());
                assert(src.flat.comparisons@.difference(prior_ids) =~= src.flat.comparisons@);
                assert(src.forced@.difference(prior_ids) =~= src.forced@);
                assert(summary_cmp_subset(source,src.flat.footprint().cmp) =~= source) by {
                    assert forall|x: ScaledShape| #[trigger] source.contains(x)
                        implies src.flat.footprint().cmp.contains(x.0) by {
                        assert(source.map(|x: ScaledShape| x.0).contains(x.0));
                    };
                };
            }
            return;
        };
        let ghost remaining = keys.remaining();
        let ghost todo = todo_ids.remove(*id);
        let ghost row = src.flat.model@[*id];
        let ghost g = scaled_cmp_items(source,row);
        let ghost next = seed.union(transferred_cmp_prefix(*src,source,todo,mode));
        proof {
            assert(remaining =~= prior.drop_first());
            lemma_index_ids_head(prior,remaining,*id);
            assert(todo =~= remaining.unref().to_set());
            todo_ids = todo;
            assert(prior_ids.contains(*id));
            assert(src.flat.comparisons@.contains(*id));
            assert(todo.subset_of(prior_ids));
            lemma_cmp_id_prefix(*src,source,todo,*id,mode);
            assert(next =~= cmps.union(transfer_scaled(mode,g)));
            lemma_indexed_comparison_group(*src,source,*id);
            lemma_transferred_forced_prefix(*src,todo,*id,mode);
        }
        let key = src.rows.get(id).unwrap();
        let Some(values) = lia_transfer_shape(key,mode) else {
            proof {
                lemma_transfer_group_removed(mode,source,row);
                assert(next =~= cmps);
            }
            continue;
        };
        let scale = src.scales.get(id).unwrap();
        let ghost shape = exact_homogeneous_shape(values@);
        proof {
            lemma_transfer_cmp_group(mode,source,row,shape,cmps);
        }
        let added = lia_indexed_cmp_insert(dest,values,scale,Ghost(cmps)).unwrap().unwrap();
        proof {
            lemma_indexed_compare_retarget(*dest,admitted_cmp_insert(cmps,shape,scale.view_int()),next);
            assert(dest.flat.comparisons@.contains(added));
            assert(dest.flat.model@[added] == shape);
            assert(dest.forced_shapes() == dest_before.forced_shapes()) by {
                assert(dest.forced@ == dest_before.forced@);
                assert forall|id: usize| #[trigger] dest.forced@.contains(id)
                    implies dest.flat.model@[id] == dest_before.flat.model@[id] by {
                    assert(dest_before.flat.model@.dom().contains(id));
                };
                assert(dest.forced_shapes() =~= dest_before.forced_shapes());
            };
        }
        if src.forced.contains(id) {
            let ghost old = *dest;
            dest.forced.insert(added);
            proof { lemma_indexed_forced_insert(old,*dest,added); }
        }
        proof {
            assert(dest.forced_shapes() =~= initial.forced_shapes().union(transferred_forced_prefix(*src,todo,mode)));
        }
    }
}
spec fn transferred_mod_prefix(
    src: IndexedShapeSummary, todo: Set<(usize,usize)>, mode: SummaryTransfer,
) -> Set<ScaledShape> {
    transfer_scaled(mode,src.flat.congruences@.difference(todo).map(
        |p: (usize,usize)| (src.flat.model@[p.1],p.0 as int)))
}

proof fn lemma_transfer_singleton(mode: SummaryTransfer, item: ScaledShape)
    ensures transfer_scaled(mode,set![item]) == match transfer_shape(mode,item.0) {
        Some(shape) => set![(shape,item.1)],
        None => Set::<ScaledShape>::empty(),
    },
{
    broadcast use vstd::set::group_set_lemmas;
    let keep = |x: ScaledShape| transfer_shape(mode,x.0).is_some();
    let f = |x: ScaledShape| (transfer_shape(mode,x.0).unwrap(),x.1);
    if keep(item) {
        assert(set![item].filter(keep) =~= set![item]);
        Set::<ScaledShape>::empty().lemma_set_map_insert_commute(item,f);
        assert(set![item].map(f) =~= set![f(item)]);
    } else {
        assert(set![item].filter(keep) =~= Set::<ScaledShape>::empty());
        assert(transfer_scaled(mode,set![item]) =~= Set::<ScaledShape>::empty());
    }
}

proof fn lemma_mod_id_prefix(
    src: IndexedShapeSummary, tail: Set<(usize,usize)>, p: (usize,usize), mode: SummaryTransfer,
)
    requires !tail.contains(p), src.flat.congruences@.contains(p),
    ensures
        transferred_mod_prefix(src,tail,mode)
            == transferred_mod_prefix(src,tail.insert(p),mode)
                .union(transfer_scaled(mode,set![(src.flat.model@[p.1],p.0 as int)])),
{
    broadcast use vstd::set::group_set_lemmas;
    let a = src.flat.congruences@.difference(tail.insert(p));
    let b = src.flat.congruences@.difference(tail);
    let select = |k: (usize,usize)| (src.flat.model@[k.1],k.0 as int);
    assert(b =~= a.insert(p));
    a.lemma_set_map_insert_commute(p,select);
    assert(b.map(select) =~= a.map(select).union(set![select(p)]));
    lemma_transfer_scaled_union(mode,a.map(select),set![select(p)]);
}

proof fn lemma_indexed_add_congruence(
    before: IndexedShapeSummary, after: IndexedShapeSummary, cmps: Set<ScaledShape>,
)
    requires before.wf(), after.wf(), indexed_comparison_scales(before,cmps),
        before.flat.footprint().cmp == after.flat.footprint().cmp,
        before.scales@ == after.scales@, before.forced@ == after.forced@,
        forall|id: usize| #[trigger] before.flat.model@.dom().contains(id) ==>
            after.flat.model@.dom().contains(id) && after.flat.model@[id] == before.flat.model@[id],
    ensures indexed_comparison_scales(after,cmps),
        after.forced_shapes() == before.forced_shapes(),
{
    assert forall|id: usize| #[trigger] after.scales@.dom().contains(id) implies
        after.scales@[id].view_int() == cmp_scale_of(cmps,after.flat.model@[id]) by {
        assert(before.scales@.dom().contains(id));
        assert(before.flat.model@.dom().contains(id));
        assert(after.flat.model@[id] == before.flat.model@[id]);
    };
    assert forall|id: usize| #[trigger] after.forced@.contains(id) implies
        after.flat.model@[id] == before.flat.model@[id] by {
        assert(before.forced@.contains(id));
        assert(before.flat.model@.dom().contains(id));
    };
    assert(after.forced_shapes() =~= before.forced_shapes());
}

#[verifier::spinoff_prover]
fn lia_transfer_congruences(
    dest: &mut IndexedShapeSummary, src: &IndexedShapeSummary, mode: SummaryTransfer,
    Ghost(cmps): Ghost<Set<ScaledShape>>,
)
    requires
        old(dest).wf(), src.wf(),
        indexed_comparison_scales(*old(dest),cmps),
    ensures
        final(dest).wf(),
        indexed_comparison_scales(*final(dest),cmps),
        final(dest).forced_shapes() == old(dest).forced_shapes(),
        final(dest).branch@ == old(dest).branch@,
        final(dest).flat.footprint().mods == old(dest).flat.footprint().mods.union(
            transfer_scaled(mode,src.flat.footprint().mods)),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let ghost initial = *dest;
    let mut keys = src.flat.congruences.iter();
    proof {
        let n = keys.remaining().unref().to_set();
        assert(n == src.flat.congruences@);
        assert(src.flat.congruences@.difference(n) =~= Set::<(usize,usize)>::empty());
        assert(transferred_mod_prefix(*src,n,mode) =~= Set::<ScaledShape>::empty());
    }
    loop
        invariant
            initial == *old(dest),
            dest.wf(), src.wf(),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src.flat.congruences@),
            indexed_comparison_scales(*dest,cmps),
            dest.forced_shapes() == initial.forced_shapes(),
            dest.branch@ == initial.branch@,
            dest.flat.footprint().mods == initial.flat.footprint().mods.union(
                transferred_mod_prefix(*src,keys.remaining().unref().to_set(),mode)),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost dest_before = *dest;
        let ghost prior_ids = prior.unref().to_set();
        let Some(p) = keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<(usize,usize)>::empty());
                assert(prior_ids =~= Set::<(usize,usize)>::empty());
                assert(src.flat.congruences@.difference(prior_ids) =~= src.flat.congruences@);
            }
            return;
        };
        let ghost remaining = keys.remaining();
        let ghost todo = remaining.unref().to_set();
        let ghost row = src.flat.model@[p.1];
        proof {
            assert(remaining =~= prior.drop_first());
            lemma_index_ids_head(prior,remaining,*p);
            assert(prior_ids.contains(*p));
            assert(src.flat.congruences@.contains(*p));
            assert(todo.subset_of(prior_ids));
            lemma_mod_id_prefix(*src,todo,*p,mode);
            lemma_transfer_singleton(mode,(row,p.0 as int));
        }
        let key = src.rows.get(&p.1).unwrap();
        let Some(values) = lia_transfer_shape(key,mode) else {
            assert(dest.flat.footprint().mods =~= initial.flat.footprint().mods.union(
                transferred_mod_prefix(*src,todo,mode)));
            continue;
        };
        let ghost shape = exact_homogeneous_shape(values@);
        proof {
            if shape != row {
                assert(shape == tail_shape(row));
                lemma_affine_tail_bounded(row);
            }
            assert(bounded_shape(shape));
        }
        dest.add_congruence(values,p.0).unwrap();
        proof {
            lemma_indexed_add_congruence(dest_before,*dest,cmps);
            assert(dest.flat.footprint().mods =~= initial.flat.footprint().mods.union(
                transferred_mod_prefix(*src,todo,mode)));
        }
    }
}
spec fn indexed_vars_for(s: IndexedShapeSummary, ids: Set<usize>) -> Set<usize> {
    ids.fold(Set::<usize>::empty(),|acc: Set<usize>,id: usize| acc.union(s.rows@[id]@.dom()))
}

proof fn lemma_indexed_vars_for_insert(s: IndexedShapeSummary, ids: Set<usize>, id: usize)
    requires !ids.contains(id),
    ensures indexed_vars_for(s,ids.insert(id)) == indexed_vars_for(s,ids).union(s.rows@[id]@.dom()),
{
    broadcast use vstd::set::group_set_lemmas;
    use vstd::iset::fold::{lemma_fold_insert, is_fun_commutative};
    let op = |acc: Set<usize>,id: usize| acc.union(s.rows@[id]@.dom());
    assert forall|acc: Set<usize>, i: usize, j: usize| #[trigger] op(op(acc,i),j) == op(op(acc,j),i) by {
        assert(op(op(acc,i),j) =~= op(op(acc,j),i));
    };
    assert(is_fun_commutative(op));
    assert(ids.insert(id).to_iset() =~= ids.to_iset().insert(id));
    lemma_fold_insert(ids.to_iset(), Set::<usize>::empty(), op, id);
}

proof fn lemma_indexed_vars_for_member(s: IndexedShapeSummary, ids: Set<usize>, v: usize)
    ensures indexed_vars_for(s,ids).contains(v)
        == (exists|id: usize| #[trigger] ids.contains(id) && s.rows@[id]@.dom().contains(v)),
    decreases ids.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    if ids.len() == 0 {
        assert(ids =~= Set::<usize>::empty());
        assert(ids.to_iset() =~= vstd::iset::ISet::<usize>::empty());
        vstd::iset::fold::lemma_fold_empty(Set::<usize>::empty(),
            |acc: Set<usize>,id: usize| acc.union(s.rows@[id]@.dom()));
    } else {
        let id = ids.choose();
        assert(ids.contains(id));
        let tail = ids.remove(id);
        assert(tail.insert(id) =~= ids);
        lemma_indexed_vars_for_member(s,tail,v);
        lemma_indexed_vars_for_insert(s,tail,id);
        if indexed_vars_for(s,ids).contains(v) {
            if s.rows@[id]@.dom().contains(v) {
                assert(exists|k: usize| #[trigger] ids.contains(k) && s.rows@[k]@.dom().contains(v));
            } else {
                let k = choose|k: usize| #[trigger] tail.contains(k) && s.rows@[k]@.dom().contains(v);
                assert(ids.contains(k));
            }
        }
        if exists|k: usize| #[trigger] ids.contains(k) && s.rows@[k]@.dom().contains(v) {
            let k = choose|k: usize| #[trigger] ids.contains(k) && s.rows@[k]@.dom().contains(v);
            if k != id { assert(tail.contains(k)); }
        }
    }
}

#[verifier::spinoff_prover]
fn lia_collect_indexed_vars(src: &IndexedShapeSummary, vars: &mut BTreeSet<usize>)
    requires src.wf(),
    ensures final(vars)@ == old(vars)@.union(indexed_vars_for(*src,src.rows@.dom())),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost initial = vars@;
    let mut keys = src.rows.keys();
    proof {
        let n = keys.remaining().unref().to_set();
        assert(n == src.rows@.dom());
        assert(src.rows@.dom().difference(n) =~= Set::<usize>::empty());
        assert(indexed_vars_for(*src,Set::<usize>::empty()) =~= Set::<usize>::empty()) by {
            assert forall|v: usize| !#[trigger] indexed_vars_for(*src,Set::<usize>::empty()).contains(v) by {
                lemma_indexed_vars_for_member(*src,Set::<usize>::empty(),v);
            };
        };
    }
    loop
        invariant
            initial == old(vars)@,
            src.wf(), keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src.rows@.dom()),
            vars@ == initial.union(indexed_vars_for(*src,src.rows@.dom().difference(
                keys.remaining().unref().to_set()))),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prior_ids = prior.unref().to_set();
        let Some(id) = keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(prior_ids =~= Set::<usize>::empty());
                assert(src.rows@.dom().difference(prior_ids) =~= src.rows@.dom());
            }
            return;
        };
        let ghost remaining = keys.remaining();
        let ghost todo = remaining.unref().to_set();
        proof {
            assert(remaining =~= prior.drop_first());
            lemma_index_ids_head(prior,remaining,*id);
            assert(prior_ids.contains(*id));
            assert(src.rows@.dom().contains(*id));
            assert(todo.subset_of(prior_ids));
        }
        let row = src.rows.get(id).unwrap();
        lia_union_shape_vars(vars,row);
        proof {
            let done = src.rows@.dom().difference(prior_ids);
            let next = src.rows@.dom().difference(todo);
            assert(!done.contains(*id));
            assert(next =~= done.insert(*id));
            lemma_indexed_vars_for_insert(*src,done,*id);
            assert(vars@ =~= initial.union(indexed_vars_for(*src,next)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_vars_model(s: IndexedShapeSummary, summary: Admission)
    requires s.realizes(summary),
    ensures indexed_vars_for(s,s.rows@.dom()).map(|v: usize| v as int)
        == shape_union(summary.cmps.union(summary.mods)),
{
    broadcast use vstd::set::group_set_lemmas;
    let rows = s.rows@.dom();
    let vars = indexed_vars_for(s,rows).map(|v: usize| v as int);
    let all = summary.cmps.union(summary.mods);
    let expected = shape_union(all);
    let cmp_ids = s.flat.comparisons@;
    let mod_ids = s.flat.congruences@;
    let cmp_support = summary.cmps.map(|p: ScaledShape| p.0);
    assert forall|v: int| #[trigger] vars.contains(v) == #[trigger] expected.contains(v) by {
        lemma_shape_union_member(all,v);
        if expected.contains(v) {
            let x = choose|x: ScaledShape| #[trigger] all.contains(x) && x.0.dom().contains(v);
            let id = if summary.cmps.contains(x) {
                assert(cmp_support.contains(x.0));
                assert(s.flat.footprint().cmp.contains(x.0));
                let i = choose|i: usize| #[trigger] cmp_ids.contains(i) && s.flat.model@[i] == x.0;
                i
            } else {
                assert(s.flat.footprint().mods.contains(x));
                let p = choose|p: (usize,usize)| #[trigger] mod_ids.contains(p)
                    && (s.flat.model@[p.1],p.0 as int) == x;
                p.1
            };
            assert(s.flat.model@.dom().contains(id) && rows.contains(id));
            assert(s.flat.model@[id] == x.0);
            let shape = exact_homogeneous_shape(s.rows@[id]@);
            assert(shape == x.0 && shape.dom().contains(v));
            let k = choose|k: usize| #[trigger] s.rows@[id]@.dom().contains(k) && k as int == v;
            lemma_indexed_vars_for_member(s,rows,k);
            assert(indexed_vars_for(s,rows).contains(k));
        }
        if vars.contains(v) {
            let k = choose|k: usize| #[trigger] indexed_vars_for(s,rows).contains(k) && k as int == v;
            lemma_indexed_vars_for_member(s,rows,k);
            let id = choose|id: usize| #[trigger] rows.contains(id) && s.rows@[id]@.dom().contains(k);
            let row = s.flat.model@[id];
            assert(row.dom().contains(v));
            if cmp_ids.contains(id) {
                assert(s.flat.footprint().cmp.contains(row) && cmp_support.contains(row));
                let x = choose|x: ScaledShape| #[trigger] summary.cmps.contains(x) && x.0 == row;
                assert(all.contains(x));
            } else {
                assert(mod_ids.map(|p: (usize,usize)| p.1).contains(id));
                let p = choose|p: (usize,usize)| #[trigger] mod_ids.contains(p) && p.1 == id;
                let x = (row,p.0 as int);
                assert(s.flat.footprint().mods.contains(x) && all.contains(x));
            }
        }
    };
}

proof fn lemma_shape_union_distrib(a: Set<ScaledShape>, b: Set<ScaledShape>)
    ensures shape_union(a.union(b)) == shape_union(a).union(shape_union(b)),
{
    broadcast use vstd::set::group_set_lemmas;
    let u = a.union(b);
    assert forall|v: int| #[trigger] shape_union(u).contains(v)
        == shape_union(a).union(shape_union(b)).contains(v) by {
        lemma_shape_union_member(a,v);
        lemma_shape_union_member(b,v);
        lemma_shape_union_member(u,v);
        if shape_union(u).contains(v) {
            let x = choose|x: ScaledShape| #[trigger] u.contains(x) && x.0.dom().contains(v);
        } else {
            if shape_union(a).contains(v) {
                let x = choose|x: ScaledShape| #[trigger] a.contains(x) && x.0.dom().contains(v);
                assert(u.contains(x));
            }
            if shape_union(b).contains(v) {
                let x = choose|x: ScaledShape| #[trigger] b.contains(x) && x.0.dom().contains(v);
                assert(u.contains(x));
            }
        }
    };
}
proof fn lemma_indexed_summary_variant(model: Admission, out: IndexedShapeSummary)
    requires out.realizes(model),
    ensures nonempty_shapes(model.cmps) == model.cmps,
        nonempty_shapes(model.mods) == model.mods,
        model.forced.filter(|a: Shape| a.len() > 0) == model.forced,
        forall|x: ScaledShape| #[trigger] model.mods.contains(x) ==>
            bounded_shape(x.0) && x.1 > 0,
{
    broadcast use vstd::set::group_set_lemmas;
    let cmps = model.cmps;
    let ms = model.mods;
    let fs = model.forced;
    assert forall|x: ScaledShape| #[trigger] cmps.contains(x) implies x.0.len() > 0 by {
        let q = x.0;
        assert(cmps.map(|p: ScaledShape| p.0).contains(q));
        assert(out.flat.footprint().cmp.contains(q));
        let id = choose|id: usize| #[trigger] out.flat.comparisons@.contains(id) && out.flat.model@[id] == q;
        assert(out.flat.model@.dom().contains(id));
    };
    assert forall|x: ScaledShape| #[trigger] ms.contains(x)
        implies x.0.len() > 0 && bounded_shape(x.0) && x.1 > 0 by {
        assert(out.flat.footprint().mods.contains(x));
        let p = choose|p: (usize,usize)| #[trigger] out.flat.congruences@.contains(p)
            && (out.flat.model@[p.1],p.0 as int) == x;
        assert(out.flat.model@.dom().contains(p.1));
    };
    assert forall|f: Shape| #[trigger] fs.contains(f) implies f.len() > 0 by {
        let id = choose|id: usize| #[trigger] out.forced@.contains(id) && out.flat.model@[id] == f;
        assert(out.flat.model@.dom().contains(id));
    };
    assert(nonempty_shapes(cmps) =~= cmps);
    assert(nonempty_shapes(ms) =~= ms);
    assert(fs.filter(|a: Shape| a.len() > 0) =~= fs);
}

proof fn lemma_indexed_summary_full(
    out: IndexedShapeSummary, cmps: Set<ScaledShape>, mods: Set<ScaledShape>,
    forced: Set<Shape>, branch: Set<int>,
)
    requires
        out.wf(), indexed_comparison_scales(out,cmps), cmp_scales_divide_rows(cmps),
        out.flat.footprint().mods == mods, out.forced_shapes() == forced,
        out.branch_indices() == branch,
    ensures
        summary(true,cmps,mods,forced,branch).ok == shape_footprint_cap(out.flat.footprint()),
        shape_footprint_cap(out.flat.footprint()) ==> out.realizes(summary(true,cmps,mods,forced,branch)),
{
    broadcast use vstd::set::group_set_lemmas;
    let m = Admission{ ok: true, cmps, mods, forced, branch };
    assert(out.realizes(m));
    lemma_indexed_summary_variant(m,out);
    assert forall|x: ScaledShape| #[trigger] cmps.contains(x) implies bounded_shape(x.0) by {
        assert(out.flat.footprint().cmp.contains(x.0));
        let id = choose|id: usize| #[trigger] out.flat.comparisons@.contains(id) && out.flat.model@[id] == x.0;
        assert(out.flat.model@.dom().contains(id));
    };
}

proof fn lemma_transfer_merge_identity(mode: SummaryTransfer, cmps: Set<ScaledShape>, forced: Set<Shape>)
    requires mode is Merge,
    ensures transfer_scaled(mode,cmps) == cmps,
        transfer_forced(mode,forced) == forced,
{
    broadcast use vstd::set::group_set_lemmas;
    let c = |x: ScaledShape| transfer_shape(mode,x.0).is_some();
    let t = |x: ScaledShape| (transfer_shape(mode,x.0).unwrap(),x.1);
    let g = |x: Shape| transfer_shape(mode,x).is_some();
    let h = |x: Shape| transfer_shape(mode,x).unwrap();
    assert(cmps.filter(c) =~= cmps);
    assert(cmps.map(t) =~= cmps);
    assert(forced.filter(g) =~= forced);
    assert(forced.map(h) =~= forced);
}

proof fn lemma_indexed_vars_model_general(
    src: IndexedShapeSummary, cmps: Set<ScaledShape>, mods: Set<ScaledShape>,
)
    requires
        src.wf(),
        indexed_comparison_scales(src,cmps), cmp_scales_divide_rows(cmps),
        src.flat.footprint().mods == mods,
    ensures indexed_vars_for(src,src.rows@.dom()).map(|v: usize| v as int) ==
        shape_union(cmps).union(shape_union(mods)),
{
    let model = Admission { ok: true, cmps, mods, forced: src.forced_shapes(), branch: src.branch_indices() };
    lemma_indexed_vars_model(src,model);
    lemma_shape_union_distrib(cmps,mods);
}

#[verifier::spinoff_prover]
fn lia_collect_all_branch_vars(
    dst: &mut IndexedShapeSummary, Ghost(cmps): Ghost<Set<ScaledShape>>,
    Ghost(mods): Ghost<Set<ScaledShape>>,
)
    requires
        old(dst).wf(),
        indexed_comparison_scales(*old(dst),cmps), cmp_scales_divide_rows(cmps),
        old(dst).flat.footprint().mods == mods,
    ensures
        final(dst).wf(), indexed_comparison_scales(*final(dst),cmps),
        final(dst).flat.footprint().mods == mods,
        final(dst).forced_shapes() == old(dst).forced_shapes(),
        final(dst).branch_indices() == shape_union(cmps).union(shape_union(mods)).union(old(dst).branch_indices()),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut keys = BTreeSet::new();
    let ghost before = *dst;
    lia_collect_indexed_vars(dst,&mut keys);
    proof {
        lemma_indexed_vars_model_general(before,cmps,mods);
        assert(keys@ =~= indexed_vars_for(before,before.rows@.dom()));
    }
    lia_union_usize_set(&mut dst.branch,&keys);
    proof {
        before.branch@.lemma_map_union_commute(keys@,|v: usize| v as int);
        assert(dst.branch_indices() =~= shape_union(cmps).union(shape_union(mods)).union(before.branch_indices()));
    }
}

#[verifier::spinoff_prover]
fn lia_merge_indexed(
    mut dest: IndexedShapeSummary, src: IndexedShapeSummary, is_disj: bool,
    Ghost(a): Ghost<Admission>, Ghost(b): Ghost<Admission>,
) -> (out: Result<IndexedShapeSummary,LiaCompileError>)
    requires dest.realizes(a), src.realizes(b),
    ensures
        out is Ok <==> merge_shapes(a,b,is_disj).ok,
        out is Ok ==> out.unwrap().realizes(merge_shapes(a,b,is_disj)),
        out is Err ==> out->Err_0 == LiaCompileError::ModulusPeriodOverflow,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost a0 = dest;
    let ghost cmps = a.cmps.union(b.cmps);
    let ghost mods = a.mods.union(b.mods);
    proof {
        lemma_transfer_merge_identity(SummaryTransfer::Merge,b.cmps,b.forced);
        lemma_transfer_merge_identity(SummaryTransfer::Merge,b.mods,b.forced);
        assert(cmp_scales_divide_rows(cmps));
    }
    lia_transfer_comparisons(&mut dest,&src,SummaryTransfer::Merge,Ghost(a.cmps),Ghost(b.cmps));
    lia_transfer_congruences(&mut dest,&src,SummaryTransfer::Merge,Ghost(cmps));
    lia_union_usize_set(&mut dest.branch,&src.branch);
    proof {
        a0.branch@.lemma_map_union_commute(src.branch@,|v: usize| v as int);
        assert(dest.branch_indices() =~= a.branch.union(b.branch));
    }
    if is_disj {
        dest.forced = BTreeSet::new();
        lia_collect_all_branch_vars(&mut dest,Ghost(cmps),Ghost(mods));
        proof {
            lemma_shape_union_distrib(a.cmps,b.cmps);
            lemma_shape_union_distrib(a.mods,b.mods);
            assert(dest.branch_indices() =~= all_shape_vars(a).union(all_shape_vars(b)));
        }
    }
    proof {
        let forced = if is_disj { Set::empty() } else { a.forced.union(b.forced) };
        let branch = if is_disj { all_shape_vars(a).union(all_shape_vars(b)) } else { a.branch.union(b.branch) };
        assert(dest.forced_shapes() =~= forced);
        lemma_indexed_summary_full(dest,cmps,mods,forced,branch);
        assert(merge_shapes(a,b,is_disj) == summary(true,cmps,mods,forced,branch));
    }
    if dest.flat.within_limits() {
        Ok(dest)
    } else {
        Err(LiaCompileError::ModulusPeriodOverflow)
    }
}
spec fn shifted_branch_indices(keys: Set<usize>) -> Set<usize> {
    keys.filter(|k: usize| k > 0).map(|k: usize| (k-1) as usize)
}

proof fn lemma_shifted_branch_model(keys: Set<usize>)
    ensures shifted_branch_indices(keys).map(|k: usize| k as int)
        == shift_vars(keys.map(|k: usize| k as int)),
{
    broadcast use vstd::set::group_set_lemmas;
    let lift = |k: usize| k as int;
    let keep = |k: usize| k > 0;
    let has = keys.filter(keep);
    let shifted = shifted_branch_indices(keys);
    let model = keys.map(lift);
    let concrete = shifted.map(lift);
    let abstracted = shift_vars(model);
    let positive = model.filter(|k: int| k > 0);
    assert forall|v: int| #[trigger] concrete.contains(v) == #[trigger] abstracted.contains(v) by {
        if concrete.contains(v) {
            let k = choose|k: usize| #[trigger] shifted.contains(k) && lift(k) == v;
            let source = choose|source: usize| #[trigger] has.contains(source) && k == (source-1) as usize;
            assert(model.contains(source as int));
            assert(positive.contains(source as int));
            assert(v == source as int-1);
        }
        if abstracted.contains(v) {
            let j = choose|j: int| #[trigger] positive.contains(j) && j-1 == v;
            let k = choose|k: usize| #[trigger] keys.contains(k) && lift(k) == j;
            assert(has.contains(k));
            let w = (k-1) as usize;
            assert(shifted.contains(w) && lift(w) == v);
        }
    };
}

proof fn lemma_shift_branch_insert(keys: Set<usize>, id: usize)
    ensures shifted_branch_indices(keys.insert(id)) == if id > 0 {
        shifted_branch_indices(keys).insert((id-1) as usize)
    } else { shifted_branch_indices(keys) },
{
    broadcast use vstd::set::group_set_lemmas;
    let keep = |k: usize| k > 0;
    let f = |k: usize| (k-1) as usize;
    if id>0 {
        assert(keys.insert(id).filter(keep) =~= keys.filter(keep).insert(id));
        keys.filter(keep).lemma_set_map_insert_commute(id,f);
    } else {
        assert(keys.insert(id).filter(keep) =~= keys.filter(keep));
    }
}

#[verifier::spinoff_prover]
fn lia_shift_indexed_branch(src: &BTreeSet<usize>) -> (out: BTreeSet<usize>)
    ensures out@ == shifted_branch_indices(src@),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut out = BTreeSet::new();
    let mut keys = src.iter();
    proof {
        assert(src@.difference(keys.remaining().unref().to_set()) =~= Set::<usize>::empty());
        assert(shifted_branch_indices(Set::<usize>::empty()) =~= Set::<usize>::empty());
    }
    loop
        invariant
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src@),
            out@ == shifted_branch_indices(src@.difference(keys.remaining().unref().to_set())),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prior_ids = prior.unref().to_set();
        let Some(k) = keys.next() else {
            assert(prior.unref() =~= Seq::<usize>::empty());
            assert(prior_ids =~= Set::<usize>::empty());
            assert(src@.difference(prior_ids) =~= src@);
            return out;
        };
        if *k > 0 { out.insert(*k-1); }
        proof {
            let rem = keys.remaining();
            let todo = rem.unref().to_set();
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*k);
            assert(todo.subset_of(prior_ids));
            let done = src@.difference(prior_ids);
            assert(src@.difference(todo) =~= done.insert(*k));
            lemma_shift_branch_insert(done,*k);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_transfer_shift_model(mode: SummaryTransfer, model: Admission)
    requires !(mode is Merge), cmp_scales_divide_rows(model.cmps), model.ok, admitted_shapes_wf(model),
    ensures
        model.ok && drop_shape_var(model, mode is ShiftIndependent).ok,
        transfer_scaled(mode,model.cmps) == drop_shape_var(model, mode is ShiftIndependent).cmps,
        transfer_scaled(mode,model.mods) == drop_shape_var(model, mode is ShiftIndependent).mods,
        transfer_forced(mode,model.forced) == drop_shape_var(model, mode is ShiftIndependent).forced,
        cmp_scales_divide_rows(drop_shape_var(model, mode is ShiftIndependent).cmps),
{
    broadcast use vstd::set::group_set_lemmas;
    let indep = mode is ShiftIndependent;
    let keep = |p: ScaledShape| !indep || coeff(p.0,0) == 0;
    let shift = |p: ScaledShape| (tail_shape(p.0),p.1);
    let moved = drop_shape_var(model,indep);
    lemma_drop_shape_keeps_valid(model,indep);
    assert forall|s: Set<ScaledShape>| #[trigger] transfer_scaled(mode,s)
        == nonempty_shapes(s.filter(keep).map(shift)) by {
        let eligible = s.filter(keep);
        let shifted = eligible.map(shift);
        let target = nonempty_shapes(shifted);
        let pred = |x: ScaledShape| transfer_shape(mode,x.0).is_some();
        let tr = |x: ScaledShape| (transfer_shape(mode,x.0).unwrap(),x.1);
        let left = s.filter(pred);
        let out = transfer_scaled(mode,s);
        assert(out == left.map(tr));
        assert forall|p: ScaledShape| #[trigger] target.contains(p) == #[trigger] out.contains(p) by {
            if target.contains(p) {
                assert(shifted.contains(p));
                let x = choose|x: ScaledShape| #[trigger] eligible.contains(x) && shift(x)==p;
                assert(s.contains(x) && p.0.len()>0);
                assert(transfer_shape(mode,x.0) == Some(p.0));
                assert(left.contains(x) && tr(x)==p);
                assert(out.contains(p));
            }
            if out.contains(p) {
                let x = choose|x: ScaledShape| #[trigger] left.contains(x) && tr(x)==p;
                assert(s.contains(x) && keep(x) && shift(x)==p && p.0.len()>0);
                assert(eligible.contains(x));
                assert(shifted.contains(p));
                assert(target.contains(p));
            }
        };
        assert(out =~= target);
    };
    assert(transfer_scaled(mode,model.cmps) == moved.cmps);
    assert(transfer_scaled(mode,model.mods) == moved.mods);
    let fkeep = |a: Shape| !indep || coeff(a,0)==0;
    let fshift = |a: Shape| tail_shape(a);
    let fm = model.forced;
    let done = transfer_forced(mode,fm);
    let fmove = fm.filter(fkeep).map(fshift);
    let pred = |x: Shape| transfer_shape(mode,x).is_some();
    let tr = |x: Shape| transfer_shape(mode,x).unwrap();
    let eligible = fm.filter(pred);
    assert(done == eligible.map(tr));
    assert forall|p: Shape| #[trigger] moved.forced.contains(p) == #[trigger] done.contains(p) by {
        if moved.forced.contains(p) {
            assert(fmove.contains(p));
            let x = choose|x: Shape| #[trigger] fm.filter(fkeep).contains(x) && fshift(x)==p;
            assert(fm.contains(x) && p.len()>0);
            assert(transfer_shape(mode,x) == Some(p));
            assert(eligible.contains(x) && tr(x)==p);
            assert(done.contains(p));
        }
        if done.contains(p) {
            let x = choose|x: Shape| #[trigger] eligible.contains(x) && tr(x)==p;
            assert(fm.contains(x) && fkeep(x) && fshift(x)==p && p.len()>0);
            assert(fm.filter(fkeep).contains(x));
            assert(fmove.contains(p));
            assert(moved.forced.contains(p));
        }
    };
    assert forall|x: ScaledShape| #[trigger] moved.cmps.contains(x) implies x.1 > 0
        && forall|i: int| #[trigger] x.0.dom().contains(i) ==> shape_divides(x.1,x.0[i]) by {
        let orig = choose|orig: ScaledShape| #[trigger] model.cmps.filter(keep).contains(orig) && shift(orig)==x;
        assert(model.cmps.contains(orig));
        assert forall|i: int| #[trigger] x.0.dom().contains(i) implies shape_divides(x.1,x.0[i]) by {
            assert(orig.0.dom().contains(i+1));
        };
    };
}

#[verifier::spinoff_prover]
fn lia_drop_indexed(
    src: &IndexedShapeSummary, independent_only: bool, Ghost(model): Ghost<Admission>,
) -> (out: IndexedShapeSummary)
    requires src.realizes(model), admitted_shapes_wf(model),
    ensures out.realizes(drop_shape_var(model,independent_only)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mode = if independent_only { SummaryTransfer::ShiftIndependent } else { SummaryTransfer::Shift };
    let mut out = IndexedShapeSummary::new();
    let empty = Ghost(Set::<ScaledShape>::empty());
    let ghost moved = drop_shape_var(model,independent_only);
    proof {
        lemma_indexed_summary_empty(out);
        lemma_transfer_shift_model(mode,model);
    }
    lia_transfer_comparisons(&mut out,src,mode,empty,Ghost(model.cmps));
    proof { assert(Set::<ScaledShape>::empty().union(moved.cmps) =~= moved.cmps); }
    lia_transfer_congruences(&mut out,src,mode,Ghost(moved.cmps));
    out.branch = lia_shift_indexed_branch(&src.branch);
    proof {
        lemma_shifted_branch_model(src.branch@);
        assert(out.flat.footprint().mods =~= moved.mods);
        assert(out.forced_shapes() =~= moved.forced);
    }
    out
}

fn lia_clear_indexed(
    mut out: IndexedShapeSummary, branch: bool, Ghost(before): Ghost<Admission>,
) -> (result: IndexedShapeSummary)
    requires out.realizes(before), admitted_shapes_wf(before),
    ensures result.realizes(clear_equalities(before,branch)),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { lemma_indexed_summary_variant(before,out); }
    out.forced = BTreeSet::new();
    if branch {
        lia_collect_all_branch_vars(&mut out,Ghost(before.cmps),Ghost(before.mods));
    }
    proof {
        let target = clear_equalities(before,branch);
        lemma_clear_shape_keeps_valid(before,branch);
        assert(out.forced_shapes() =~= Set::<Shape>::empty());
        let vars = if branch { all_shape_vars(before) } else { before.branch };
        assert(out.branch_indices() == vars);
        lemma_indexed_summary_full(out,before.cmps,before.mods,Set::<Shape>::empty(),vars);
        assert(target == summary(true,before.cmps,before.mods,Set::<Shape>::empty(),vars));
        assert(out.realizes(target));
    }
    out
}
proof fn lemma_indexed_comparison_one(s: Shape)
    ensures cmp_scales_divide_rows(set![(s,1int)]), clamped_scale(s,1) == 1,
{
    broadcast use vstd::set::group_set_lemmas;
    assert forall|i: int| #[trigger] s.dom().contains(i) implies shape_divides(1,s[i]) by {
        assert(1*s[i] == s[i]);
        assert(exists|q: int| #[trigger] (1int*q)==s[i]);
    };
    lemma_clamped_scale_preserves_valid(s,1);
}

#[verifier::spinoff_prover]
fn lia_indexed_comparison_leaf(
    coeff: BTreeMap<usize,ExactInt>, forced: bool, branching: bool, Ghost(shape): Ghost<Shape>,
) -> (out: IndexedShapeSummary)
    requires exact_shape_map_nonzero(coeff@), exact_homogeneous_shape(coeff@)==shape, bounded_shape(shape),
    ensures out.realizes(comparison_shape(shape,forced,branching)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut dst = IndexedShapeSummary::new();
    let empty = Ghost(Set::<ScaledShape>::empty());
    let ghost model = comparison_shape(shape,forced,branching);
    let ghost clear = comparison_shape(shape,forced,false);
    proof {
        lemma_indexed_summary_empty(dst);
        lemma_indexed_comparison_one(shape);
        assert(admitted_cmp_insert(Set::<ScaledShape>::empty(),shape,1) =~= model.cmps);
        assert(cmp_scales_divide_rows(model.cmps));
        assert(model.mods =~= Set::<ScaledShape>::empty());
        assert(model.ok) by { lemma_single_shape_summary_ok(shape,None); }
    }
    let id = lia_indexed_cmp_insert(&mut dst,coeff,&ExactInt::one(),empty).unwrap();
    if let Some(id) = id {
        if forced {
            let ghost p = dst;
            dst.forced.insert(id);
            proof { lemma_indexed_forced_insert(p,dst,id); }
        }
    }
    proof {
        assert(dst.forced_shapes() =~= model.forced);
        assert(dst.branch_indices() =~= Set::<int>::empty());
    }
    if branching {
        lia_collect_all_branch_vars(&mut dst,Ghost(model.cmps),Ghost(model.mods));
        proof {
            let gs = model.cmps;
            assert forall|v: int| #[trigger] shape_union(gs).contains(v) == #[trigger] shape.dom().contains(v) by {
                lemma_shape_union_member(gs,v);
                if shape_union(gs).contains(v) {
                    let x = choose|x: ScaledShape| #[trigger] gs.contains(x) && x.0.dom().contains(v);
                }
                if shape.dom().contains(v) {
                    assert(shape.len()>0 && gs.contains((shape,1int)));
                }
            };
            assert(shape_union(model.mods) =~= Set::<int>::empty()) by {
                assert forall|v: int| !#[trigger] shape_union(model.mods).contains(v) by {
                    lemma_shape_union_member(model.mods,v);
                };
            };
            assert(dst.branch_indices() =~= model.branch);
        }
    }
    dst
}

#[verifier::spinoff_prover]
fn lia_indexed_congruence_leaf(
    coeff: BTreeMap<usize,ExactInt>, modulus: usize, Ghost(shape): Ghost<Shape>,
) -> (out: IndexedShapeSummary)
    requires exact_shape_map_nonzero(coeff@), exact_homogeneous_shape(coeff@)==shape,
        bounded_shape(shape), modulus > 0,
    ensures out.realizes(summary(true,Set::empty(),set![(shape,modulus as int)],Set::empty(),Set::empty())),
{
    broadcast use vstd::set::group_set_lemmas;
    let mut dst = IndexedShapeSummary::new();
    let ghost before = dst;
    let ghost model = summary(true,Set::empty(),set![(shape,modulus as int)],Set::empty(),Set::empty());
    proof {
        lemma_indexed_summary_empty(dst);
        lemma_single_shape_summary_ok(shape,Some(modulus as int));
        assert(model.ok);
    }
    dst.add_congruence(coeff,modulus).unwrap();
    proof {
        lemma_indexed_add_congruence(before,dst,Set::<ScaledShape>::empty());
        assert(dst.flat.footprint().mods =~= model.mods);
    }
    dst
}

spec fn indexed_atom_model(atom: ConstIntAtom, inverted_ne: bool, binders: Seq<bool>) -> Admission {
    if inverted_ne { affine_summary(LiaQueryPlan::Neg(Box::new(LiaQueryPlan::Atom(atom))),binders) }
    else { affine_summary(LiaQueryPlan::Atom(atom),binders) }
}

fn lia_indexed_atom(
    atom: &ConstIntAtom, inverted_ne: bool, Ghost(binders): Ghost<Seq<bool>>,
) -> (out: Result<IndexedShapeSummary,LiaCompileError>)
    requires inverted_ne ==> matches!(*atom, ConstIntAtom::Cmp { op: CmpOp::Ne, .. }),
    ensures
        out.is_ok() == indexed_atom_model(*atom,inverted_ne,binders).ok,
        out.is_ok() ==> out.unwrap().realizes(indexed_atom_model(*atom,inverted_ne,binders)),

{
    let ghost raw = LiaQueryPlan::Atom(*atom);
    let ghost shape = match atom {
        ConstIntAtom::Cmp {lhs,rhs,..} => combine_shape(1,shape_of(*lhs),-1,shape_of(*rhs)),
        ConstIntAtom::Congr {expr,..} => shape_of(*expr),
    };
    let ghost target = if inverted_ne { LiaQueryPlan::Neg(Box::new(raw)) } else { raw };
    let ghost model = indexed_atom_model(*atom,inverted_ne,binders);
    proof {
        lemma_affine_atom_shape_ok(*atom,shape);
        match atom {
            ConstIntAtom::Cmp{op,..} => {
                lemma_single_shape_summary_ok(shape,None);
                assert(model == comparison_shape(shape,inverted_ne || *op == CmpOp::Eq,inverted_ne));
                assert(model.ok == bounded_shape(shape));
            },
            ConstIntAtom::Congr{ modulus,.. } => {
                lemma_single_shape_summary_ok(shape,Some(*modulus as int));
                assert(model == summary(*modulus>0,Set::empty(),set![(shape,*modulus as int)],Set::empty(),Set::empty()));
            },
        }
        assert(model.ok == affine_summary(raw,Seq::empty()).ok);
    }
    let coeff = checked_affine_atom_shape(atom)?;
    assert(exact_homogeneous_shape(coeff@) == shape);
    match atom {
        ConstIntAtom::Cmp {op,..} => {
            let eq = matches!(op,CmpOp::Eq);
            let take_eq = inverted_ne || eq;
            proof {
                assert(eq==(*op==CmpOp::Eq));
                assert(model == comparison_shape(shape,take_eq,inverted_ne));
            }
            let ans = lia_indexed_comparison_leaf(coeff,take_eq,inverted_ne,Ghost(shape));
            assert(ans.realizes(model));
            Ok(ans)
        },
        ConstIntAtom::Congr {modulus,..} => {
            let ans = lia_indexed_congruence_leaf(coeff,*modulus,Ghost(shape));
            assert(ans.realizes(model));
            Ok(ans)
        },
    }

}

fn lia_indexed_tp(v: usize) -> (out: IndexedShapeSummary)
    ensures out.realizes(comparison_shape(Map::empty().insert(v as int,1int),true,false)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut coeff = BTreeMap::new();
    coeff.insert(v,ExactInt::one());
    let ghost shape = Map::empty().insert(v as int,1int);
    proof { lemma_exact_shape_map_eq(coeff@,shape); }
    lia_indexed_comparison_leaf(coeff,true,false,Ghost(shape))
}
spec fn relation_admission(args: Seq<ConstIntAffineExpr>) -> Admission {
    let forms = args.to_set().map(|e: ConstIntAffineExpr| (shape_of(e),1int));
    summary(true,forms,Set::empty(),Set::empty(),shape_union(forms))
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_relation_push(args: Seq<ConstIntAffineExpr>, e: ConstIntAffineExpr)
    ensures relation_admission(args.push(e)) ==
        merge_shapes(relation_admission(args),comparison_shape(shape_of(e),false,true),false),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;
    let f = |x: ConstIntAffineExpr| (shape_of(x),1int);
    let p = f(e);
    let u0 = args.to_set().map(f);
    let u = args.push(e).to_set().map(f);
    let part = set![p];
    assert(args.push(e).to_set() =~= args.to_set().insert(e));
    args.to_set().lemma_set_map_insert_commute(e,f);
    assert(u =~= u0.union(part));
    let a = relation_admission(args);
    let b = comparison_shape(p.0,false,true);
    let n = relation_admission(args.push(e));
    lemma_shape_union_distrib(u0,part);
    assert(shape_union(part) =~= p.0.dom()) by {
        assert forall|v: int| #[trigger] shape_union(part).contains(v) == #[trigger] p.0.dom().contains(v) by {
            lemma_shape_union_member(part,v);
            if p.0.dom().contains(v) { assert(part.contains(p)); }
        };
    };
    assert(n.branch =~= a.branch.union(b.branch));
    lemma_nonempty_shapes_union(u0,part);
    lemma_nonempty_shapes_idem(u);
    assert(n.cmps =~= a.cmps.union(b.cmps));
    assert(n.mods =~= Set::<ScaledShape>::empty());
    assert(n.forced =~= Set::<Shape>::empty());
    n.cmps.lemma_map_union_commute(Set::<ScaledShape>::empty(),|x: ScaledShape| x.0);
    let keys0 = a.cmps.map(|x: ScaledShape| x.0);
    let keys1 = b.cmps.map(|x: ScaledShape| x.0);
    let keys = n.cmps.map(|x: ScaledShape| x.0);
    a.cmps.lemma_map_union_commute(b.cmps,|x: ScaledShape| x.0);
    assert(keys =~= keys0.union(keys1));
    if n.ok {
        assert(keys0.subset_of(keys));
        assert(keys1.subset_of(keys));
        vstd::set_lib::lemma_len_subset(keys0,keys);
        vstd::set_lib::lemma_len_subset(keys1,keys);
        assert forall|x: ScaledShape| #[trigger] a.cmps.contains(x) implies bounded_shape(x.0) by {
            assert(n.cmps.contains(x));
        };
        assert forall|x: ScaledShape| #[trigger] b.cmps.contains(x) implies bounded_shape(x.0) by {
            assert(n.cmps.contains(x));
        };
    }
    lemma_nonempty_shapes_idem(n.cmps);
    assert(nonempty_shapes(n.cmps) =~= n.cmps);
    assert(a.mods.union(b.mods) =~= Set::<ScaledShape>::empty());
    assert(a.forced.union(b.forced) =~= Set::<Shape>::empty());
    assert(merge_shapes(a,b,false) ==
        summary(a.ok && b.ok,n.cmps,Set::<ScaledShape>::empty(),Set::<Shape>::empty(),n.branch));
    assert(n == merge_shapes(a,b,false));
}

#[verifier::spinoff_prover]
fn lia_indexed_relation(args: &[ConstIntAffineExpr]) -> (out: Result<IndexedShapeSummary,LiaCompileError>)
    ensures out is Ok <==> relation_admission(args@).ok,
        out is Ok ==> out.unwrap().realizes(relation_admission(args@)),
{
    broadcast use vstd::set::group_set_lemmas;
    let mut i=0usize;
    let mut state=IndexedShapeSummary::new();
    proof {
        lemma_indexed_summary_empty(state);
        assert(args@.take(0) =~= Seq::<ConstIntAffineExpr>::empty());
        assert(relation_admission(args@.take(0)) == no_shapes(true)) by {
            let forms = args@.take(0).to_set().map(|e: ConstIntAffineExpr| (shape_of(e),1int));
            assert(forms =~= Set::<ScaledShape>::empty());
            assert(shape_union(forms) =~= Set::<int>::empty()) by {
                assert forall|v: int| !#[trigger] shape_union(forms).contains(v) by {
                    lemma_shape_union_member(forms,v);
                };
            };
        };
    }
    while i < args.len()
        invariant i <= args@.len(), state.realizes(relation_admission(args@.take(i as int))),
        decreases args@.len() - i,
    {
        let cur=&args[i];
        let ghost prior=relation_admission(args@.take(i as int));
        let ghost shape=shape_of(*cur);
        let ghost single=comparison_shape(shape,false,true);
        let ghost next=relation_admission(args@.take(i as int+1));
        proof {
            assert(args@.take(i as int+1) =~= args@.take(i as int).push(*cur));
            lemma_indexed_relation_push(args@.take(i as int),*cur);
            lemma_single_shape_summary_ok(shape,None);
        }
        let coeff=match checked_homogeneous_coefficients(cur,None) {
            Ok(coeff)=>coeff,
            Err(e)=>{
                proof {
                    lemma_indexed_relation_prefix(args@,i as int+1);
                    assert(!next.ok);
                }
                return Err(e);
            },
        };
        let row=lia_indexed_comparison_leaf(coeff,false,true,Ghost(shape));
        state=match lia_merge_indexed(state,row,false,Ghost(prior),Ghost(single)) {
            Ok(state)=>state,
            Err(e)=>{
                proof {
                    lemma_indexed_relation_prefix(args@,i as int+1);
                    assert(!next.ok);
                }
                return Err(e);
            },
        };
        i+=1;
    }
    assert(args@.take(i as int) =~= args@);
    Ok(state)
}

proof fn lemma_indexed_relation_prefix(args: Seq<ConstIntAffineExpr>, end: int)
    requires 0 <= end <= args.len(),
    ensures relation_admission(args).ok ==> relation_admission(args.take(end)).ok,
    decreases args.len(),
{
    if end == args.len() {
        assert(args.take(end) =~= args);
    } else {
        let rst = args.drop_last();
        assert(args =~= rst.push(args.last()));
        assert(args.take(end) =~= rst.take(end));
        lemma_indexed_relation_push(rst,args.last());
        lemma_indexed_relation_prefix(rst,end);
    }
}
spec fn indexed_dependent_moduli(s: IndexedShapeSummary, ids: Set<(usize,usize)>) -> Set<usize> {
    ids.filter(|p: (usize,usize)| coeff(s.flat.model@[p.1],0) != 0).map(|p: (usize,usize)| p.0)
}

proof fn lemma_indexed_moduli_insert(s: IndexedShapeSummary, ids: Set<(usize,usize)>, p: (usize,usize))
    ensures indexed_dependent_moduli(s,ids.insert(p)) ==
        if coeff(s.flat.model@[p.1],0) != 0 {
            indexed_dependent_moduli(s,ids).insert(p.0)
        } else { indexed_dependent_moduli(s,ids) },
{
    broadcast use vstd::set::group_set_lemmas;
    let keep = |p: (usize,usize)| coeff(s.flat.model@[p.1],0) != 0;
    let modulus = |p: (usize,usize)| p.0;
    if keep(p) {
        assert(ids.insert(p).filter(keep) =~= ids.filter(keep).insert(p));
        ids.filter(keep).lemma_set_map_insert_commute(p,modulus);
    } else {
        assert(ids.insert(p).filter(keep) =~= ids.filter(keep));
    }
}

#[verifier::spinoff_prover]
fn lia_collect_dependent_moduli(src: &IndexedShapeSummary) -> (out: BTreeSet<usize>)
    requires src.wf(),
    ensures out@ == indexed_dependent_moduli(*src,src.flat.congruences@),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut keys = src.flat.congruences.iter();
    let mut out = BTreeSet::new();
    proof {
        let n = keys.remaining().unref().to_set();
        assert(src.flat.congruences@.difference(n) =~= Set::<(usize,usize)>::empty());
        assert(indexed_dependent_moduli(*src,Set::<(usize,usize)>::empty()) =~= Set::<usize>::empty());
    }
    loop
        invariant src.wf(),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src.flat.congruences@),
            out@ == indexed_dependent_moduli(*src,src.flat.congruences@.difference(
                keys.remaining().unref().to_set())),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior = keys.remaining();
        let ghost prior_ids = prior.unref().to_set();
        let Some(p) = keys.next() else {
            assert(prior.unref() =~= Seq::<(usize,usize)>::empty());
            assert(prior_ids =~= Set::<(usize,usize)>::empty());
            assert(src.flat.congruences@.difference(prior_ids) =~= src.flat.congruences@);
            return out;
        };
        proof {
            let rem = keys.remaining();
            let todo = rem.unref().to_set();
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*p);
            assert(todo.subset_of(prior_ids));
            assert(prior_ids.contains(*p));
            assert(src.flat.congruences@.contains(*p));
            assert(src.rows@.dom().contains(p.1));
            let done = src.flat.congruences@.difference(prior_ids);
            assert(src.flat.congruences@.difference(todo) =~= done.insert(*p));
            lemma_indexed_moduli_insert(*src,done,*p);
        }
        let row = src.rows.get(&p.1).unwrap();
        let depends = row.contains_key(&0);
        proof {
            let s = exact_homogeneous_shape(row@);
            assert(s == src.flat.model@[p.1]);
            assert(s.dom().contains(0) == depends) by {
                if s.dom().contains(0) {
                    let k = choose|k: usize| #[trigger] row@.dom().contains(k) && k as int == 0;
                    assert(k == 0);
                }
            };
            assert(depends == (coeff(s,0) != 0));
        }
        if depends { out.insert(p.0); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dependent_period(
    s: IndexedShapeSummary, facts: Set<usize>, model: Admission,
)
    requires s.realizes(model), facts == indexed_dependent_moduli(s,s.flat.congruences@),
    ensures
        periods(model.mods.filter(|p: ScaledShape| coeff(p.0,0) != 0))
            == facts.fold(1int, |a: int,b: usize| a_lcm(a,shape_period_factor(b))),
{
    broadcast use vstd::set::group_set_lemmas;
    let ids = s.flat.congruences@;
    let data = model.mods.filter(|p: ScaledShape| coeff(p.0,0) != 0);
    let shapes = |p: (usize,usize)| (s.flat.model@[p.1],p.0 as int);
    let good = ids.filter(|p: (usize,usize)| coeff(s.flat.model@[p.1],0) != 0);
    let f = |p: ScaledShape| p.1;
    let g = |m: usize| shape_period_factor(m);
    let a = shape_lcm_fold(data,f);
    let b = shape_lcm_fold(facts,g);
    assert forall|m: usize| #[trigger] facts.contains(m) implies m>0 && g(m)==m as int && exists|p: ScaledShape|
        #[trigger] data.contains(p) && f(p)==m as int by {
        let p = choose|p: (usize,usize)| #[trigger] good.contains(p) && p.0==m;
        assert(ids.contains(p));
        assert(s.flat.footprint().mods.contains(shapes(p)));
        assert(data.contains(shapes(p)));
    };
    assert forall|p: ScaledShape| #[trigger] data.contains(p)
        implies f(p)>0 && f(p)<=usize::MAX && facts.contains(f(p) as usize) by {
        assert(s.flat.footprint().mods.contains(p));
        let id = choose|id: (usize,usize)| #[trigger] ids.contains(id) && shapes(id)==p;
        assert(good.contains(id));
        assert(facts.contains(id.0));
    };
    lemma_positive_set_lcm(data,f,a);
    lemma_positive_set_lcm(facts,g,b);
    vstd::arithmetic::div_mod::lemma_mod_self_0(a);
    vstd::arithmetic::div_mod::lemma_mod_self_0(b);
    lemma_shape_divides(a,a);
    lemma_shape_divides(b,b);
    assert forall|p: ScaledShape| #[trigger] data.contains(p) implies shape_divides(f(p),b) by {
        let m = f(p) as usize;
        assert(facts.contains(m) && g(m)==f(p));
    };
    assert forall|m: usize| #[trigger] facts.contains(m) implies shape_divides(g(m),a) by {
        let p = choose|p: ScaledShape| #[trigger] data.contains(p) && f(p)==m as int;
        assert(g(m)==f(p));
    };
    lemma_positive_set_lcm(data,f,b);
    lemma_positive_set_lcm(facts,g,a);
    lemma_shape_divides_le(a,b);
    lemma_shape_divides_le(b,a);
    lemma_periods_shape_lcm_fold(data);
    assert(a == b);
    let lh = |a:int,k:usize| a_lcm(a,g(k));
    let rh = |a:int,k:usize| a_lcm(a,shape_period_factor(k));
    assert(lh =~= rh);
    assert(b == facts.fold(1int,rh));
}

#[verifier::spinoff_prover]
fn lia_simple_indexed_project(
    src: &IndexedShapeSummary, scopes:&[BinderKind], nested:bool, Ghost(model): Ghost<Admission>, Ghost(b): Ghost<Seq<bool>>,
) -> (out: Result<Option<IndexedShapeSummary>,LiaCompileError>)
    requires src.realizes(model), admitted_shapes_wf(model), nested == b.contains(true),
        affine_binder_view(scopes@)==b,
    ensures
        out is Ok && out->Ok_0 is Some ==> out->Ok_0->0.realizes(project_shapes(model,b)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut vars = BTreeSet::new();
    lia_collect_indexed_vars(src,&mut vars);
    let ghost v = shape_union(model.cmps.union(model.mods));
    proof {
        lemma_indexed_vars_model(*src,model);
        assert(vars@ =~= indexed_vars_for(*src,src.rows@.dom()));
        assert(vars@.map(|n: usize| n as int) =~= v);
        assert(vars@.contains(0usize) == v.contains(0)) by {
            if v.contains(0) {
                let k = choose|k: usize| #[trigger] vars@.contains(k) && k as int == 0;
                assert(k==0);
            }
        };
    }
    if !vars.contains(&0) {
        let ans = lia_drop_indexed(src,false,Ghost(model));
        return Ok(Some(ans));
    }
    if src.branch.contains(&0) {
        proof {
            assert(src.branch_indices().contains(0));
            assert(model.branch.contains(0));
        }
        let moduli = lia_collect_dependent_moduli(src);
        let (period,_witness) = fold_bounded_shape_periods(&moduli);
        proof { lemma_dependent_period(*src,moduli@,model); }
        let Some(p) = period else { return Err(LiaCompileError::ModulusPeriodOverflow); };
        if 2*(p as u128)+1 > usize::MAX as u128 {
            assert(2*p+1>usize::MAX);
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        assert(_witness@ == p);
        assert(2*p+1<=usize::MAX);
    } else {
        assert(!model.branch.contains(0)) by {
            if model.branch.contains(0) {
                let k = choose|k: usize| #[trigger] src.branch@.contains(k) && k as int == 0;
                assert(k==0);
            }
        };
    }
    proof { lemma_indexed_symbolic_model(vars@,v,scopes@,b); }
    if !nested || !lia_has_indexed_symbolic_outer(&vars,scopes) {
        let out=IndexedShapeSummary::new();
        proof {
            lemma_indexed_summary_empty(out);
            assert(project_shapes(model,b) == no_shapes(true));
        }
        return Ok(Some(out));
    }
    if let Some(min) = lia_find_pivot_min(src) {
        proof {
            let forced = model.forced.filter(|a: Shape| coeff(a,0)!=0);
            assert(forced==dependent_force(*src,src.forced@));
            assert(forced.len()>0);
            assert(project_shapes(model,b)==pivot_project(model,dependent_comparisons(model.cmps),
                dependent_comparisons(model.mods),forced));
        }
        let out=lia_project_with_indexed_pivots(src,&min,Ghost(model))?;
        return Ok(Some(out));
    }
    Ok(None)
}
#[cfg(verus_keep_ghost)]
type SummarySource = (LiaQueryPlan,Seq<bool>);

enum SummaryFrame<'a> {
    Visit(&'a LiaQueryPlan,bool,Ghost<Seq<bool>>),
    Finish(&'a LiaQueryPlan,bool,Ghost<Seq<bool>>),
}

spec fn indexed_child_sources(node: LiaQueryPlan, mask: Seq<bool>) -> Seq<SummarySource> {
    match node {
        LiaQueryPlan::Adom(p) => seq![(*p,seq![false]+mask)],
        LiaQueryPlan::Project(p) => seq![(*p,seq![true]+mask)],
        LiaQueryPlan::Neg(p) | LiaQueryPlan::Prev(_,p) | LiaQueryPlan::Next(_,p)
            | LiaQueryPlan::Once(_,p) | LiaQueryPlan::Eventually(_,p) => seq![(*p,mask)],
        LiaQueryPlan::Conj(p,q) | LiaQueryPlan::Disj(p,q) | LiaQueryPlan::Since(_,p,q)
            | LiaQueryPlan::Until(_,p,q) => seq![(*p,mask),(*q,mask)],
        _ => Seq::empty(),
    }
}

spec fn indexed_resume(
    todo: Seq<SummaryFrame<'_>>, done: Seq<SummarySource>,
) -> Option<Seq<SummarySource>>
    decreases todo.len(),
{
    if todo.len()==0 { Some(done) } else {
        match todo.last() {
            SummaryFrame::Visit(q,_,mask) => indexed_resume(todo.drop_last(),done.push((*q,mask@))),
            SummaryFrame::Finish(q,_,mask) => {
                let need = indexed_child_sources(*q,mask@);
                if need.len()>0 && need.len()<=done.len() &&
                    need =~= done.skip((done.len()-need.len()) as int) {
                    indexed_resume(todo.drop_last(),done.take((done.len()-need.len()) as int).push((*q,mask@)))
                } else { None }
            },
        }
    }
}

spec fn indexed_summary_stack_wf(work: Seq<SummaryFrame<'_>>) -> bool {
    forall|i: int| 0<=i<work.len() ==> match #[trigger] work[i] {
        SummaryFrame::Visit(_,nested,mask) | SummaryFrame::Finish(_,nested,mask) =>
            nested == mask@.contains(true),
    }
}

spec fn indexed_frame_cost(f: SummaryFrame<'_>) -> nat {
    match f {
        SummaryFrame::Visit(q,_,_) => 2 * lia_arity_query_weight(*q),
        SummaryFrame::Finish(_,_,_) => 1,
    }
}

spec fn indexed_stack_cost(todo: Seq<SummaryFrame<'_>>) -> nat
    decreases todo.len(),
{
    if todo.len()==0 { 0 } else { indexed_stack_cost(todo.drop_last())+indexed_frame_cost(todo.last()) }
}

spec fn indexed_stack_realizes(values: Seq<IndexedShapeSummary>, sources: Seq<SummarySource>) -> bool {
    &&& values.len()==sources.len()
    &&& forall|i: int| 0<=i<values.len() ==> (#[trigger] values[i]).realizes(
        affine_summary(sources[i].0,sources[i].1))
}

proof fn lemma_indexed_stack_push(
    todo: Seq<SummaryFrame<'_>>, done: Seq<SummarySource>, f: SummaryFrame<'_>,
)
    ensures
        indexed_stack_cost(todo.push(f))==indexed_stack_cost(todo)+indexed_frame_cost(f),
        indexed_resume(todo.push(f),done) == match f {
            SummaryFrame::Visit(q,_,mask) => indexed_resume(todo,done.push((*q,mask@))),
            SummaryFrame::Finish(q,_,mask) => {
                let need = indexed_child_sources(*q,mask@);
                if need.len()>0 && need.len()<=done.len() &&
                    need =~= done.skip((done.len()-need.len()) as int) {
                    indexed_resume(todo,done.take((done.len()-need.len()) as int).push((*q,mask@)))
                } else { None }
            },
        },
{
    assert(todo.push(f).drop_last() =~= todo);
    assert(todo.push(f).last() == f);
}

proof fn lemma_indexed_unary_frames(
    todo: Seq<SummaryFrame<'_>>, done: Seq<SummarySource>, node: &LiaQueryPlan,
    mask: Seq<bool>, nested: bool, p: &LiaQueryPlan, pm: Seq<bool>, pn: bool,
)
    requires indexed_child_sources(*node,mask) =~= seq![(*p,pm)],
    ensures indexed_resume(
        todo.push(SummaryFrame::Finish(node,nested,Ghost(mask))).push(SummaryFrame::Visit(p,pn,Ghost(pm))),done)
        == indexed_resume(todo,done.push((*node,mask))),
        indexed_stack_cost(todo.push(SummaryFrame::Finish(node,nested,Ghost(mask))).push(
            SummaryFrame::Visit(p,pn,Ghost(pm))))
            == indexed_stack_cost(todo)+1+2*lia_arity_query_weight(*p),
{
    let f = SummaryFrame::Finish(node,nested,Ghost(mask));
    let visit = SummaryFrame::Visit(p,pn,Ghost(pm));
    let next = done.push((*p,pm));
    lemma_indexed_stack_push(todo.push(f),done,visit);
    lemma_indexed_stack_push(todo,next,f);
    assert(next.take(done.len() as int) =~= done);
    assert(next.skip(done.len() as int) =~= seq![(*p,pm)]);
}

proof fn lemma_indexed_binary_frames(
    todo: Seq<SummaryFrame<'_>>, done: Seq<SummarySource>, node: &LiaQueryPlan,
    mask: Seq<bool>, nested: bool, p: &LiaQueryPlan, q: &LiaQueryPlan,
)
    requires indexed_child_sources(*node,mask) =~= seq![(*p,mask),(*q,mask)],
    ensures indexed_resume(
        todo.push(SummaryFrame::Finish(node,nested,Ghost(mask))).push(
            SummaryFrame::Visit(q,nested,Ghost(mask))).push(
            SummaryFrame::Visit(p,nested,Ghost(mask))),done)
        == indexed_resume(todo,done.push((*node,mask))),
        indexed_stack_cost(todo.push(SummaryFrame::Finish(node,nested,Ghost(mask))).push(
            SummaryFrame::Visit(q,nested,Ghost(mask))).push(
            SummaryFrame::Visit(p,nested,Ghost(mask))))
            == indexed_stack_cost(todo)+1+2*lia_arity_query_weight(*p)+2*lia_arity_query_weight(*q),
{
    let f = SummaryFrame::Finish(node,nested,Ghost(mask));
    let pl = SummaryFrame::Visit(p,nested,Ghost(mask));
    let pr = SummaryFrame::Visit(q,nested,Ghost(mask));
    let l = done.push((*p,mask));
    let r = l.push((*q,mask));
    lemma_indexed_stack_push(todo.push(f).push(pr),done,pl);
    lemma_indexed_stack_push(todo.push(f),l,pr);
    lemma_indexed_stack_push(todo,r,f);
    assert(r.take(done.len() as int) =~= done);
    assert(r.skip(done.len() as int) =~= seq![(*p,mask),(*q,mask)]);
}

proof fn lemma_indexed_result_push(
    values: Seq<IndexedShapeSummary>, done: Seq<SummarySource>, out: IndexedShapeSummary,
    src: SummarySource,
)
    requires indexed_stack_realizes(values,done), out.realizes(affine_summary(src.0,src.1)),
    ensures indexed_stack_realizes(values.push(out),done.push(src)),
{
    let after=values.push(out);
    let sources=done.push(src);
    assert forall|i: int| 0<=i<after.len() implies (#[trigger] after[i]).realizes(
        affine_summary(sources[i].0,sources[i].1)) by {
        if i<values.len() { assert(after[i]==values[i] && sources[i]==done[i]); }
    };
}

proof fn lemma_indexed_result_pop(
    values: Seq<IndexedShapeSummary>, done: Seq<SummarySource>,
)
    requires indexed_stack_realizes(values,done), values.len()>0,
    ensures indexed_stack_realizes(values.drop_last(),done.drop_last()),
        values.last().realizes(affine_summary(done.last().0,done.last().1)),
{
    assert(values[values.len() as int-1]==values.last());
    assert forall|i:int| 0<=i<values.drop_last().len()
        implies (#[trigger] values.drop_last()[i]).realizes(
            affine_summary(done.drop_last()[i].0,done.drop_last()[i].1)) by {
        assert(values.drop_last()[i]==values[i] && done.drop_last()[i]==done[i]);
    };
}

proof fn lemma_indexed_mask_push(active: bool, b: Seq<bool>)
    ensures (seq![active]+b).contains(true) == (active || b.contains(true)),
{
    let next=seq![active]+b;
    if active { assert(next[0]==true); }
    if b.contains(true) {
        let i=choose|i:int| 0<=i<b.len() && #[trigger] b[i]==true;
        assert(next[i+1]==true);
    }
    if next.contains(true) {
        let i=choose|i:int| 0<=i<next.len() && #[trigger] next[i]==true;
        if i>0 { assert(b[i-1]==true); }
    }
}

#[verifier::spinoff_prover]
fn lia_try_indexed_shapes(root: &LiaQueryPlan, _binders: &[BinderKind]) -> (out: Option<IndexedShapeSummary>)
    requires !affine_binder_view(_binders@).contains(true),
    ensures out.is_some() ==> out.unwrap().realizes(affine_summary(*root,affine_binder_view(_binders@))),
{
    let ghost initial = _binders@;
    let ghost mask = affine_binder_view(initial);
    let mut scopes = lia_copy_indexed_binders(_binders);
    let ghost result = seq![(*root,mask)];
    let ghost mut done = Seq::<SummarySource>::empty();
    let mut values: Vec<IndexedShapeSummary> = Vec::new();
    let mut work = Vec::new();
    let first = SummaryFrame::Visit(root,false,Ghost(mask));
    proof {
        lemma_indexed_stack_push(work@,done,first);
        lemma_indexed_scope_frame_push(work@,initial,first);
        assert(initial+indexed_work_binders(work@) =~= initial);
        assert(indexed_work_masks_valid(work@.push(first),initial));
        assert(done.push((*root,mask)) =~= result);
    }
    work.push(first);
    while work.len()>0
        invariant
            result == seq![(*root,affine_binder_view(_binders@))],
            indexed_resume(work@,done) == Some(result),
            indexed_stack_realizes(values@,done),
            indexed_summary_stack_wf(work@),
            initial == _binders@,
            indexed_work_masks_valid(work@,initial),
            scopes@==initial+indexed_work_binders(work@),
        decreases indexed_stack_cost(work@),
    {
        let ghost prior_work=work@;
        let ghost prior_vals=values@;
        let ghost prior_done=done;
        let frame=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior_work =~= rest.push(frame));
            lemma_indexed_stack_push(rest,done,frame);
            lemma_indexed_scope_frame_push(rest,initial,frame);
            assert(indexed_work_masks_valid(rest,initial));
            assert(indexed_frame_mask(frame)==affine_binder_view(initial+indexed_work_binders(rest)));
            assert forall|i:int| 0<=i<rest.len() implies match #[trigger] rest[i] {
                SummaryFrame::Visit(_,nested,mask) | SummaryFrame::Finish(_,nested,mask) =>
                    nested == mask@.contains(true),
            } by { assert(rest[i]==prior_work[i]); }
            assert(indexed_summary_stack_wf(rest));
        }
        if let SummaryFrame::Finish(node,_,_) = &frame {
            if matches!(node,LiaQueryPlan::Adom(_)|LiaQueryPlan::Project(_)) {
                let _kind=scopes.pop().unwrap();
            }
        }
        proof { assert(scopes@ =~= initial+indexed_work_binders(rest)); }
        let (_node,_b,new_value) = match frame {
            SummaryFrame::Visit(node,nested,_mask) => {
                let ghost b=_mask@;
                let value=match node {
                    LiaQueryPlan::Atom(a)=>lia_indexed_atom(a,false,Ghost(b)).ok()?,
                    LiaQueryPlan::Tp(v)=>lia_indexed_tp(*v),
                    LiaQueryPlan::Rel{args,..}=>lia_indexed_relation(args).ok()?,
                    LiaQueryPlan::Neg(p) if matches!(&**p,LiaQueryPlan::Atom(ConstIntAtom::Cmp{op:CmpOp::Ne,..}))=>{
                        let LiaQueryPlan::Atom(a)=&**p else { unreachable!() };
                        lia_indexed_atom(a,true,Ghost(b)).ok()?
                    },
                    LiaQueryPlan::Neg(p) | LiaQueryPlan::Prev(_,p) | LiaQueryPlan::Next(_,p)
                        | LiaQueryPlan::Once(_,p) | LiaQueryPlan::Eventually(_,p)
                        | LiaQueryPlan::Adom(p) | LiaQueryPlan::Project(p) => {
                        let ghost bm = match node {
                            LiaQueryPlan::Adom(_) => seq![false]+b,
                            LiaQueryPlan::Project(_) => seq![true]+b,
                            _ => b,
                        };
                        let child_nested = nested || matches!(node,LiaQueryPlan::Project(_));
                        proof {
                            assert(indexed_child_sources(*node,b) =~= seq![(**p,bm)]);
                            assert(nested==b.contains(true));
                            match node {
                                LiaQueryPlan::Adom(_) => lemma_indexed_mask_push(false,b),
                                LiaQueryPlan::Project(_) => lemma_indexed_mask_push(true,b),
                                _ => {},
                            }
                            assert(child_nested==bm.contains(true));
                            lemma_indexed_unary_frames(rest,done,node,b,nested,p,bm,child_nested);
                            let f=SummaryFrame::Finish(node,nested,Ghost(b));
                            let v=SummaryFrame::Visit(p,child_nested,Ghost(bm));
                            lemma_indexed_scope_frame_push(rest,initial,f);
                            lemma_indexed_scope_frame_push(rest.push(f),initial,v);
                            match node {
                                LiaQueryPlan::Adom(_) => {
                                    lemma_indexed_binder_prepend(scopes@,BinderKind::Adom);
                                    assert(initial+indexed_work_binders(rest.push(f)) =~= scopes@.push(BinderKind::Adom));
                                },
                                LiaQueryPlan::Project(_) => {
                                    lemma_indexed_binder_prepend(scopes@,BinderKind::Project);
                                    assert(initial+indexed_work_binders(rest.push(f)) =~= scopes@.push(BinderKind::Project));
                                },
                                _ => {},
                            }
                            assert(indexed_work_masks_valid(rest.push(f).push(v),initial));
                        }
                        match node {
                            LiaQueryPlan::Adom(_) => scopes.push(BinderKind::Adom),
                            LiaQueryPlan::Project(_) => scopes.push(BinderKind::Project),
                            _ => {},
                        }
                        work.push(SummaryFrame::Finish(node,nested,Ghost(b)));
                        work.push(SummaryFrame::Visit(p,child_nested,Ghost(bm)));
                        continue;
                    },
                    LiaQueryPlan::Conj(p,q) | LiaQueryPlan::Disj(p,q)
                        | LiaQueryPlan::Since(_,p,q) | LiaQueryPlan::Until(_,p,q) => {
                        proof {
                            lemma_indexed_binary_frames(rest,done,node,b,nested,p,q);
                            let f=SummaryFrame::Finish(node,nested,Ghost(b));
                            let r=SummaryFrame::Visit(q,nested,Ghost(b));
                            let l=SummaryFrame::Visit(p,nested,Ghost(b));
                            lemma_indexed_scope_frame_push(rest,initial,f);
                            lemma_indexed_scope_frame_push(rest.push(f),initial,r);
                            lemma_indexed_scope_frame_push(rest.push(f).push(r),initial,l);
                        }
                        work.push(SummaryFrame::Finish(node,nested,Ghost(b)));
                        work.push(SummaryFrame::Visit(q,nested,Ghost(b)));
                        work.push(SummaryFrame::Visit(p,nested,Ghost(b)));
                        continue;
                    },
                };
                assert(value.realizes(affine_summary(*node,b)));
                assert(indexed_resume(rest,done.push((*node,b))) == Some(result));
                (node,Ghost(b),value)
            },
            SummaryFrame::Finish(node,nested,_mask)=>{
                let ghost b=_mask@;
                let ghost need=indexed_child_sources(*node,b);
                assert(need.len()>0 && need.len()<=done.len() &&
                    need =~= done.skip((done.len()-need.len()) as int));
                let rhs=values.pop().unwrap();
                let ghost child=done.last();
                assert(need.last()==child);
                let ghost r=affine_summary(child.0,child.1);
                proof {
                    lemma_indexed_result_pop(prior_vals,done);
                    done=done.drop_last();
                }
                let out=match node {
                    LiaQueryPlan::Conj(_p,_q) | LiaQueryPlan::Disj(_p,_q)
                        | LiaQueryPlan::Since(_,_p,_q) | LiaQueryPlan::Until(_,_p,_q)=>{
                        let left=values.pop().unwrap();
                        let is_disj=!matches!(node,LiaQueryPlan::Conj(_,_));
                        proof {
                            assert(child==(**_q,b));
                            assert(done.last()==(**_p,b));
                            lemma_indexed_result_pop(prior_vals.drop_last(),done);
                            done=done.drop_last();
                        }
                        if let LiaQueryPlan::Since(iv,..)|LiaQueryPlan::Until(iv,..)=node {
                            if !iv.is_well_formed() { return None; }
                        }
                        lia_merge_indexed(left,rhs,is_disj,Ghost(affine_summary(**_p,b)),Ghost(r)).ok()?
                    },
                    LiaQueryPlan::Adom(_p)=>{
                        proof {
                            assert(child==(**_p,seq![false]+b));
                            lemma_affine_shapes_wf(**_p,seq![false]+b);
                            lemma_drop_shape_keeps_valid(r,false);
                        }
                        let folded=lia_drop_indexed(&rhs,false,Ghost(r));
                        lia_clear_indexed(folded,true,Ghost(drop_shape_var(r,false)))
                    },
                    LiaQueryPlan::Project(_p)=>{
                        proof {
                            assert(child==(**_p,seq![true]+b));
                            lemma_affine_shapes_wf(**_p,seq![true]+b);
                        }
                        lia_simple_indexed_project(&rhs,&scopes,nested,Ghost(r),Ghost(b)).ok()??
                    },
                    LiaQueryPlan::Neg(_p) | LiaQueryPlan::Prev(_,_p) | LiaQueryPlan::Next(_,_p)
                        | LiaQueryPlan::Once(_,_p) | LiaQueryPlan::Eventually(_,_p) => {
                        proof {
                            assert(child==(**_p,b));
                            lemma_affine_shapes_wf(**_p,b);
                        }
                        if let LiaQueryPlan::Prev(iv,_)|LiaQueryPlan::Next(iv,_)
                            |LiaQueryPlan::Once(iv,_)|LiaQueryPlan::Eventually(iv,_)=node {
                            if !iv.is_well_formed() { return None; }
                        }
                        // A negated disequality is handled at Visit and keeps its equality.
                        if let LiaQueryPlan::Neg(p)=node {
                            if matches!(&**p,LiaQueryPlan::Atom(ConstIntAtom::Cmp{op:CmpOp::Ne,..})) {
                                return None;
                            }
                        }
                        let branch = !matches!(node,LiaQueryPlan::Prev(_,_)|LiaQueryPlan::Next(_,_));
                        lia_clear_indexed(rhs,branch,Ghost(r))
                    },
                    _=>unreachable!(),
                };
                proof {
                    let before_children = prior_done.take((prior_done.len()-need.len()) as int);
                    assert(done =~= before_children);
                    assert(indexed_resume(rest,before_children.push((*node,b))) == Some(result));
                }
                (node,Ghost(b),out)
            },
        };
        proof {
            lemma_indexed_result_push(values@,done,new_value,(*_node,_b@));
            assert(indexed_resume(work@,done.push((*_node,_b@))) == Some(result));
            done=done.push((*_node,_b@));
        }
        values.push(new_value);
    }
    assert(done==result);
    assert(values@.len()==1);
    values.pop()
}
proof fn lemma_indexed_scaled_divides(w:int,x:int,y:int)
    requires w>0,x>0,
    ensures shape_divides(w*x,w*y) == shape_divides(x,y),
{
    assert(w*x>0) by (nonlinear_arith) requires w>0,x>0;
    if shape_divides(w*x,w*y) {
        let q = choose|q:int| #[trigger] ((w*x)*q)==w*y;
        assert(x*q==y) by (nonlinear_arith) requires w>0,(w*x)*q==w*y;
        assert(shape_divides(x,y));
    }
    if shape_divides(x,y) {
        let q = choose|q:int| #[trigger] (x*q)==y;
        assert((w*x)*q==w*y) by (nonlinear_arith) requires x*q==y;
        assert(shape_divides(w*x,w*y));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_scale_lcm(w:int,a:int,b:int)
    requires w>0,a>0,b>0,
    ensures a_lcm(w*a,w*b) == w*a_lcm(a,b),
{
    let l=a_lcm(w*a,w*b);
    let same=a_lcm(a,b);
    let prod=w*same;
    assert(w*a>0 && w*b>0) by (nonlinear_arith) requires w>0,a>0,b>0;
    lemma_positive_shape_lcm_divides(w*a,w*b,prod);
    lemma_positive_shape_lcm_divides(a,b,same);
    lemma_indexed_scaled_divides(w,a,same);
    lemma_indexed_scaled_divides(w,b,same);
    assert(shape_divides(l,prod));
    assert(w*a==w*a);
    assert(shape_divides(w,w*a));
    lemma_shape_divides_trans(w,w*a,l);
    lemma_shape_divides(w,l);
    let t=l/w;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l,w);
    assert(l==w*t);
    assert(t>0) by (nonlinear_arith) requires l>0,w>0,l==w*t;
    lemma_indexed_scaled_divides(w,a,t);
    lemma_indexed_scaled_divides(w,b,t);
    lemma_positive_shape_lcm_divides(a,b,t);
    lemma_indexed_scaled_divides(w,same,t);
    assert(shape_divides(prod,l));
    assert(prod>0) by (nonlinear_arith) requires prod==w*same,w>0,same>0;
    lemma_shape_divides_le(l,prod);
    lemma_shape_divides_le(prod,l);
}

proof fn lemma_indexed_gcd_denominator(a:int,b:int,d:int)
    requires a>0,b>0,d>0,shape_divides(d,b),shape_divides(a_gcd(a,b),d),
    ensures a_gcd(a,b)==a_gcd(a,d),
{
    let r = a_gcd(a,b);
    let s = a_gcd(a,d);
    lemma_positive_shape_gcd_divides(a,b,s);
    lemma_positive_shape_gcd_divides(a,d,r);
    lemma_shape_divides_trans(s,d,b);
    lemma_shape_divides_le(s,r);
    lemma_shape_divides_le(r,s);
}

proof fn lemma_indexed_lcm_product(a:int,b:int)
    requires a>0,b>0,
    ensures a_lcm(a,b) * a_gcd(a,b) == a*b,
{
    let g=a_gcd(a,b);
    lemma_gcd_nonnegative(a,b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a,g);
    assert(a_lcm(a,b)==(a/g)*b);
    assert(((a/g)*b)*g==a*b) by (nonlinear_arith) requires a==(a/g)*g;
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_lcm_clamp(a:int,b:int,c:int)
    requires a>0,b>0,c>0,
    ensures a_gcd(a_lcm(a,b),c) == a_lcm(a_gcd(a,c),a_gcd(b,c)),
{
    let u=a_gcd(a,c);
    let v=a_gcd(b,c);
    let d=a_lcm(u,v);
    let w=a_lcm(a,b);
    let g=a_gcd(w,c);
    lemma_positive_shape_gcd_divides(a,c,1);
    lemma_positive_shape_gcd_divides(b,c,1);
    lemma_positive_shape_lcm_divides(u,v,c);
    lemma_positive_shape_lcm_divides(a,b,w);
    lemma_shape_divides_trans(u,a,w);
    lemma_shape_divides_trans(v,b,w);
    lemma_positive_shape_lcm_divides(u,v,w);
    lemma_positive_shape_gcd_divides(w,c,d);
    assert(shape_divides(d,g));
    lemma_indexed_gcd_denominator(a,c,d);
    lemma_indexed_gcd_denominator(b,c,d);

    let ac=a_lcm(a,c);
    let bc=a_lcm(b,c);
    let ad=a_lcm(a,d);
    let bd=a_lcm(b,d);
    lemma_positive_shape_lcm_divides(a,c,ac);
    lemma_positive_shape_lcm_divides(b,c,bc);
    lemma_positive_shape_lcm_divides(a,d,ad);
    lemma_positive_shape_lcm_divides(b,d,bd);
    lemma_shape_divides(c,ac);
    lemma_shape_divides(c,bc);
    lemma_shape_divides(d,ad);
    lemma_shape_divides(d,bd);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ac,c);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bc,c);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ad,d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bd,d);
    let pa=ac/c;
    let pb=bc/c;
    let qa=ad/d;
    let qb=bd/d;
    assert(ac==c*pa && bc==c*pb && ad==d*qa && bd==d*qb);
    assert(pa>0 && pb>0 && qa>0 && qb>0) by (nonlinear_arith)
        requires ac==c*pa,bc==c*pb,ad==d*qa,bd==d*qb,c>0,d>0,ac>0,bc>0,ad>0,bd>0;
    lemma_indexed_lcm_product(a,c);
    lemma_indexed_lcm_product(a,d);
    lemma_indexed_lcm_product(b,c);
    lemma_indexed_lcm_product(b,d);
    assert(pa*u==a) by (nonlinear_arith) requires c>0,ac==c*pa,ac*u==a*c;
    assert(qa*u==a) by (nonlinear_arith) requires d>0,ad==d*qa,ad*u==a*d;
    assert(pa==qa) by (nonlinear_arith) requires u>0,pa*u==a,qa*u==a;
    assert(pb*v==b) by (nonlinear_arith) requires c>0,bc==c*pb,bc*v==b*c;
    assert(qb*v==b) by (nonlinear_arith) requires d>0,bd==d*qb,bd*v==b*d;
    assert(pb==qb) by (nonlinear_arith) requires v>0,pb*v==b,qb*v==b;
    let l=a_lcm(pa,pb);
    lemma_indexed_scale_lcm(c,pa,pb);
    lemma_indexed_scale_lcm(d,pa,pb);
    lemma_positive_shape_lcm_divides(pa,pb,1);
    assert(a_lcm(ac,bc)==c*l && a_lcm(ad,bd)==d*l);
    lemma_positive_lcm_dup(a,b,c);
    lemma_positive_lcm_dup(a,b,d);
    assert(a_lcm(w,c)==c*l && a_lcm(w,d)==d*l);
    lemma_indexed_lcm_product(w,c);
    lemma_indexed_lcm_product(w,d);
    let gd=a_gcd(w,d);
    lemma_positive_shape_gcd_divides(w,d,1);
    assert(gd==d) by {
        lemma_positive_shape_gcd_divides(w,d,d);
        vstd::arithmetic::div_mod::lemma_mod_self_0(d);
        lemma_shape_divides(d,d);
        lemma_shape_divides_le(gd,d);
        lemma_shape_divides_le(d,gd);
    };
    let wc=a_lcm(w,c);
    let wd=a_lcm(w,d);
    assert(l*g==w) by (nonlinear_arith) requires c>0,wc==c*l,wc*g==w*c;
    assert(l*gd==w) by (nonlinear_arith) requires d>0,wd==d*l,wd*gd==w*d;
    assert(g==gd) by (nonlinear_arith) requires l>0,l*g==w,l*gd==w;
}

proof fn lemma_positive_lcm_dup(a:int,b:int,c:int)
    requires a>0,b>0,c>0,
    ensures a_lcm(a_lcm(a,c),a_lcm(b,c)) == a_lcm(a_lcm(a,b),c),
{
    let lhs=a_lcm(a_lcm(a,c),a_lcm(b,c));
    let rhs=a_lcm(a_lcm(a,b),c);
    lemma_positive_shape_lcm_divides(a,b,rhs);
    lemma_positive_shape_lcm_divides(a_lcm(a,b),c,rhs);
    lemma_shape_divides_trans(a,a_lcm(a,b),rhs);
    lemma_shape_divides_trans(b,a_lcm(a,b),rhs);
    lemma_positive_shape_lcm_divides(a,c,rhs);
    lemma_positive_shape_lcm_divides(b,c,rhs);
    lemma_positive_shape_lcm_divides(a_lcm(a,c),a_lcm(b,c),rhs);
    lemma_positive_shape_lcm_divides(a_lcm(a,c),a_lcm(b,c),lhs);
    lemma_shape_divides_trans(a,a_lcm(a,c),lhs);
    lemma_shape_divides_trans(b,a_lcm(b,c),lhs);
    lemma_shape_divides_trans(c,a_lcm(a,c),lhs);
    lemma_positive_shape_lcm_divides(a,b,lhs);
    lemma_positive_shape_lcm_divides(a_lcm(a,b),c,lhs);
    lemma_shape_divides_le(lhs,rhs);
    lemma_shape_divides_le(rhs,lhs);
}
#[verifier::spinoff_prover]
proof fn lemma_indexed_clamp_keys_lcm(s: Shape, ks: Set<int>, a:int,b:int)
    requires ks.subset_of(s.dom()),a>0,b>0,
    ensures shape_clamp_on_keys(s,ks,a_lcm(a,b)) ==
        a_lcm(shape_clamp_on_keys(s,ks,a),shape_clamp_on_keys(s,ks,b)),
    decreases ks.len(),
{
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert, is_fun_commutative};
    broadcast use vstd::set::group_set_lemmas;
    let op = |n:int,k:int| a_gcd(n,s[k]);
    let c = a_lcm(a,b);
    lemma_positive_shape_lcm_divides(a,b,1);
    assert forall|acc:int,x:int,y:int| #[trigger] op(op(acc,x),y)==op(op(acc,y),x) by {
        lemma_shape_gcd_permute(acc,s[x],s[y]);
    };
    assert(is_fun_commutative(op));
    if ks.len()==0 {
        assert(ks.to_iset() =~= vstd::iset::ISet::<int>::empty());
        lemma_fold_empty(a,op);
        lemma_fold_empty(b,op);
        lemma_fold_empty(c,op);
    } else {
        let k=ks.choose();
        assert(ks.contains(k));
        let tail=ks.remove(k);
        assert(tail.subset_of(s.dom()));
        assert(tail.to_iset().insert(k) =~= ks.to_iset());
        lemma_indexed_clamp_keys_lcm(s,tail,a,b);
        let la=shape_clamp_on_keys(s,tail,a);
        let lb=shape_clamp_on_keys(s,tail,b);
        let lc=shape_clamp_on_keys(s,tail,c);
        lemma_shape_clamp_divides(s,tail,a,1);
        lemma_shape_clamp_divides(s,tail,b,1);
        lemma_shape_clamp_divides(s,tail,c,1);
        lemma_fold_insert(tail.to_iset(),a,op,k);
        lemma_fold_insert(tail.to_iset(),b,op,k);
        lemma_fold_insert(tail.to_iset(),c,op,k);
        if s[k]!=0 {
            let p=a_abs(s[k]);
            assert(p>0);
            lemma_shape_gcd_sign(la,s[k]);
            lemma_shape_gcd_sign(lb,s[k]);
            lemma_shape_gcd_sign(lc,s[k]);
            lemma_indexed_lcm_clamp(la,lb,p);
        } else {
            assert(a_gcd(la,s[k])==la);
            assert(a_gcd(lb,s[k])==lb);
            assert(a_gcd(lc,s[k])==lc);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_weighted_clamp_lcm(source:Set<ScaledShape>, w:int, into:Shape)
    requires w>0,source.len()>0,positive_cmp_scales(source),
    ensures clamped_scale(into,w*shape_lcm_fold(source,cmp_scale_factor()))
        == shape_lcm_fold(source,|x: ScaledShape| clamped_scale(into,w*x.1)),
    decreases source.len(),
{
    use vstd::iset::fold::{lemma_fold_insert, is_fun_commutative};
    broadcast use vstd::set::group_set_lemmas;
    let f=cmp_scale_factor();
    let g=|x: ScaledShape| clamped_scale(into,w*x.1);
    let raw=shape_lcm_fold(source,f);
    let exact=shape_lcm_fold(source,g);
    let x=source.choose();
    assert(source.contains(x));
    let tail=source.remove(x);
    assert(tail.to_iset().insert(x) =~= source.to_iset());
    if tail.len()==0 {
        assert(tail =~= Set::<ScaledShape>::empty());
        assert(source =~= set![x]);
        assert(w*x.1>0) by (nonlinear_arith) requires w>0,x.1>0;
        lemma_clamped_scale_valid(into,w*x.1);
        lemma_positive_singleton_lcm(x,f);
        lemma_positive_singleton_lcm(x,g);
    } else {
        assert forall|v: ScaledShape| #[trigger] tail.contains(v) implies v.1>0 by {
            assert(source.contains(v));
        };
        lemma_indexed_weighted_clamp_lcm(tail,w,into);
        let opname = |n:int,p:ScaledShape| a_lcm(n,f(p));
        let scaled_op = |n:int,p:ScaledShape| a_lcm(n,g(p));
        assert forall|acc:int,a:ScaledShape,b:ScaledShape|
            #[trigger] opname(opname(acc,a),b) == opname(opname(acc,b),a) by {
            lemma_shape_lcm_permute(acc,f(a),f(b));
        };
        assert forall|acc:int,a:ScaledShape,b:ScaledShape|
            #[trigger] scaled_op(scaled_op(acc,a),b) == scaled_op(scaled_op(acc,b),a) by {
            lemma_shape_lcm_permute(acc,g(a),g(b));
        };
        assert(is_fun_commutative(opname) && is_fun_commutative(scaled_op));
        lemma_fold_insert(tail.to_iset(),1int,opname,x);
        lemma_fold_insert(tail.to_iset(),1int,scaled_op,x);
        let sub=shape_lcm_fold(tail,f);
        lemma_positive_set_lcm(tail,f,1);
        assert(w*sub>0 && w*x.1>0) by (nonlinear_arith) requires w>0,sub>0,x.1>0;
        assert(raw == a_lcm(sub,x.1));
        lemma_indexed_scale_lcm(w,sub,x.1);
        assert(w*raw==a_lcm(w*sub,w*x.1));
        lemma_positive_shape_lcm_divides(w*sub,w*x.1,1);
        lemma_indexed_clamp_keys_lcm(into,into.dom(),w*sub,w*x.1);
        assert(shape_clamp_on_keys(into,into.dom(),w*raw)==clamped_scale(into,w*raw));
        assert(shape_clamp_on_keys(into,into.dom(),w*sub)==clamped_scale(into,w*sub));
        assert(shape_clamp_on_keys(into,into.dom(),w*x.1)==g(x));
    }
}
proof fn lemma_indexed_zero_coefficient(a: Map<usize,ExactInt>)
    requires exact_shape_map_nonzero(a),
    ensures coeff(exact_homogeneous_shape(a),0) == int_native_coeffs(a,0),
        (coeff(exact_homogeneous_shape(a),0) != 0) == a.dom().contains(0usize),
{
    let s = exact_homogeneous_shape(a);
    assert(s.dom().contains(0) == a.dom().contains(0usize)) by {
        if s.dom().contains(0) {
            let k = choose|k: usize| #[trigger] a.dom().contains(k) && k as int == 0;
            assert(k == 0);
        }
    };
}

struct IndexedPivotRow {
    abs: ExactInt,
    rhs: BTreeMap<usize,ExactInt>,
}

impl IndexedPivotRow {
    spec fn models(self,shape:Shape) -> bool {
        &&& self.abs.view_int() == a_abs(coeff(shape,0))
        &&& self.abs.view_int() > 0
        &&& exact_homogeneous_shape(self.rhs@)==pivot_rhs(shape)
        &&& exact_shape_map_nonzero(self.rhs@)
    }
}

#[verifier::spinoff_prover]
fn lia_make_indexed_pivot(row: &BTreeMap<usize,ExactInt>)
    -> (out: IndexedPivotRow)
    requires
        exact_shape_map_nonzero(row@),
        coeff(exact_homogeneous_shape(row@),0)!=0,
        bounded_shape(exact_homogeneous_shape(row@)),
    ensures out.models(exact_homogeneous_shape(row@)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let ghost shape = exact_homogeneous_shape(row@);
    proof { lemma_indexed_zero_coefficient(row@); }
    let lead=row.get(&0).unwrap();
    let abs=lead.abs_int();
    let tail=exact_shape_shift(row);
    let factor=if lead.is_positive() {ExactInt::from_i64(-1)} else {ExactInt::one()};
    let empty=BTreeMap::new();
    proof {
        lemma_affine_tail_bounded(shape);
        assert(exact_homogeneous_shape(empty@) =~= Map::<int,int>::empty());
        let target = pivot_rhs(shape);
        let source = tail_shape(shape);
        assert forall|k: int| #[trigger] target.dom().contains(k) implies a_abs(target[k])<=i128::MAX by {
            lemma_combine_shape_coeff(source,Map::empty(),factor.view_int(),0,k);
            assert(source.dom().contains(k));
            assert(a_abs(target[k]) == a_abs(source[k]));
        };
        assert(bounded_shape(target));
    }
    let rhs=exact_shape_combine(&tail,&empty,&factor,&ExactInt::zero()).unwrap();
    IndexedPivotRow{abs,rhs}
}

#[verifier::spinoff_prover]
fn lia_indexed_pivot_image(
    pivot:&IndexedPivotRow, other:&BTreeMap<usize,ExactInt>, Ghost(candidate):Ghost<Shape>,
) -> (out: Result<(BTreeMap<usize,ExactInt>,ExactInt),LiaCompileError>)
    requires pivot.models(candidate), exact_shape_map_nonzero(other@),
        coeff(exact_homogeneous_shape(other@),0)!=0,
    ensures
        out is Ok <==> bounded_shape(pivot_result(candidate,exact_homogeneous_shape(other@))),
        out is Ok ==> exact_shape_map_nonzero(out.unwrap().0@)
            && exact_homogeneous_shape(out.unwrap().0@)==pivot_result(candidate,exact_homogeneous_shape(other@))
            && out.unwrap().1.view_int()==a_abs(coeff(candidate,0)) /
                a_gcd(a_abs(coeff(candidate,0)),coeff(exact_homogeneous_shape(other@),0))
            && out.unwrap().1.view_int()>0,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let ghost shape=exact_homogeneous_shape(other@);
    proof { lemma_indexed_zero_coefficient(other@); }
    let value=other.get(&0).unwrap();
    let gcd=exact_shape_gcd(value,&pivot.abs);
    proof {
        let c=pivot.abs.view_int();
        let d=value.view_int();
        lemma_shape_gcd_sign(d,c);
        lemma_shape_gcd_sign(c,d);
        lemma_shape_nonnegative_gcd_divides(a_abs(d),c,1);
        // Existing gcd symmetry is proved from the pair's divisibility relation.
        lemma_indexed_gcd_commutes(c,a_abs(d));
        let g=gcd.view_int();
        assert(g==a_gcd(c,d) && g>0);
        lemma_shape_divides(g,c);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c,g);
        assert(c==g*(c/g));
        assert(c/g>0) by (nonlinear_arith) requires c>0,g>0,c==g*(c/g);
    }
    let factor=exact_positive_quotient(&pivot.abs,&gcd);
    let signed=exact_positive_quotient(value,&gcd);
    let tail=exact_shape_shift(other);
    let image=exact_shape_combine(&pivot.rhs,&tail,&signed,&factor)?;
    Ok((image,factor))
}

proof fn lemma_indexed_gcd_commutes(a:int,b:int)
    requires a>0,b>0,
    ensures a_gcd(a,b)==a_gcd(b,a),
{
    let g=a_gcd(a,b);
    let h=a_gcd(b,a);
    lemma_positive_shape_gcd_divides(a,b,h);
    lemma_positive_shape_gcd_divides(b,a,g);
    lemma_shape_divides_le(g,h);
    lemma_shape_divides_le(h,g);
}

#[verifier::spinoff_prover]
fn lia_indexed_scaled_tail(row:&BTreeMap<usize,ExactInt>, period:&ExactInt)
    -> (out: Result<(BTreeMap<usize,ExactInt>,ExactInt),LiaCompileError>)
    requires exact_shape_map_nonzero(row@), period.view_int()>0,
        coeff(exact_homogeneous_shape(row@),0)!=0,
        shape_divides(a_abs(coeff(exact_homogeneous_shape(row@),0)),period.view_int()),
    ensures
        out is Ok <==> bounded_shape(scaled_tail(exact_homogeneous_shape(row@),period.view_int())),
        out is Ok ==> exact_shape_map_nonzero(out.unwrap().0@)
            && exact_homogeneous_shape(out.unwrap().0@)==scaled_tail(exact_homogeneous_shape(row@),period.view_int())
            && out.unwrap().1.view_int()==period.view_int()/a_abs(coeff(exact_homogeneous_shape(row@),0))
            && out.unwrap().1.view_int()>0,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { lemma_indexed_zero_coefficient(row@); }
    let lead = row.get(&0).unwrap();
    let abs=lead.abs_int();
    let quota=exact_positive_quotient(period,&abs);
    proof {
        let p=period.view_int();
        let c=abs.view_int();
        lemma_shape_divides(c,p);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p,c);
        assert(p==c*(p/c));
        assert(p/c>0) by (nonlinear_arith) requires p>0,c>0,p==c*(p/c);
    }
    let weight=if lead.is_negative() {quota.neg()} else {quota.clone_int()};
    let shifted=exact_shape_shift(row);
    let ghost source=exact_homogeneous_shape(row@);
    assert(combine_shape(weight.view_int(),tail_shape(source),0,Map::empty())
        == scaled_tail(source,period.view_int()));
    let empty=BTreeMap::new();
    assert(exact_homogeneous_shape(empty@) =~= Map::<int,int>::empty());
    let scaled=exact_shape_combine(&shifted,&empty,&weight,&ExactInt::zero())?;
    Ok((scaled,quota))
}
spec fn admitted_pivot_comparisons(candidate: ScaledShape, cmps: Set<ScaledShape>) -> Set<ScaledShape> {
    nonempty_shapes(cmps.map(|x: ScaledShape| {
        let v = pivot_result(candidate.0,x.0);
        (v,clamped_scale(v,candidate.1*x.1))
    }))
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_pivot_compare_group(
    prior: Set<ScaledShape>, source: Set<ScaledShape>, candidate: ScaledShape, row: Shape,
)
    requires positive_cmp_scales(prior), positive_cmp_scales(source), candidate.1>0,
        scaled_cmp_items(source,row).len()>0,
    ensures ({
        let sub=pivot_result(candidate.0,row);
        let group=scaled_cmp_items(source,row);
        let out=admitted_pivot_comparisons(candidate,group);
        &&& comparison_scales_agree(admitted_cmp_insert(prior,sub,candidate.1*cmp_scale_of(source,row)),
                prior.union(out))
        &&& cmp_scales_divide_rows(out)
        &&& positive_cmp_scales(prior.union(out))
    }),
{
    broadcast use vstd::set::group_set_lemmas;
    let group=scaled_cmp_items(source,row);
    let dst=admitted_pivot_comparisons(candidate,group);
    let sub=pivot_result(candidate.0,row);
    let w=candidate.1;
    let f=|x: ScaledShape| (sub,clamped_scale(sub,w*x.1));
    let g=|x: ScaledShape| {
        let v=pivot_result(candidate.0,x.0);
        (v,clamped_scale(v,w*x.1))
    };
    assert forall|x: ScaledShape| #[trigger] group.contains(x) implies f(x)==g(x) by {};
    assert(group.map(g) =~= group.map(f)) by {
        assert forall|z: ScaledShape| #[trigger] group.map(g).contains(z)
            == #[trigger] group.map(f).contains(z) by {
            if group.map(g).contains(z) {
                let x=choose|x: ScaledShape| #[trigger] group.contains(x) && g(x)==z;
                assert(f(x)==z);
            }
            if group.map(f).contains(z) {
                let x=choose|x: ScaledShape| #[trigger] group.contains(x) && f(x)==z;
                assert(g(x)==z);
            }
        };
    };
    if sub.len()==0 {
        assert(dst =~= Set::<ScaledShape>::empty()) by {
            assert forall|z: ScaledShape| !#[trigger] dst.contains(z) by {
                if dst.contains(z) {
                    let x=choose|x: ScaledShape| #[trigger] group.contains(x) && f(x)==z;
                    assert(z.0==sub);
                }
            };
        };
        assert(prior.union(dst) =~= prior);
    } else {
        assert(dst =~= group.map(f)) by {
            assert forall|z: ScaledShape| #[trigger] group.map(f).contains(z)
                implies nonempty_shapes(group.map(f)).contains(z) by {
                let x=choose|x: ScaledShape| #[trigger] group.contains(x) && f(x)==z;
                assert(z.0==sub);
            };
        };
        let one=group.choose();
        assert(group.contains(one) && dst.contains(f(one)));
        assert(dst.len()>0);
        assert forall|y: ScaledShape| #[trigger] dst.contains(y)
            implies y.0==sub && y.1>0 && forall|i: int| #[trigger] y.0.dom().contains(i)
                ==> shape_divides(y.1,y.0[i]) by {
            let x=choose|x: ScaledShape| #[trigger] group.contains(x) && f(x)==y;
            assert(source.contains(x));
            assert(w*x.1>0) by (nonlinear_arith) requires w>0,x.1>0;
            lemma_clamped_scale_valid(sub,w*x.1);
        };
        assert forall|x: ScaledShape| #[trigger] group.contains(x)
            implies cmp_scale_factor()(f(x))>0 by {
            assert(dst.contains(f(x)));
        };
        assert(scaled_cmp_items(dst,sub) =~= dst);
        assert(positive_cmp_scales(group)) by {
            assert forall|x: ScaledShape| #[trigger] group.contains(x) implies x.1>0 by {
                assert(source.contains(x));
            };
        };
        let merged = |x: ScaledShape| cmp_scale_factor()(f(x));
        let scaled = |x: ScaledShape| clamped_scale(sub,w*x.1);
        assert(merged =~= scaled);
        lemma_positive_lcm_image(group,f,cmp_scale_factor());
        assert(shape_lcm_fold(group,scaled)==shape_lcm_fold(dst,cmp_scale_factor()));
        lemma_indexed_weighted_clamp_lcm(group,w,sub);
        let clamp=clamped_scale(sub,w*cmp_scale_of(source,row));
        assert(clamp==cmp_scale_of(dst,sub));
        lemma_cmp_group_aggregate(prior,dst,sub);
        lemma_cmp_scale_divides_glyph(dst,sub);
        lemma_clamped_scale_preserves_valid(sub,clamp);
        assert(admitted_cmp_insert(prior,sub,w*cmp_scale_of(source,row)) ==
            admitted_cmp_insert(prior,sub,cmp_scale_of(dst,sub)));
    }
}

#[verifier::spinoff_prover]
fn lia_insert_pivot_comparison(
    state: &mut IndexedShapeSummary,
    pivot: &IndexedPivotRow, other: &BTreeMap<usize,ExactInt>, pivot_scale: &ExactInt, other_scale: &ExactInt,
    Ghost(p): Ghost<(Shape,int)>, Ghost(prior): Ghost<Set<ScaledShape>>, Ghost(source): Ghost<Set<ScaledShape>>,
) -> (out: Result<(),LiaCompileError>)
    requires old(state).wf(), pivot.models(p.0), pivot_scale.view_int()==p.1, p.1>0,
        exact_shape_map_nonzero(other@), coeff(exact_homogeneous_shape(other@),0)!=0,
        indexed_comparison_scales(*old(state),prior), cmp_scales_divide_rows(source),
        other_scale.view_int()==cmp_scale_of(source,exact_homogeneous_shape(other@)),
        scaled_cmp_items(source,exact_homogeneous_shape(other@)).len()>0,
    ensures
        out is Ok <==> bounded_shape(pivot_result(p.0,exact_homogeneous_shape(other@))),
        out is Ok ==> final(state).wf() &&
            indexed_comparison_scales(*final(state),prior.union(admitted_pivot_comparisons(p,
                scaled_cmp_items(source,exact_homogeneous_shape(other@))))),
        out is Ok ==> final(state).flat.footprint().mods==old(state).flat.footprint().mods
            && final(state).branch_indices()==old(state).branch_indices()
            && final(state).forced_shapes()==old(state).forced_shapes(),
{
    let ghost start = *state;
    let ghost row=exact_homogeneous_shape(other@);
    let (shape,_)=lia_indexed_pivot_image(pivot,other,Ghost(p.0))?;
    let raw = pivot_scale.mul(other_scale);
    proof {
        lemma_cmp_scale_divides_glyph(source,row);
        assert(raw.view_int()>0) by (nonlinear_arith)
            requires raw.view_int()==pivot_scale.view_int()*other_scale.view_int(),
                pivot_scale.view_int()>0,other_scale.view_int()>0;
    }
    lia_indexed_cmp_insert(state,shape,&raw,Ghost(prior))?;
    proof {
        lemma_indexed_pivot_compare_group(prior,source,p,row);
        lemma_indexed_compare_retarget(*state,admitted_cmp_insert(prior,pivot_result(p.0,row),raw.view_int()),
            prior.union(admitted_pivot_comparisons(p,scaled_cmp_items(source,row))));
        assert(state.forced_shapes() =~= start.forced_shapes()) by {
            assert(state.forced@==start.forced@);
            assert forall|k: usize| #[trigger] state.forced@.contains(k)
                implies state.flat.model@[k]==start.flat.model@[k] by {
                assert(start.flat.model@.dom().contains(k));
            };
        };
    }
    Ok(())
}
spec fn admitted_pivot_modulus(candidate: Shape, row: Shape, modulus: int) -> int {
    let c = a_abs(coeff(candidate,0));
    let g = a_gcd(c,coeff(row,0));
    (c/g)*modulus
}

spec fn pivot_modulus_accepts(candidate: Shape, row: Shape, modulus: int) -> bool {
    &&& admitted_pivot_modulus(candidate,row,modulus) <= MAX_LIA_ENUM_PERIOD
    &&& bounded_shape(pivot_result(candidate,row))
}

#[verifier::spinoff_prover]
fn lia_insert_pivot_congruence(
    state: &mut IndexedShapeSummary,
    pivot: &IndexedPivotRow, other: &BTreeMap<usize,ExactInt>, modulus: usize,
    Ghost(p): Ghost<Shape>, Ghost(cmps): Ghost<Set<ScaledShape>>,
) -> (out: Result<(),LiaCompileError>)
    requires old(state).wf(), pivot.models(p), modulus>0, exact_shape_map_nonzero(other@),
        coeff(exact_homogeneous_shape(other@),0)!=0, indexed_comparison_scales(*old(state),cmps),
    ensures
        out is Ok <==> pivot_modulus_accepts(p,exact_homogeneous_shape(other@),modulus as int),
        out is Ok ==> final(state).wf()
            && indexed_comparison_scales(*final(state),cmps)
            && final(state).branch_indices()==old(state).branch_indices()
            && final(state).forced_shapes()==old(state).forced_shapes(),
        out is Ok ==> ({
            let row = exact_homogeneous_shape(other@);
            let f = pivot_result(p,row);
            let m = admitted_pivot_modulus(p,row,modulus as int);
            final(state).flat.footprint().mods == nonempty_shapes(old(state).flat.footprint().mods.insert((f,m)))
        }),
{
    broadcast use vstd::set::group_set_lemmas;
    let ghost before=*state;
    let ghost row=exact_homogeneous_shape(other@);
    let ghost want=pivot_result(p,row);
    let (shape,factor)=lia_indexed_pivot_image(pivot,other,Ghost(p))?;
    let m=factor.mul(&ExactInt::from_i128(modulus as i128));
    let ghost raw=admitted_pivot_modulus(p,row,modulus as int);
    proof {
        assert(raw == m.view_int());
        assert(raw>0) by (nonlinear_arith)
            requires raw==factor.view_int()*(modulus as int), factor.view_int()>0, modulus>0;
    }
    if ExactInt::from_i128(MAX_LIA_ENUM_PERIOD as i128).lt_int(&m) {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    let ring=exact_shape_to_usize(&m).unwrap();
    state.add_congruence(shape,ring)?;
    proof {
        lemma_indexed_add_congruence(before,*state,cmps);
        let old_mods = before.flat.footprint().mods;
        let one = (want,raw);
        assert forall|x: ScaledShape| #[trigger] old_mods.contains(x) implies x.0.len()>0 by {
            let pair=choose|pair: (usize,usize)| #[trigger] before.flat.congruences@.contains(pair)
                && (before.flat.model@[pair.1],pair.0 as int)==x;
            assert(before.flat.model@.dom().contains(pair.1));
        };
        assert(nonempty_shapes(old_mods.insert(one)) =~= state.flat.footprint().mods);
    }
    Ok(())
}
spec fn dependent_force(s: IndexedShapeSummary, ids: Set<usize>) -> Set<Shape> {
    ids.map(|id: usize| s.flat.model@[id]).filter(|a: Shape| coeff(a,0)!=0)
}

proof fn lemma_indexed_dependent_force_insert(s:IndexedShapeSummary, ids:Set<usize>, id:usize)
    ensures dependent_force(s,ids.insert(id))==
        if coeff(s.flat.model@[id],0)!=0 {
            dependent_force(s,ids).insert(s.flat.model@[id])
        } else { dependent_force(s,ids) },
{
    broadcast use vstd::set::group_set_lemmas;
    let shape=|i:usize| s.flat.model@[i];
    let dep=|a: Shape| coeff(a,0)!=0;
    ids.lemma_set_map_insert_commute(id,shape);
    let base=ids.map(shape);
    if dep(shape(id)) {
        assert(base.insert(shape(id)).filter(dep) =~= base.filter(dep).insert(shape(id)));
    } else {
        assert(base.insert(shape(id)).filter(dep) =~= base.filter(dep));
    }
}

spec fn indexed_min_abs_lead(min:Option<ExactInt>, set: Set<Shape>) -> bool {
    match min {
        None => set.len()==0,
        Some(c) => c.view_int()>0
            && (exists|a: Shape| #[trigger] set.contains(a) && c.view_int()==a_abs(coeff(a,0)))
            && forall|a: Shape| #[trigger] set.contains(a) ==> c.view_int()<=a_abs(coeff(a,0)),
    }
}

#[verifier::spinoff_prover]
fn lia_find_pivot_min(src:&IndexedShapeSummary) -> (out:Option<ExactInt>)
    requires src.wf(),
    ensures indexed_min_abs_lead(out,dependent_force(*src,src.forced@)),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut keys=src.forced.iter();
    let mut result: Option<ExactInt> = None;
    proof {
        assert(src.forced@.difference(keys.remaining().unref().to_set()) =~= Set::<usize>::empty());
        assert(dependent_force(*src,Set::<usize>::empty()) =~= Set::<Shape>::empty());
    }
    loop
        invariant src.wf(),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src.forced@),
            indexed_min_abs_lead(result,dependent_force(*src,src.forced@.difference(
                keys.remaining().unref().to_set()))),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior=keys.remaining();
        let ghost prior_ids=prior.unref().to_set();
        let Some(id)=keys.next() else {
            assert(prior.unref() =~= Seq::<usize>::empty());
            assert(prior_ids =~= Set::<usize>::empty());
            assert(src.forced@.difference(prior_ids) =~= src.forced@);
            return result;
        };
        let ghost rem=keys.remaining();
        let ghost todo=rem.unref().to_set();
        let ghost seen=src.forced@.difference(prior_ids);
        let ghost next=src.forced@.difference(todo);
        let ghost before=dependent_force(*src,seen);
        let ghost after=dependent_force(*src,next);
        let ghost old=result;
        proof {
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*id);
            assert(todo.subset_of(prior_ids));
            assert(prior_ids.contains(*id));
            assert(src.forced@.contains(*id));
            assert(src.rows@.dom().contains(*id));
            assert(next =~= seen.insert(*id));
            lemma_indexed_dependent_force_insert(*src,seen,*id);
        }
        let row=src.rows.get(id).unwrap();
        let ghost shape=src.flat.model@[*id];
        proof { lemma_indexed_zero_coefficient(row@); }
        let Some(c)=row.get(&0) else {
            assert(after==before);
            continue;
        };
        let abs=c.abs_int();
        if match &result { Some(current) => abs.lt_int(current), None => true } {
            result=Some(abs);
        }
        proof {
            assert(after==before.insert(shape));
            assert(after.contains(shape));
            assert(after.len()>0);
            assert(result.is_some());
            let m=result.unwrap().view_int();
            assert(m>0 && m<=a_abs(coeff(shape,0)));
            if result==old {
                let v=choose|v: Shape| #[trigger] before.contains(v) && m==a_abs(coeff(v,0));
                assert(after.contains(v));
                assert(exists|v: Shape| #[trigger] after.contains(v) && m==a_abs(coeff(v,0)));
            } else {
                assert(m==a_abs(coeff(shape,0)));
                assert(exists|v: Shape| #[trigger] after.contains(v) && m==a_abs(coeff(v,0)));
            }
            if old.is_some() {
                let t=old.unwrap().view_int();
                assert(m<=t);
            }
            assert forall|v: Shape| #[trigger] after.contains(v) implies m<=a_abs(coeff(v,0)) by {
                if v!=shape {
                    assert(before.contains(v));
                    assert(old.is_some());
                }
            };
        }
    }
}
spec fn dependent_comparisons(src: Set<ScaledShape>) -> Set<ScaledShape> {
    src.filter(|x: ScaledShape| coeff(x.0,0)!=0)
}

spec fn pivot_comparison_prefix(
    src: IndexedShapeSummary, cmps: Set<ScaledShape>, todo: Set<usize>, pivot: ScaledShape,
) -> Set<ScaledShape> {
    admitted_pivot_comparisons(pivot,summary_cmp_subset(dependent_comparisons(cmps),
        src.flat.comparisons@.difference(todo).map(|id: usize| src.flat.model@[id])))
}

proof fn lemma_pivot_comparison_prefix(
    src: IndexedShapeSummary, cmps: Set<ScaledShape>, todo: Set<usize>, id: usize, p: ScaledShape,
)
    requires !todo.contains(id), src.flat.comparisons@.contains(id),
    ensures
        pivot_comparison_prefix(src,cmps,todo,p)
            == pivot_comparison_prefix(src,cmps,todo.insert(id),p).union(
                admitted_pivot_comparisons(p,scaled_cmp_items(dependent_comparisons(cmps),src.flat.model@[id]))),
{
    broadcast use vstd::set::group_set_lemmas;
    let a=src.flat.comparisons@.difference(todo.insert(id));
    let b=src.flat.comparisons@.difference(todo);
    let select=|k:usize| src.flat.model@[k];
    let row=src.flat.model@[id];
    let all=dependent_comparisons(cmps);
    assert(b =~= a.insert(id));
    a.lemma_set_map_insert_commute(id,select);
    lemma_summary_cmp_subset_insert(all,a.map(select),row);
    let u=summary_cmp_subset(all,a.map(select));
    let v=scaled_cmp_items(all,row);
    let f=|x: ScaledShape| {
        let q = pivot_result(p.0,x.0);
        (q,clamped_scale(q,p.1*x.1))
    };
    u.lemma_map_union_commute(v,f);
    lemma_nonempty_shapes_union(u.map(f),v.map(f));
}

proof fn lemma_scale_filter_group(s: Set<ScaledShape>, row: Shape)
    ensures scaled_cmp_items(dependent_comparisons(s),row)== if coeff(row,0)!=0 {
        scaled_cmp_items(s,row)
    } else { Set::<ScaledShape>::empty() },
{
    broadcast use vstd::set::group_set_lemmas;
    if coeff(row,0)!=0 {
        assert(scaled_cmp_items(dependent_comparisons(s),row) =~= scaled_cmp_items(s,row));
    } else {
        assert(scaled_cmp_items(dependent_comparisons(s),row) =~= Set::<ScaledShape>::empty());
    }
}

#[verifier::spinoff_prover]
fn lia_emit_pivot_comparisons(
    state: &mut IndexedShapeSummary, src: &IndexedShapeSummary, pivot: &IndexedPivotRow, scale:&ExactInt,
    Ghost(p): Ghost<(Shape,int)>, Ghost(seed): Ghost<Set<ScaledShape>>, Ghost(model): Ghost<Admission>,
) -> (out: Result<(),LiaCompileError>)
    requires old(state).wf(), src.realizes(model), pivot.models(p.0), scale.view_int()==p.1, p.1>0,
        indexed_comparison_scales(*old(state),seed),
    ensures
        out is Ok ==> final(state).wf()
            && indexed_comparison_scales(*final(state),seed.union(admitted_pivot_comparisons(p,
                dependent_comparisons(model.cmps))))
            && final(state).flat.footprint().mods==old(state).flat.footprint().mods
            && final(state).forced_shapes()==old(state).forced_shapes()
            && final(state).branch_indices()==old(state).branch_indices(),
        out is Err ==> exists|x: ScaledShape| #[trigger] dependent_comparisons(model.cmps).contains(x)
            && !bounded_shape(pivot_result(p.0,x.0)),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost initial=*state;
    let mut keys=src.flat.comparisons.iter();
    let ghost mut ids=src.flat.comparisons@;
    proof {
        assert(src.flat.comparisons@.difference(ids) =~= Set::<usize>::empty());
        assert(pivot_comparison_prefix(*src,model.cmps,ids,p) =~= Set::<ScaledShape>::empty());
        assert(seed.union(pivot_comparison_prefix(*src,model.cmps,ids,p)) =~= seed);
    }
    loop
        invariant initial==*old(state), state.wf(), src.realizes(model),
            pivot.models(p.0), scale.view_int()==p.1, p.1>0,
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            ids == keys.remaining().unref().to_set(),
            ids.subset_of(src.flat.comparisons@),
            indexed_comparison_scales(*state,seed.union(pivot_comparison_prefix(*src,model.cmps,ids,p))),
            state.flat.footprint().mods==initial.flat.footprint().mods,
            state.forced_shapes()==initial.forced_shapes(),
            state.branch_indices()==initial.branch_indices(),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior=keys.remaining();
        let ghost before_ids=ids;
        let ghost before=seed.union(pivot_comparison_prefix(*src,model.cmps,ids,p));
        let Some(id)=keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(ids =~= Set::<usize>::empty());
                assert(src.flat.comparisons@.difference(ids) =~= src.flat.comparisons@);
                let deps=dependent_comparisons(model.cmps);
                assert(summary_cmp_subset(deps,src.flat.footprint().cmp) =~= deps) by {
                    assert forall|x: ScaledShape| #[trigger] deps.contains(x)
                        implies src.flat.footprint().cmp.contains(x.0) by {
                        assert(model.cmps.contains(x));
                        assert(model.cmps.map(|z: ScaledShape|z.0).contains(x.0));
                    };
                };
            }
            return Ok(());
        };
        let ghost source = src.flat.model@[*id];
        proof {
            let rem=keys.remaining();
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*id);
            assert(before_ids.contains(*id));
            ids=ids.remove(*id);
            assert(ids =~= rem.unref().to_set());
            assert(ids.subset_of(before_ids));
            assert(src.flat.comparisons@.contains(*id));
            lemma_pivot_comparison_prefix(*src,model.cmps,ids,*id,p);
            lemma_scale_filter_group(model.cmps,source);
            lemma_indexed_comparison_group(*src,model.cmps,*id);
        }
        let row=src.rows.get(id).unwrap();
        proof { lemma_indexed_zero_coefficient(row@); }
        if !row.contains_key(&0) {
            assert(admitted_pivot_comparisons(p,Set::<ScaledShape>::empty()) =~= Set::<ScaledShape>::empty());
            assert(before =~= seed.union(pivot_comparison_prefix(*src,model.cmps,ids,p)));
            continue;
        }
        let scale_x=src.scales.get(id).unwrap();
        let r=lia_insert_pivot_comparison(state,pivot,row,scale,scale_x,Ghost(p),Ghost(before),Ghost(model.cmps));
        proof {
            let g=scaled_cmp_items(model.cmps,source);
            if r is Err {
                let x=g.choose();
                assert(g.contains(x));
                assert(dependent_comparisons(model.cmps).contains(x));
                assert(!bounded_shape(pivot_result(p.0,x.0)));
            } else {
                assert(before.union(admitted_pivot_comparisons(p,g)) =~= seed.union(
                    pivot_comparison_prefix(*src,model.cmps,ids,p)));
            }
        }
        r?;
    }
}
spec fn admitted_pivot_mods(pivot: Shape, mods: Set<ScaledShape>) -> Set<ScaledShape> {
    mods.map(|x: ScaledShape| (pivot_result(pivot,x.0),admitted_pivot_modulus(pivot,x.0,x.1)))
}

spec fn pivot_mods_prefix(
    src: IndexedShapeSummary, todo: Set<(usize,usize)>, pivot: Shape,
) -> Set<ScaledShape> {
    admitted_pivot_mods(pivot,dependent_comparisons(src.flat.congruences@.difference(todo).map(
        |p: (usize,usize)| (src.flat.model@[p.1],p.0 as int))))
}

proof fn lemma_pivot_mods_prefix(
    src: IndexedShapeSummary, todo: Set<(usize,usize)>, id: (usize,usize), p: Shape,
)
    requires !todo.contains(id), src.flat.congruences@.contains(id),
    ensures
        pivot_mods_prefix(src,todo,p)
            == if coeff(src.flat.model@[id.1],0)!=0 {
                pivot_mods_prefix(src,todo.insert(id),p).insert(
                    (pivot_result(p,src.flat.model@[id.1]),
                        admitted_pivot_modulus(p,src.flat.model@[id.1],id.0 as int)))
            } else { pivot_mods_prefix(src,todo.insert(id),p) },
{
    broadcast use vstd::set::group_set_lemmas;
    let a=src.flat.congruences@.difference(todo.insert(id));
    let b=src.flat.congruences@.difference(todo);
    let select=|k:(usize,usize)| (src.flat.model@[k.1],k.0 as int);
    let row=select(id);
    assert(b =~= a.insert(id));
    a.lemma_set_map_insert_commute(id,select);
    let dom=a.map(select);
    let n=dom.insert(row);
    let dep=|x: ScaledShape| coeff(x.0,0)!=0;
    let g=|x: ScaledShape| (pivot_result(p,x.0),admitted_pivot_modulus(p,x.0,x.1));
    if dep(row) {
        assert(n.filter(dep) =~= dom.filter(dep).insert(row));
        dom.filter(dep).lemma_set_map_insert_commute(row,g);
    } else {
        assert(n.filter(dep) =~= dom.filter(dep));
    }
}

#[verifier::spinoff_prover]
fn lia_emit_pivot_moduli(
    state: &mut IndexedShapeSummary, src: &IndexedShapeSummary, pivot: &IndexedPivotRow,
    Ghost(p): Ghost<Shape>, Ghost(cmps): Ghost<Set<ScaledShape>>, Ghost(model): Ghost<Admission>,
) -> (out: Result<(),LiaCompileError>)
    requires old(state).wf(), src.realizes(model), pivot.models(p),
        indexed_comparison_scales(*old(state),cmps),
    ensures
        out is Ok ==> final(state).wf() && indexed_comparison_scales(*final(state),cmps)
            && final(state).flat.footprint().mods==old(state).flat.footprint().mods.union(
                nonempty_shapes(admitted_pivot_mods(p,dependent_comparisons(model.mods))))
            && final(state).forced_shapes()==old(state).forced_shapes()
            && final(state).branch_indices()==old(state).branch_indices(),
        out is Ok ==> forall|x: ScaledShape|
            #[trigger] admitted_pivot_mods(p,dependent_comparisons(model.mods)).contains(x)
                ==> x.1 <= MAX_LIA_ENUM_PERIOD && bounded_shape(x.0),
        out is Err ==> exists|x: ScaledShape| #[trigger] dependent_comparisons(model.mods).contains(x)
            && !pivot_modulus_accepts(p,x.0,x.1),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost initial=*state;
    let mut keys=src.flat.congruences.iter();
    proof {
        let ids=keys.remaining().unref().to_set();
        assert(src.flat.congruences@.difference(ids) =~= Set::<(usize,usize)>::empty());
        assert(pivot_mods_prefix(*src,ids,p) =~= Set::<ScaledShape>::empty());
        assert(initial.flat.footprint().mods.union(nonempty_shapes(pivot_mods_prefix(*src,ids,p))) =~=
            initial.flat.footprint().mods);
        let info=Admission { ok: true, cmps, mods: initial.flat.footprint().mods,
            forced: initial.forced_shapes(), branch: initial.branch_indices() };
        assert forall|x: ScaledShape| #[trigger] initial.flat.footprint().mods.contains(x)
            implies x.0.len()>0 by {
            let pair=choose|pair:(usize,usize)| #[trigger] initial.flat.congruences@.contains(pair)
                && (initial.flat.model@[pair.1],pair.0 as int)==x;
            assert(initial.flat.model@.dom().contains(pair.1));
        };
    }
    loop
        invariant initial==*old(state), state.wf(), src.realizes(model), pivot.models(p),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(src.flat.congruences@),
            indexed_comparison_scales(*state,cmps),
            state.flat.footprint().mods==initial.flat.footprint().mods.union(
                nonempty_shapes(pivot_mods_prefix(*src,keys.remaining().unref().to_set(),p))),
            state.forced_shapes()==initial.forced_shapes(),
            state.branch_indices()==initial.branch_indices(),
            forall|x: ScaledShape| #[trigger] initial.flat.footprint().mods.contains(x) ==> x.0.len()>0,
            forall|x: ScaledShape| #[trigger] pivot_mods_prefix(*src,keys.remaining().unref().to_set(),p).contains(x)
                ==> x.1 <= MAX_LIA_ENUM_PERIOD && bounded_shape(x.0),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior=keys.remaining();
        let ghost ids=prior.unref().to_set();
        let Some(id)=keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<(usize,usize)>::empty());
                assert(ids =~= Set::<(usize,usize)>::empty());
                assert(src.flat.congruences@.difference(ids) =~= src.flat.congruences@);
            }
            return Ok(());
        };
        let ghost row=src.flat.model@[id.1];
        let ghost rem=keys.remaining();
        let ghost todo=rem.unref().to_set();
        let ghost source=(row,id.0 as int);
        proof {
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*id);
            assert(ids.contains(*id));
            assert(todo.subset_of(ids));
            assert(src.flat.congruences@.contains(*id));
            assert(src.rows@.dom().contains(id.1));
            assert(model.mods.contains(source));
            lemma_pivot_mods_prefix(*src,todo,*id,p);
        }
        let other=src.rows.get(&id.1).unwrap();
        proof { lemma_indexed_zero_coefficient(other@); }
        if !other.contains_key(&0) {
            assert(pivot_mods_prefix(*src,ids,p)==pivot_mods_prefix(*src,todo,p));
            continue;
        }
        let r=lia_insert_pivot_congruence(state,pivot,other,id.0,Ghost(p),Ghost(cmps));
        proof {
            if r is Err {
                assert(dependent_comparisons(model.mods).contains(source));
                assert(!pivot_modulus_accepts(p,source.0,source.1));
            } else {
                let x=(pivot_result(p,row),admitted_pivot_modulus(p,row,id.0 as int));
                let base=initial.flat.footprint().mods;
                let prefix=pivot_mods_prefix(*src,ids,p);
                assert(nonempty_shapes(base) =~= base);
                lemma_nonempty_shapes_idem(prefix);
                let reduced=base.union(nonempty_shapes(prefix));
                let a=reduced.insert(x);
                let b=base.union(prefix.insert(x));
                assert(nonempty_shapes(a) =~= nonempty_shapes(b));
                lemma_nonempty_shapes_union(base,prefix.insert(x));
                let next=pivot_mods_prefix(*src,todo,p);
                assert(next==prefix.insert(x));
                assert forall|y: ScaledShape| #[trigger] next.contains(y) implies
                    y.1 <= MAX_LIA_ENUM_PERIOD && bounded_shape(y.0) by {
                    if y==x { assert(pivot_modulus_accepts(p,row,id.0 as int)); }
                    else { assert(prefix.contains(y)); }
                };
            }
        }
        r?;
    }
}
proof fn lemma_indexed_pivot_compare_divides(p: ScaledShape, cmps:Set<ScaledShape>)
    requires p.1>0, positive_cmp_scales(cmps),
    ensures cmp_scales_divide_rows(admitted_pivot_comparisons(p,cmps)),
{
    broadcast use vstd::set::group_set_lemmas;
    let f=|x: ScaledShape| {
        let v=pivot_result(p.0,x.0);
        (v,clamped_scale(v,p.1*x.1))
    };
    let out=admitted_pivot_comparisons(p,cmps);
    assert forall|x: ScaledShape| #[trigger] out.contains(x)
        implies x.1>0 && forall|i: int| #[trigger] x.0.dom().contains(i) ==> shape_divides(x.1,x.0[i]) by {
        assert(cmps.map(f).contains(x));
        let source=choose|y: ScaledShape| #[trigger] cmps.contains(y) && f(y)==x;
        assert(p.1*source.1>0) by (nonlinear_arith) requires p.1>0,source.1>0;
        lemma_clamped_scale_valid(x.0,p.1*source.1);
    };
}

proof fn lemma_under_pivot_form(e:ScaledShape,cmps:Set<ScaledShape>,mods:Set<ScaledShape>)
    ensures under_pivot(e,cmps,mods)==
        summary(a_abs(coeff(e.0,0))<=usize::MAX && a_abs(coeff(e.0,0))<=i128::MAX &&
            (forall|x: ScaledShape| #[trigger] admitted_pivot_mods(e.0,mods).contains(x)
                ==> x.1<=MAX_LIA_ENUM_PERIOD),
            admitted_pivot_comparisons(e,cmps),
            if a_abs(coeff(e.0,0))>1 {
                admitted_pivot_mods(e.0,mods).insert((pivot_rhs(e.0),a_abs(coeff(e.0,0))))
            } else { admitted_pivot_mods(e.0,mods) },
            Set::<Shape>::empty(),Set::<int>::empty()),
{
    let f=|x: ScaledShape| {
        let v=pivot_result(e.0,x.0);
        (v,clamped_scale(v,e.1*x.1))
    };
    let g=|x: ScaledShape| (pivot_result(e.0,x.0),admitted_pivot_modulus(e.0,x.0,x.1));
    let c=a_abs(coeff(e.0,0));
    let g0=|x: ScaledShape| (pivot_result(e.0,x.0),c/a_gcd(c,coeff(x.0,0))*x.1);
    assert(g=~=g0);
    lemma_nonempty_shapes_idem(cmps.map(f));
}

#[verifier::spinoff_prover]
proof fn lemma_pivot_comp_invalid(
    p:ScaledShape, cmps:Set<ScaledShape>, mods:Set<ScaledShape>, x:ScaledShape,
)
    requires cmps.contains(x), !bounded_shape(pivot_result(p.0,x.0)),
    ensures !under_pivot(p,cmps,mods).ok,
{
    let f=|x: ScaledShape| {
        let v=pivot_result(p.0,x.0);
        (v,clamped_scale(v,p.1*x.1))
    };
    let target=f(x);
    assert(cmps.map(f).contains(target));
    assert(!bounded_shape(target.0));
    assert(target.0.len()>0);
    assert(admitted_pivot_comparisons(p,cmps).contains(target));
    lemma_under_pivot_form(p,cmps,mods);
}

#[verifier::spinoff_prover]
proof fn lemma_pivot_mod_invalid(
    p:ScaledShape, cmps:Set<ScaledShape>, mods:Set<ScaledShape>, x:ScaledShape,
)
    requires mods.contains(x), !pivot_modulus_accepts(p.0,x.0,x.1),
    ensures !under_pivot(p,cmps,mods).ok,
{
    broadcast use vstd::set::group_set_lemmas;
    let target=(pivot_result(p.0,x.0),admitted_pivot_modulus(p.0,x.0,x.1));
    let f=|x: ScaledShape| (pivot_result(p.0,x.0),admitted_pivot_modulus(p.0,x.0,x.1));
    assert(mods.map(f).contains(target));
    assert(admitted_pivot_mods(p.0,mods).contains(target));
    lemma_under_pivot_form(p,cmps,mods);
    let actual=if a_abs(coeff(p.0,0))>1 {
        admitted_pivot_mods(p.0,mods).insert((pivot_rhs(p.0),a_abs(coeff(p.0,0))))
    } else { admitted_pivot_mods(p.0,mods) };
    assert(actual.contains(target));
    if target.1<=MAX_LIA_ENUM_PERIOD {
        assert(!bounded_shape(target.0));
        assert(target.0.len()>0);
        assert(nonempty_shapes(actual).contains(target));
    }
}

#[verifier::spinoff_prover]
fn lia_emit_indexed_pivot(
    src:&IndexedShapeSummary, row:&BTreeMap<usize,ExactInt>, scale:&ExactInt,
    Ghost(p): Ghost<(Shape,int)>, Ghost(model):Ghost<Admission>,
) -> (out: Result<IndexedShapeSummary,LiaCompileError>)
    requires src.realizes(model), p.1>0, scale.view_int()==p.1,
        exact_homogeneous_shape(row@)==p.0, exact_shape_map_nonzero(row@),
        coeff(p.0,0)!=0,bounded_shape(p.0),
    ensures
        out is Ok <==> under_pivot(p,dependent_comparisons(model.cmps),dependent_comparisons(model.mods)).ok,
        out is Ok ==> out.unwrap().realizes(
            under_pivot(p,dependent_comparisons(model.cmps),dependent_comparisons(model.mods))),
{
    broadcast use vstd::set::group_set_lemmas;
    let pivot=lia_make_indexed_pivot(row);
    let ghost dep_cmp=dependent_comparisons(model.cmps);
    let ghost dep_mod=dependent_comparisons(model.mods);
    let ghost cmps=admitted_pivot_comparisons(p,dep_cmp);
    let ghost mods=admitted_pivot_mods(p.0,dep_mod);
    let ghost model_out=under_pivot(p,dep_cmp,dep_mod);
    let ghost m=pivot.abs.view_int();
    let ghost added=(pivot_rhs(p.0),m);
    let ghost raw_mods=if m>1 {mods.insert(added)} else {mods};
    proof {
        lemma_under_pivot_form(p,dep_cmp,dep_mod);
        assert forall|x: ScaledShape| #[trigger] dep_cmp.contains(x) implies x.1>0 by {
            assert(model.cmps.contains(x));
        };
        lemma_indexed_pivot_compare_divides(p,dep_cmp);
    }
    let Some(c)=exact_shape_to_usize(&pivot.abs) else {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    };
    let mut dst=IndexedShapeSummary::new();
    proof { lemma_indexed_summary_empty(dst); }
    let r=lia_emit_pivot_comparisons(&mut dst,src,&pivot,scale,Ghost(p),
        Ghost(Set::<ScaledShape>::empty()),Ghost(model));
    proof {
        if r is Err {
            let x=choose|x: ScaledShape| #[trigger] dep_cmp.contains(x)
                && !bounded_shape(pivot_result(p.0,x.0));
            lemma_pivot_comp_invalid(p,dep_cmp,dep_mod,x);
        }
        assert(Set::<ScaledShape>::empty().union(cmps) =~= cmps);
    }
    r?;
    let r=lia_emit_pivot_moduli(&mut dst,src,&pivot,Ghost(p.0),Ghost(cmps),Ghost(model));
    proof {
        if r is Err {
            let x=choose|x: ScaledShape| #[trigger] dep_mod.contains(x)
                && !pivot_modulus_accepts(p.0,x.0,x.1);
            lemma_pivot_mod_invalid(p,dep_cmp,dep_mod,x);
        }
    }
    r?;
    if c>1 {
        let old=Ghost(dst);
        let rhs=clone_exact_shape(&pivot.rhs);
        dst.add_congruence(rhs,c).unwrap();
        proof {
            lemma_indexed_add_congruence(old@,dst,cmps);
            assert(nonempty_shapes(raw_mods) =~= dst.flat.footprint().mods);
        }
    }
    proof {
        let f=|x: Shape| x;
        let f0=Set::<Shape>::empty();
        let k0=Set::<int>::empty();
        assert(dst.forced_shapes()==f0 && dst.branch_indices()==k0);
        assert(dst.flat.footprint().mods =~= nonempty_shapes(raw_mods));
        lemma_indexed_summary_full(dst,cmps,nonempty_shapes(raw_mods),f0,k0);
        assert forall|x: ScaledShape| #[trigger] raw_mods.contains(x) && !nonempty_shapes(raw_mods).contains(x)
            implies x.1>0 && bounded_shape(x.0) by {
            if x!=added {
                let g=|y: ScaledShape| (pivot_result(p.0,y.0),admitted_pivot_modulus(p.0,y.0,y.1));
                assert(mods.contains(x));
                let y=choose|y: ScaledShape| #[trigger] dep_mod.contains(y) && g(y)==x;
                // The native path calculates only positive congruence moduli.
                lemma_gcd_nonnegative(a_abs(coeff(p.0,0)),a_abs(coeff(y.0,0)));
                lemma_shape_gcd_sign(a_abs(coeff(p.0,0)),coeff(y.0,0));
                let z=a_gcd(a_abs(coeff(p.0,0)),coeff(y.0,0));
                lemma_shape_divides(z,m);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m,z);
                let fac=m/z;
                assert(fac>0) by (nonlinear_arith) requires m>0,z>0,m==z*fac;
                assert(x.1>0) by (nonlinear_arith) requires x.1==fac*y.1,fac>0,y.1>0;
            }
        };
        assert(summary(true,cmps,raw_mods,f0,k0).ok ==
            summary(true,cmps,nonempty_shapes(raw_mods),f0,k0).ok);
        assert(model_out.ok == shape_footprint_cap(dst.flat.footprint()));
    }
    if dst.flat.within_limits() {
        assert(dst.realizes(model_out));
        Ok(dst)
    } else {
        Err(LiaCompileError::ModulusPeriodOverflow)
    }
}
proof fn lemma_filter_shape_union(a: Set<Shape>, b: Set<Shape>)
    ensures a.union(b).filter(|x:Shape| x.len()>0)
        == a.filter(|x:Shape| x.len()>0).union(b.filter(|x:Shape| x.len()>0)),
{
    broadcast use vstd::set::group_set_lemmas;
    assert(a.union(b).filter(|x:Shape| x.len()>0) =~=
        a.filter(|x:Shape| x.len()>0).union(b.filter(|x:Shape| x.len()>0)));
}

#[verifier::spinoff_prover]
proof fn lemma_shape_summary_merge_normalize(
    a:Admission,b:Admission,c:Admission,
)
    ensures merge_shapes(merge_shapes(a,b,false),c,false) ==
        summary(a.ok && b.ok && c.ok,a.cmps.union(b.cmps).union(c.cmps),
            a.mods.union(b.mods).union(c.mods),a.forced.union(b.forced).union(c.forced),
            a.branch.union(b.branch).union(c.branch)),
{
    broadcast use vstd::set::group_set_lemmas;
    let c0=a.cmps.union(b.cmps);
    let m0=a.mods.union(b.mods);
    let f0=a.forced.union(b.forced);
    let branch0=a.branch.union(b.branch);
    let ab=merge_shapes(a,b,false);
    let allcmp=c0.union(c.cmps);
    let allmod=m0.union(c.mods);
    let allforced=f0.union(c.forced);
    let branch=branch0.union(c.branch);
    let lhs=merge_shapes(ab,c,false);
    let rhs=summary(a.ok && b.ok && c.ok,allcmp,allmod,allforced,branch);
    lemma_nonempty_shapes_union(c0,c.cmps);
    lemma_nonempty_shapes_union(ab.cmps,c.cmps);
    lemma_nonempty_shapes_idem(c0);
    lemma_nonempty_shapes_union(m0,c.mods);
    lemma_nonempty_shapes_union(ab.mods,c.mods);
    lemma_nonempty_shapes_idem(m0);
    lemma_filter_shape_union(f0,c.forced);
    lemma_filter_shape_union(ab.forced,c.forced);
    assert(ab.forced.filter(|x: Shape| x.len()>0) =~= ab.forced);
    assert(lhs.cmps==rhs.cmps && lhs.mods==rhs.mods && lhs.forced==rhs.forced && lhs.branch==rhs.branch);
    if rhs.ok {
        let project=|x: ScaledShape| x.0;
        let subc=ab.cmps.map(project);
        let allc=rhs.cmps.map(project);
        ab.cmps.lemma_map_union_commute(nonempty_shapes(c.cmps),project);
        assert(subc.subset_of(allc));
        vstd::set_lib::lemma_len_subset(subc,allc);
        assert(ab.mods.subset_of(rhs.mods));
        vstd::set_lib::lemma_len_subset(ab.mods,rhs.mods);
        assert forall|x: ScaledShape| #[trigger] ab.cmps.contains(x) implies bounded_shape(x.0) by {
            assert(rhs.cmps.contains(x));
        };
        assert forall|x: ScaledShape| #[trigger] m0.contains(x) implies x.1 > 0 && bounded_shape(x.0) by {
            assert(allmod.contains(x));
        };
        assert(ab.ok);
        assert forall|x: ScaledShape| #[trigger] ab.mods.union(c.mods).contains(x)
            implies x.1>0 && bounded_shape(x.0) by {
            assert(allmod.contains(x));
        };
        assert(lhs.ok);
    }
    if lhs.ok {
        assert(ab.ok && c.ok);
        assert forall|x: ScaledShape| #[trigger] allmod.contains(x) implies x.1>0 && bounded_shape(x.0) by {
            if m0.contains(x) { assert(ab.ok); }
            else { assert(ab.mods.union(c.mods).contains(x)); }
        };
        assert(rhs.ok);
    }
}

proof fn lemma_pivot_merge_commutative(
    s:Admission,a:ScaledShape,b:ScaledShape,cmps:Set<ScaledShape>,mods:Set<ScaledShape>,
)
    ensures merge_shapes(merge_shapes(s,under_pivot(a,cmps,mods),false),under_pivot(b,cmps,mods),false)
        == merge_shapes(merge_shapes(s,under_pivot(b,cmps,mods),false),under_pivot(a,cmps,mods),false),
{
    broadcast use vstd::set::group_set_lemmas;
    let x=under_pivot(a,cmps,mods);
    let y=under_pivot(b,cmps,mods);
    lemma_shape_summary_merge_normalize(s,x,y);
    lemma_shape_summary_merge_normalize(s,y,x);
    assert(s.cmps.union(x.cmps).union(y.cmps) =~= s.cmps.union(y.cmps).union(x.cmps));
    assert(s.mods.union(x.mods).union(y.mods) =~= s.mods.union(y.mods).union(x.mods));
    assert(s.forced.union(x.forced).union(y.forced) =~= s.forced.union(y.forced).union(x.forced));
    assert(s.branch.union(x.branch).union(y.branch) =~= s.branch.union(y.branch).union(x.branch));
}

spec fn pivot_candidates_of(
    cmps: Set<ScaledShape>, forced: Set<Shape>,
) -> Set<ScaledShape> {
    cmps.map(|x: ScaledShape| x.0).map(|a: Shape| (a,cmp_scale_of(cmps,a)))
        .filter(|x: ScaledShape| forall|v: Shape| #[trigger] forced.contains(v)
            ==> a_abs(coeff(x.0,0))/x.1<=a_abs(coeff(v,0)))
}

proof fn lemma_pivot_candidate_fold_model(
    s:Admission, cmps:Set<ScaledShape>, mods:Set<ScaledShape>, forced:Set<Shape>,
)
    ensures
        pivot_project(s,cmps,mods,forced)=={
            let out=pivot_candidates_of(cmps,forced).fold(drop_shape_var(s,true),|a:Admission,e:ScaledShape|
                merge_shapes(a,under_pivot(e,cmps,mods),false));
            summary(out.ok,out.cmps,out.mods,out.forced,
                if s.branch.contains(0) { all_shape_vars(out) } else {out.branch})
        },
{
    broadcast use vstd::set::group_set_lemmas;
    let f=|a: Shape| (a,periods(cmps.filter(|x: ScaledShape| x.0==a)));
    let g=|a: Shape| (a,cmp_scale_of(cmps,a));
    assert forall|a: Shape| #[trigger] f(a)==g(a) by {
        lemma_periods_shape_lcm_fold(cmps.filter(|x: ScaledShape| x.0==a));
    };
    assert(f =~= g);
    let potential=cmps.map(|x: ScaledShape| x.0).map(f);
    let p=potential.filter(|x: ScaledShape| forall|v: Shape| forced.contains(v)
        ==> a_abs(coeff(x.0,0))/x.1<=a_abs(coeff(v,0)));
    assert(p =~= pivot_candidates_of(cmps,forced));
}
spec fn pivot_candidates_pending(
    state: IndexedShapeSummary, cmps:Set<ScaledShape>, forced:Set<Shape>, ids:Set<usize>,
) -> Set<ScaledShape> {
    let rows=ids.map(|id:usize| state.flat.model@[id]);
    pivot_candidates_of(cmps,forced).filter(|p: ScaledShape| rows.contains(p.0))
}

proof fn lemma_indexed_pivot_candidate_entry(
    state: IndexedShapeSummary, cmps:Set<ScaledShape>, forced:Set<Shape>, id:usize,
)
    requires state.wf(), state.flat.comparisons@.contains(id),
    ensures ({
        let row=state.flat.model@[id];
        let e=(row,cmp_scale_of(cmps,row));
        forall|p: ScaledShape| #[trigger] pivot_candidates_of(cmps,forced).contains(p)
            && p.0==row ==> p==e
    }),
{
    let row=state.flat.model@[id];
    let all=pivot_candidates_of(cmps,forced);
    let pr=|x: ScaledShape| x.0;
    let ps=cmps.map(pr);
    let pair=|s: Shape| (s,cmp_scale_of(cmps,s));
    let input=ps.map(pair);
    assert forall|x: ScaledShape| #[trigger] all.contains(x) && x.0==row
        implies x == (row,cmp_scale_of(cmps,row)) by {
        assert(input.contains(x));
        let s=choose|s: Shape| #[trigger] ps.contains(s) && pair(s)==x;
        assert(s==row);
    };
}

#[verifier::spinoff_prover]
proof fn lemma_indexed_pivot_pending_remove(
    state:IndexedShapeSummary, cmps:Set<ScaledShape>, forced:Set<Shape>, ids:Set<usize>, id:usize,
)
    requires state.wf(), ids.subset_of(state.flat.comparisons@), ids.contains(id),
    ensures ({
        let smaller=ids.remove(id);
        let row=state.flat.model@[id];
        let e=(row,cmp_scale_of(cmps,row));
        let tail=pivot_candidates_pending(state,cmps,forced,smaller);
        &&& !tail.contains(e)
        &&& pivot_candidates_pending(state,cmps,forced,ids)
            == if pivot_candidates_of(cmps,forced).contains(e) {tail.insert(e)} else {tail}
    }),
{
    broadcast use vstd::set::group_set_lemmas;
    let smaller=ids.remove(id);
    let row=state.flat.model@[id];
    let e=(row,cmp_scale_of(cmps,row));
    let get=|k:usize| state.flat.model@[k];
    let after=smaller.map(get);
    let before=ids.map(get);
    let pending=pivot_candidates_pending(state,cmps,forced,ids);
    let tail=pivot_candidates_pending(state,cmps,forced,smaller);
    let all=pivot_candidates_of(cmps,forced);
    assert(state.flat.comparisons@.contains(id));
    lemma_indexed_pivot_candidate_entry(state,cmps,forced,id);
    assert(smaller.insert(id) =~= ids);
    smaller.lemma_set_map_insert_commute(id,get);
    assert(before =~= after.insert(row));
    assert(!after.contains(row)) by {
        if after.contains(row) {
            let k=choose|k: usize| #[trigger] smaller.contains(k) && get(k)==row;
            assert(state.flat.model@.dom().contains(k));
            assert(state.flat.model@.dom().contains(id));
            lemma_flat_shape_no_alias(state.flat,k,id);
        }
    };
    assert(!tail.contains(e));
    assert forall|p: ScaledShape| #[trigger] pending.contains(p)
        == (tail.contains(p) || (p==e && all.contains(e))) by {
        if pending.contains(p) && !tail.contains(p) { assert(p.0==row); }
        if p==e && all.contains(e) { assert(before.contains(row)); }
    };
}

#[verifier::spinoff_prover]
fn lia_project_with_indexed_pivots(
    src:&IndexedShapeSummary, minimum:&ExactInt, Ghost(model):Ghost<Admission>,
) -> (out: Result<IndexedShapeSummary,LiaCompileError>)
    requires src.realizes(model), admitted_shapes_wf(model),
        indexed_min_abs_lead(Some(*minimum),dependent_force(*src,src.forced@)),
    ensures out is Ok ==> out.unwrap().realizes(pivot_project(model,
        dependent_comparisons(model.cmps),dependent_comparisons(model.mods),
        dependent_force(*src,src.forced@))),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    #[cfg(verus_keep_ghost)]
    use vstd::iset::fold::{lemma_fold_empty, lemma_fold_insert, is_fun_commutative};
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let ghost cmp=dependent_comparisons(model.cmps);
    let ghost mods=dependent_comparisons(model.mods);
    let ghost forced=dependent_force(*src,src.forced@);
    let ghost whole=pivot_candidates_of(cmp,forced);
    let ghost pass=drop_shape_var(model,true);
    let ghost op=|a:Admission,e:ScaledShape| merge_shapes(a,under_pivot(e,cmp,mods),false);
    let ghost total=whole.fold(pass,op);
    let mut dst=lia_drop_indexed(src,true,Ghost(model));
    let ghost mut current=pass;
    let mut keys=src.flat.comparisons.iter();
    let ghost mut ids=src.flat.comparisons@;
    proof {
        lemma_pivot_candidate_fold_model(model,cmp,mods,forced);
        assert forall|s: Admission,x:ScaledShape,y:ScaledShape|
            #[trigger] op(op(s,x),y)==op(op(s,y),x) by {
            lemma_pivot_merge_commutative(s,x,y,cmp,mods);
        };
        assert(is_fun_commutative(op));
        assert(pivot_candidates_pending(*src,cmp,forced,ids) =~= whole) by {
            assert forall|x: ScaledShape| #[trigger] whole.contains(x)
                implies ids.map(|id: usize| src.flat.model@[id]).contains(x.0) by {
                let support=cmp.map(|y: ScaledShape|y.0);
                assert(support.contains(x.0));
                let y=choose|y: ScaledShape| #[trigger] cmp.contains(y) && y.0==x.0;
                assert(model.cmps.contains(y));
                assert(src.flat.footprint().cmp.contains(x.0));
            };
        };
    }
    loop
        invariant src.realizes(model), admitted_shapes_wf(model),
            cmp==dependent_comparisons(model.cmps), mods==dependent_comparisons(model.mods),
            forced==dependent_force(*src,src.forced@),
            indexed_min_abs_lead(Some(*minimum),forced),
            is_fun_commutative(op),
            op =~= |a:Admission,e:ScaledShape| merge_shapes(a,under_pivot(e,cmp,mods),false),
            total==whole.fold(pass,op), whole==pivot_candidates_of(cmp,forced),
            pass==drop_shape_var(model,true),
            keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            ids == keys.remaining().unref().to_set(),
            ids.subset_of(src.flat.comparisons@),
            dst.realizes(current),
            pivot_candidates_pending(*src,cmp,forced,ids).fold(current,op)==total,
        ensures current == total, dst.realizes(current),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior=keys.remaining();
        let ghost before_ids=ids;
        let ghost old_candidates=pivot_candidates_pending(*src,cmp,forced,ids);
        let Some(id)=keys.next() else {
            proof {
                assert(prior.unref() =~= Seq::<usize>::empty());
                assert(ids =~= Set::<usize>::empty());
                assert(old_candidates =~= Set::<ScaledShape>::empty());
                assert(old_candidates.to_iset() =~= vstd::iset::ISet::<ScaledShape>::empty());
                lemma_fold_empty(current,op);
                assert(current==total);
            }
            break;
        };
        let ghost shape=src.flat.model@[*id];
        let ghost e=(shape,cmp_scale_of(cmp,shape));
        let ghost tail = pivot_candidates_pending(*src,cmp,forced,ids.remove(*id));
        proof {
            let rem=keys.remaining();
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*id);
            assert(ids.contains(*id));
            assert(src.flat.comparisons@.contains(*id));
            lemma_indexed_pivot_pending_remove(*src,cmp,forced,ids,*id);
            ids=ids.remove(*id);
            assert(ids =~= rem.unref().to_set());
            assert(ids.subset_of(before_ids));
            lemma_indexed_comparison_group(*src,model.cmps,*id);
            lemma_scale_filter_group(model.cmps,shape);
        }
        let row=src.rows.get(id).unwrap();
        proof { lemma_indexed_zero_coefficient(row@); }
        let Some(coefficient)=row.get(&0) else {
            proof {
                let all=cmp.map(|x: ScaledShape|x.0);
                assert(!all.contains(shape)) by {
                    if all.contains(shape) {
                        let x=choose|x: ScaledShape| #[trigger] cmp.contains(x) && x.0==shape;
                        assert(coeff(x.0,0)!=0);
                    }
                };
                assert(!whole.contains(e));
            }
            continue;
        };
        let scale=src.scales.get(id).unwrap();
        proof {
            assert(scaled_cmp_items(cmp,shape)==scaled_cmp_items(model.cmps,shape));
            assert(scale.view_int()==e.1 && e.1>0);
            let group=scaled_cmp_items(cmp,shape);
            assert(group.len()>0);
            let one=group.choose();
            assert(group.contains(one));
            assert(cmp.contains(one) && one.0==shape);
            assert(cmp.map(|x: ScaledShape| x.0).contains(shape));
        }
        let abs=coefficient.abs_int();
        let cutoff=exact_positive_quotient(&abs,scale);
        if minimum.lt_int(&cutoff) {
            proof {
                let unlucky=choose|y:Shape| #[trigger] forced.contains(y)
                    && minimum.view_int()==a_abs(coeff(y,0));
                assert(!whole.contains(e));
            }
            continue;
        }
        proof {
            assert forall|y: Shape| #[trigger] forced.contains(y)
                implies a_abs(coeff(e.0,0))/e.1 <= a_abs(coeff(y,0)) by {};
            assert(whole.contains(e));
            assert(tail.insert(e) =~= old_candidates);
            assert(tail.to_iset().insert(e) =~= old_candidates.to_iset());
            lemma_fold_insert(tail.to_iset(),current,op,e);
            lemma_shape_set_fold_seed(tail,op,current,e);
            assert(tail.fold(op(current,e),op)==total);
        }
        let made=lia_emit_indexed_pivot(src,row,scale,Ghost(e),Ghost(model))?;
        let ghost step=under_pivot(e,cmp,mods);
        dst=lia_merge_indexed(dst,made,false,Ghost(current),Ghost(step))?;
        proof { current=op(current,e); }
    }
    proof {
        lemma_pivot_candidate_fold_model(model,cmp,mods,forced);
        assert(current==total);
        let canonical = |a:Admission,e:ScaledShape| merge_shapes(a,under_pivot(e,cmp,mods),false);
        assert(op =~= canonical);
        assert(current==whole.fold(pass,canonical));
    }
    if src.branch.contains(&0) {
        proof {
            assert(src.branch_indices().contains(0));
            assert(model.branch.contains(0));
        }
        lia_collect_all_branch_vars(&mut dst,Ghost(current.cmps),Ghost(current.mods));
    } else {
        proof {
            assert(!model.branch.contains(0)) by {
                if model.branch.contains(0) {
                    let k=choose|k:usize| #[trigger] src.branch@.contains(k) && k as int==0;
                    assert(k==0);
                }
            };
        }
    }
    proof {
        let branch=if model.branch.contains(0) { all_shape_vars(current) } else { current.branch };
        let facts=Admission { branch, ..current };
        assert(dst.realizes(facts));
        lemma_indexed_summary_variant(facts,dst);
        lemma_indexed_summary_full(dst,current.cmps,current.mods,current.forced,branch);
        assert(pivot_project(model,cmp,mods,forced)==summary(current.ok,
            current.cmps,current.mods,current.forced,branch));
    }
    if dst.flat.within_limits() {
        assert(dst.realizes(pivot_project(model,cmp,mods,forced)));
        Ok(dst)
    } else {
        Err(LiaCompileError::ModulusPeriodOverflow)
    }
}
spec fn indexed_symbolic_index(index: usize, scopes: Seq<BinderKind>) -> bool {
    index > 0 && (index>scopes.len() ||
        scopes[scopes.len() as int - index as int] == BinderKind::Project)
}

#[verifier::spinoff_prover]
fn lia_has_indexed_symbolic_outer(vars:&BTreeSet<usize>, scopes:&[BinderKind]) -> (out:bool)
    ensures out == (exists|k:usize| #[trigger] vars@.contains(k) && indexed_symbolic_index(k,scopes@)),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::group_set_lemmas;
    let mut keys=vars.iter();
    loop
        invariant keys.decrease() is Some,
            keys.remaining().no_duplicates(),
            keys.remaining().unref().to_set().subset_of(vars@),
            forall|k: usize| #[trigger] vars@.contains(k) && !keys.remaining().unref().to_set().contains(k)
                ==> !indexed_symbolic_index(k,scopes@),
        decreases keys.decrease().unwrap(),
    {
        let ghost prior=keys.remaining();
        let ghost ids=prior.unref().to_set();
        let Some(k)=keys.next() else {
            assert(prior.unref() =~= Seq::<usize>::empty());
            assert(ids =~= Set::<usize>::empty());
            return false;
        };
        let ghost rem=keys.remaining();
        let ghost todo=rem.unref().to_set();
        proof {
            assert(rem =~= prior.drop_first());
            lemma_index_ids_head(prior,rem,*k);
            assert(todo.subset_of(ids));
            assert(ids.contains(*k));
            assert(vars@.contains(*k));
        }
        let symbolic=*k!=0 && (*k>scopes.len() || matches!(scopes[scopes.len()-*k],BinderKind::Project));
        assert(symbolic==indexed_symbolic_index(*k,scopes@));
        if symbolic { return true; }
        assert forall|i:usize| #[trigger] vars@.contains(i) && !todo.contains(i)
            implies !indexed_symbolic_index(i,scopes@) by {
            if i!=*k { assert(!ids.contains(i)); }
        };
    }
}

proof fn lemma_indexed_symbolic_model(
    vars: Set<usize>, model:Set<int>, scopes:Seq<BinderKind>, mask:Seq<bool>,
)
    requires vars.map(|k:usize| k as int)==model, affine_binder_view(scopes)==mask,
    ensures (exists|k:usize| #[trigger] vars.contains(k) && indexed_symbolic_index(k,scopes))
        == (exists|v:int| #[trigger] model.contains(v) && v>0
            && (v>mask.len() || mask[v-1])),
{
    broadcast use vstd::set::group_set_lemmas;
    if exists|k:usize| #[trigger] vars.contains(k) && indexed_symbolic_index(k,scopes) {
        let k=choose|k:usize| #[trigger] vars.contains(k) && indexed_symbolic_index(k,scopes);
        let v=k as int;
        assert(model.contains(v));
        if v<=mask.len() { assert(mask[v-1]==(scopes[scopes.len() as int-v]==BinderKind::Project)); }
    }
    if exists|v:int| #[trigger] model.contains(v) && v>0 && (v>mask.len() || mask[v-1]) {
        let v=choose|v:int| #[trigger] model.contains(v) && v>0 && (v>mask.len() || mask[v-1]);
        let k=choose|k:usize| #[trigger] vars.contains(k) && k as int==v;
        assert(indexed_symbolic_index(k,scopes));
    }
}

spec fn indexed_frame_binder(frame: SummaryFrame<'_>) -> Option<BinderKind> {
    match frame {
        SummaryFrame::Finish(p,_,_) => match *p {
            LiaQueryPlan::Adom(_) => Some(BinderKind::Adom),
            LiaQueryPlan::Project(_) => Some(BinderKind::Project),
            _=>None,
        },
        _=>None,
    }
}

spec fn indexed_work_binders(work: Seq<SummaryFrame<'_>>) -> Seq<BinderKind>
    decreases work.len(),
{
    if work.len()==0 { Seq::empty() } else {
        let p=indexed_work_binders(work.drop_last());
        match indexed_frame_binder(work.last()) {
            Some(kind)=>p.push(kind),
            None=>p,
        }
    }
}

spec fn indexed_frame_mask(frame: SummaryFrame<'_>) -> Seq<bool> {
    match frame { SummaryFrame::Visit(_,_,mask) | SummaryFrame::Finish(_,_,mask) => mask@ }
}

spec fn indexed_work_masks_valid(work: Seq<SummaryFrame<'_>>, initial:Seq<BinderKind>) -> bool {
    forall|i: int| 0<=i<work.len() ==> #[trigger] indexed_frame_mask(work[i])
        == affine_binder_view(initial+indexed_work_binders(work.take(i)))
}

proof fn lemma_indexed_scope_frame_push(
    work: Seq<SummaryFrame<'_>>, initial:Seq<BinderKind>, frame:SummaryFrame<'_>,
)
    ensures
        indexed_work_binders(work.push(frame)) == match indexed_frame_binder(frame) {
            Some(kind)=>indexed_work_binders(work).push(kind),
            None=>indexed_work_binders(work),
        },
        indexed_work_masks_valid(work.push(frame),initial)
            == (indexed_work_masks_valid(work,initial) && indexed_frame_mask(frame)
                == affine_binder_view(initial+indexed_work_binders(work))),
{
    let n=work.push(frame);
    assert(n.drop_last() =~= work);
    assert(n.last()==frame);
    if indexed_work_masks_valid(work,initial) && indexed_frame_mask(frame)
        == affine_binder_view(initial+indexed_work_binders(work)) {
        assert forall|i: int| 0<=i<n.len() implies #[trigger] indexed_frame_mask(n[i])
            == affine_binder_view(initial+indexed_work_binders(n.take(i))) by {
            if i<work.len() {
                assert(n[i]==work[i]);
                assert(n.take(i) =~= work.take(i));
            } else {
                assert(n[i]==frame && n.take(i) =~= work);
            }
        };
    }
    if indexed_work_masks_valid(n,initial) {
        assert(n.take(work.len() as int) =~= work);
        assert(indexed_frame_mask(frame)==affine_binder_view(initial+indexed_work_binders(work)));
        assert forall|i: int| 0<=i<work.len() implies #[trigger] indexed_frame_mask(work[i])
            == affine_binder_view(initial+indexed_work_binders(work.take(i))) by {
            assert(n[i]==work[i] && n.take(i) =~= work.take(i));
        };
    }
}

proof fn lemma_indexed_binder_prepend(
    scopes: Seq<BinderKind>, kind: BinderKind,
)
    ensures affine_binder_view(scopes.push(kind)) == seq![kind==BinderKind::Project]+affine_binder_view(scopes),
{
    let a=affine_binder_view(scopes.push(kind));
    let b=seq![kind==BinderKind::Project]+affine_binder_view(scopes);
    assert(a =~= b) by {
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==b[i] by {
            if i>0 {
                assert(scopes.push(kind)[scopes.len() as int-i]==scopes[scopes.len() as int-i]);
            }
        };
    };
}

fn lia_copy_indexed_binders(src:&[BinderKind]) -> (out:Vec<BinderKind>)
    ensures out@ == src@,
{
    let mut out=Vec::new();
    let mut i=0;
    while i<src.len()
        invariant i<=src.len(), out@ == src@.take(i as int),
        decreases src.len()-i,
    {
        out.push(src[i]);
        assert(src@.take(i as int+1) =~= src@.take(i as int).push(src@[i as int]));
        i+=1;
    }
    assert(src@.take(i as int) =~= src@);
    out
}

spec fn relation_footprint(args: Seq<ConstIntAffineExpr>) -> ShapeFootprint {
    ShapeFootprint { cmp: relation_nonempty_shapes(args), mods: Set::empty() }
}

proof fn lemma_relation_footprint(q: LiaQueryPlan,b: Seq<bool>)
    requires q is Rel,
    ensures shape_footprint(affine_summary(q,b)) == relation_footprint(q->Rel_args@),
{
    broadcast use vstd::set::group_set_lemmas;
    reveal_with_fuel(affine_summary,1);
    let args = q->Rel_args@;
    let items = args.to_set().map(|e: ConstIntAffineExpr| (shape_of(e),1int));
    lemma_nonempty_shapes_idem(items);
    let cards = nonempty_shapes(items).map(|p: ScaledShape| p.0);
    let distinct = relation_nonempty_shapes(args);
    assert forall|a: Shape| #[trigger] cards.contains(a) == distinct.contains(a) by {
        if cards.contains(a) {
            let item = choose|p: ScaledShape| #[trigger] nonempty_shapes(items).contains(p) && p.0 == a;
            assert(items.contains(item));
            let x = choose|x: ConstIntAffineExpr| #[trigger] args.to_set().contains(x)
                && item == (shape_of(x),1int);
            assert(a.len() > 0 && distinct.contains(a));
        }
        if distinct.contains(a) {
            let x = choose|x: ConstIntAffineExpr| #[trigger] args.to_set().contains(x) && shape_of(x) == a;
            assert(items.contains((a,1int)));
            assert(nonempty_shapes(items).contains((a,1int)));
        }
    };
    assert(cards =~= distinct);
    let s = affine_summary(q,b);
    assert(shape_footprint(s).cmp == cards);
    assert(shape_footprint(s).mods =~= Set::<ScaledShape>::empty());
}

#[verifier::spinoff_prover]
fn lia_flat_collect_relation(state: &mut FlatShapeSet,args: &[ConstIntAffineExpr]) -> (out: bool)
    requires old(state).wf(), shape_footprint_cap(old(state).footprint()),
    ensures
        final(state).wf(),
        out == (shape_footprint_cap(shape_footprint_union(old(state).footprint(),relation_footprint(args@)))
            && forall|i: int| 0 <= i < args@.len() ==> bounded_shape(shape_of(#[trigger] args@[i]))),
        out ==> final(state).footprint() == shape_footprint_union(old(state).footprint(),relation_footprint(args@)),
{
    broadcast use vstd::set::group_set_lemmas;
    let ghost initial = state.footprint();
    let mut i = 0;
    proof {
        assert(args@.take(0) =~= Seq::<ConstIntAffineExpr>::empty());
        assert(relation_nonempty_shapes(args@.take(0)) =~= Set::<Shape>::empty());
        assert(initial.cmp.union(Set::empty()) =~= initial.cmp);
        assert(initial.mods.union(Set::empty()) =~= initial.mods);
    }
    while i < args.len()
        invariant
            initial == old(state).footprint(),
            state.wf(),
            i <= args.len(),
            state.footprint() == shape_footprint_union(initial,relation_footprint(args@.take(i as int))),
            shape_footprint_cap(state.footprint()),
            forall|j: int| 0 <= j < i ==> bounded_shape(shape_of(#[trigger] args@[j])),
        decreases args.len() - i,
    {
        let expr = &args[i];
        let coeff = homogeneous_coefficients(expr,None);
        proof { lemma_homogeneous_shape(*expr,None,coeff@); }
        let ghost prior = state.footprint();
        if lia_flat_insert_coefficients(state,&coeff,None).is_err() {
            assert(!bounded_shape(shape_of(args@[i as int])));
            return false;
        }
        let ghost one = footprint_single(shape_of(*expr),None);
        proof {
            let previous = relation_footprint(args@.take(i as int));
            let next = relation_footprint(args@.take(i as int+1));
            assert(args@.take(i as int+1) =~= args@.take(i as int).push(*expr));
            lemma_relation_append_shape(args@.take(i as int),*expr);
            assert(next.cmp =~= previous.cmp.union(one.cmp));
            assert(next.mods =~= previous.mods.union(one.mods));
            assert(next == shape_footprint_union(previous,one));
            lemma_shape_footprint_assoc(initial,previous,one);
            assert(state.footprint() == shape_footprint_union(initial,next));
        }
        if !state.within_limits() {
            proof {
                let previous = args@.take(i as int+1);
                let current = relation_footprint(previous);
                let full = relation_footprint(args@);
                assert(previous.to_set().subset_of(args@.to_set()));
                assert forall|a: Shape| #[trigger] current.cmp.contains(a)
                    implies full.cmp.contains(a) by {
                    let x = choose|x: ConstIntAffineExpr| #[trigger] previous.to_set().contains(x) && shape_of(x) == a;
                    assert(args@.to_set().contains(x));
                };
                let head = shape_footprint_union(initial,current);
                let all = shape_footprint_union(initial,full);
                vstd::set_lib::lemma_len_subset(head.cmp,all.cmp);
                vstd::set_lib::lemma_len_subset(head.mods,all.mods);
            }
            return false;
        }
        i += 1;
    }
    assert(args@.take(i as int) =~= args@);
    true
}

proof fn lemma_lia_footprint_single_tp(v: usize,b: Seq<bool>)
    ensures
        shape_footprint(affine_summary(LiaQueryPlan::Tp(v),b))
            == footprint_single(Map::empty().insert(v as int,1int),None),
        affine_summary(LiaQueryPlan::Tp(v),b).ok,
{
    broadcast use vstd::set::group_set_lemmas;
    let a = Map::empty().insert(v as int,1int);
    let s = affine_summary(LiaQueryPlan::Tp(v),b);
    lemma_single_shape_summary_ok(a,None);
    assert(bounded_shape(a));
    assert(a.dom().contains(v as int));
    assert(a.len() > 0);
    lemma_footprint_comparison_single(a,true,false);
}

#[verifier::spinoff_prover]
fn lia_flat_insert_atom(s: &mut FlatShapeSet,a: &ConstIntAtom,_b: &[BinderKind]) -> (out: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        out == affine_summary(LiaQueryPlan::Atom(*a),affine_binder_view(_b@)).ok,
        out ==> final(s).footprint() == shape_footprint_union(old(s).footprint(),
            shape_footprint(affine_summary(LiaQueryPlan::Atom(*a),affine_binder_view(_b@)))),
{
    let ghost binders = affine_binder_view(_b@);
    let ghost leaf = LiaQueryPlan::Atom(*a);
    assert(affine_summary(leaf,binders).ok == affine_summary(leaf,Seq::empty()).ok);
    let Ok(coeff) = checked_affine_atom_shape(a) else { return false; };
    let modulus = match a {
        ConstIntAtom::Cmp { .. } => None,
        ConstIntAtom::Congr { modulus, .. } => Some(*modulus as usize),
    };
    proof {
        lemma_affine_shapes_wf(leaf,binders);
        lemma_lia_footprint_single_atom(*a,binders);
        match a {
            ConstIntAtom::Cmp { lhs,rhs,.. } => {
                let v = combine_shape(1,shape_of(*lhs),-1,shape_of(*rhs));
                lemma_single_shape_summary_ok(v,None);
                assert(bounded_shape(v));
            },
            ConstIntAtom::Congr { expr,modulus,.. } => {
                lemma_single_shape_summary_ok(shape_of(*expr),Some(*modulus as int));
            },
        }
    }
    lia_flat_insert_coefficients(s,&coeff,modulus).is_ok()
}

#[verifier::spinoff_prover]
fn lia_flat_insert_tp(state: &mut FlatShapeSet,v: usize,_b: &[BinderKind])
    requires old(state).wf(),
    ensures final(state).wf(),
        final(state).footprint() == shape_footprint_union(old(state).footprint(),
            shape_footprint(affine_summary(LiaQueryPlan::Tp(v),affine_binder_view(_b@)))),
{
    let ghost binders = affine_binder_view(_b@);
    let e = ConstIntAffineExpr::Var(v);
    let coeff = homogeneous_coefficients(&e,None);
    proof {
        lemma_homogeneous_shape(e,None,coeff@);
        lemma_lia_footprint_single_tp(v,binders);
        assert(bounded_shape(shape_of(e)));
    }
    let _out = lia_flat_insert_coefficients(state,&coeff,None);
    assert(_out.is_ok());
}

#[verifier::spinoff_prover]
fn lia_try_flat_shapes(root: &LiaQueryPlan, binders: &[BinderKind]) -> (out: Option<bool>)
    ensures out is Some ==> out->0 == affine_summary(*root,affine_binder_view(binders@)).ok,
{
    broadcast use vstd::set::group_set_lemmas;
    let mut work = Vec::new();
    let mut state = FlatShapeSet::new();
    work.push(root);
    let ghost b = affine_binder_view(binders@);
    proof { lemma_lia_footprint_start(root,b); }
    while work.len() != 0
        invariant
            b == affine_binder_view(binders@),
            state.wf(),
            shape_footprint_cap(state.footprint()),
            footprint_pending_admission(work@,b,state.footprint()) == affine_summary(*root,b).ok,
        decreases pending_flat_weight(work@),
    {
        let ghost prior = work@;
        let ghost seen = state.footprint();
        let node = work.pop().unwrap();
        let ghost rest = work@;
        let ghost a = affine_summary(*node,b);
        proof {
            assert(prior =~= rest.push(node));
            lemma_pending_flat_weight(rest,node);
            lemma_pending_lia_footprint_push(rest,node,b);
        }
        match node {
            LiaQueryPlan::Project(_) | LiaQueryPlan::Adom(_) => return None,
            LiaQueryPlan::Atom(a) => {
                if !lia_flat_insert_atom(&mut state,a,binders) {
                    return Some(false);
                }
                proof { lemma_lia_footprint_consume(rest,node,b,seen); }
            },
            LiaQueryPlan::Tp(v) => {
                lia_flat_insert_tp(&mut state,*v,binders);
                proof {
                    lemma_lia_footprint_single_tp(*v,b);
                    lemma_lia_footprint_consume(rest,node,b,seen);
                }
            },
            LiaQueryPlan::Rel { args,.. } => {
                let enough = lia_flat_collect_relation(&mut state,args.as_slice());
                proof {
                    lemma_relation_shape_admission(*node,b);
                    lemma_relation_footprint(*node,b);
                    if !enough && affine_summary(*root,b).ok {
                        let head = shape_footprint(a);
                        let tail = pending_lia_footprint(rest,b).1;
                        let all = shape_footprint_union(shape_footprint_union(head,tail),seen);
                        let sub = shape_footprint_union(seen,head);
                        assert(a.ok);
                        assert(shape_footprint_cap(all));
                        vstd::set_lib::lemma_len_subset(sub.cmp,all.cmp);
                        vstd::set_lib::lemma_len_subset(sub.mods,all.mods);
                        assert(shape_footprint_cap(sub));
                        assert(forall|i: int| 0 <= i < args@.len()
                            ==> bounded_shape(shape_of(#[trigger] args@[i])));
                        assert(false);
                    }
                }
                if !enough { return Some(false); }
                proof {
                    lemma_shape_footprint_union_bound(seen,shape_footprint(a));
                    assert(a.ok);
                    lemma_lia_footprint_consume(rest,node,b,seen);
                }
            },
            LiaQueryPlan::Neg(p) => {
                proof {
                    lemma_neg_shape_keeps_valid(**p,b);
                    lemma_lia_footprint_neg(**p,b);
                    lemma_lia_footprint_replace(rest,node,p,b,seen);
                    lemma_pending_flat_weight(rest,p);
                }
                work.push(p);
            },
            LiaQueryPlan::Prev(iv,p) | LiaQueryPlan::Next(iv,p)
            | LiaQueryPlan::Once(iv,p) | LiaQueryPlan::Eventually(iv,p) => {
                if !iv.is_well_formed() {
                    return Some(false);
                }
                let ghost branching = matches!(*node,LiaQueryPlan::Once(_,_) | LiaQueryPlan::Eventually(_,_));
                proof {
                    let child = affine_summary(**p,b);
                    lemma_affine_shapes_wf(**p,b);
                    lemma_clear_shape_keeps_valid(child,branching);
                    lemma_clear_shape_footprint(child,branching);
                    assert(a == clear_equalities(child,branching));
                    lemma_lia_footprint_replace(rest,node,p,b,seen);
                    lemma_pending_flat_weight(rest,p);
                }
                work.push(p);
            },
            LiaQueryPlan::Conj(p,q) | LiaQueryPlan::Disj(p,q) => {
                let ghost disj = matches!(*node,LiaQueryPlan::Disj(_, _));
                proof {
                    lemma_lia_footprint_expand_binary(rest,node,p,q,b,seen,disj);
                    lemma_pending_flat_weight(rest,q);
                    lemma_pending_flat_weight(rest.push(q),p);
                }
                work.push(q);
                work.push(p);
            },
            LiaQueryPlan::Since(iv,p,q) | LiaQueryPlan::Until(iv,p,q) => {
                if !iv.is_well_formed() {
                    return Some(false);
                }
                proof {
                    lemma_lia_footprint_expand_binary(rest,node,p,q,b,seen,true);
                    lemma_pending_flat_weight(rest,q);
                    lemma_pending_flat_weight(rest.push(q),p);
                }
                work.push(q);
                work.push(p);
            },
        }
        if !state.within_limits() {
            proof {
                let pending = pending_lia_footprint(work@,b).1;
                lemma_shape_footprint_union_bound(pending,state.footprint());
            }
            return Some(false);
        }
    }
    proof {
        let checked = state.footprint();
        assert(work@ =~= Seq::<&LiaQueryPlan>::empty());
        assert(Set::<Shape>::empty().union(checked.cmp) =~= checked.cmp);
        assert(Set::<ScaledShape>::empty().union(checked.mods) =~= checked.mods);
    }
    Some(true)
}

#[verifier::spinoff_prover]
fn lia_check_affine_spine(root: &LiaQueryPlan)
    -> (res: Result<Option<(&LiaQueryPlan, Vec<BinderKind>)>, LiaCompileError>)
    ensures
        match res {
            Ok(Some((p, binders))) => affine_summary(*root,Seq::empty()).ok
                == affine_summary(*p,affine_binder_view(binders@)).ok
                && (forall|i: int| 0 <= i < binders@.len() ==> #[trigger] binders@[i] == BinderKind::Adom),
            Ok(None) => affine_summary(*root,Seq::empty()).ok,
            Err(_) => !affine_summary(*root,Seq::empty()).ok,
        },
{
    let mut node = root;
    let mut binders = Vec::new();
    assert(affine_binder_view(binders@) =~= Seq::<bool>::empty());
    loop
        invariant
            affine_summary(*root,Seq::empty()).ok == affine_summary(*node,affine_binder_view(binders@)).ok,
            forall|i: int| 0 <= i < binders@.len() ==> #[trigger] binders@[i] == BinderKind::Adom,
        decreases lia_arity_query_weight(*node),
    {
        match node {
            LiaQueryPlan::Atom(a) => {
                checked_affine_atom_shape(a)?;
                return Ok(None);
            },
            LiaQueryPlan::Tp(_) => {
                proof { lemma_affine_tp_admitted(*node);
                    assert(affine_summary(*node,affine_binder_view(binders@))
                        == affine_summary(*node,Seq::empty())); }
                return Ok(None);
            },
            LiaQueryPlan::Rel { args, .. } => {
                proof { lemma_relation_shape_admission(*node,affine_binder_view(binders@)); }
                lia_check_relation_shapes(args.as_slice())?;
                return Ok(None);
            },
            LiaQueryPlan::Neg(p) => {
                proof { lemma_neg_shape_keeps_valid(**p,affine_binder_view(binders@)); }
                node = p;
            },
            LiaQueryPlan::Prev(iv,p) | LiaQueryPlan::Next(iv,p)
            | LiaQueryPlan::Once(iv,p) | LiaQueryPlan::Eventually(iv,p) => {
                if !iv.is_well_formed() {
                    return Err(LiaCompileError::MalformedInterval);
                }
                proof {
                    let b = affine_binder_view(binders@);
                    let s = affine_summary(**p,b);
                    lemma_affine_shapes_wf(**p,b);
                    lemma_clear_shape_keeps_valid(s,matches!(*node, LiaQueryPlan::Once(_,_) | LiaQueryPlan::Eventually(_,_)));
                }
                node = p;
            },
            LiaQueryPlan::Adom(p) => {
                let ghost old_binders = affine_binder_view(binders@);
                binders.push(BinderKind::Adom);
                proof {
                    let b = affine_binder_view(binders@);
                    assert(b =~= seq![false] + old_binders);
                    let s = affine_summary(**p,b);
                    lemma_affine_shapes_wf(**p,b);
                    lemma_drop_shape_keeps_valid(s,false);
                    lemma_clear_shape_keeps_valid(drop_shape_var(s,false),true);
                }
                node = p;
            },
            _ => return Ok(Some((node,binders))),
        }
    }
}

fn lia_next_affine_admission<'a>(stack: &mut Vec<&'a LiaExecutableQuery>)
    -> (res: Result<Option<(&'a LiaQueryPlan, Vec<BinderKind>)>, LiaCompileError>)
    ensures
        match res {
            Ok(Some((p, binders))) => (pending_lia_admission(old(stack)@)
                == (affine_summary(*p, affine_binder_view(binders@)).ok && pending_lia_admission(final(stack)@)))
                && (forall|i: int| 0 <= i < binders@.len() ==> #[trigger] binders@[i] == BinderKind::Adom),
            Ok(None) => pending_lia_admission(old(stack)@) && final(stack)@.len() == 0,
            Err(_) => !pending_lia_admission(old(stack)@),
        },
{
    let ghost initial = stack@;
    loop
        invariant
            initial == old(stack)@,
            pending_lia_admission(stack@) == pending_lia_admission(initial),
        decreases lia_admission_pending_weight(stack@),
    {
        let ghost prior = stack@;
        assert(pending_lia_admission(prior) == pending_lia_admission(initial));
        match lia_admission_step(stack) {
            LiaAdmissionStep::Continue => {},
            LiaAdmissionStep::Affine(plan) => {
                assert(pending_lia_admission(prior)
                    == (affine_summary(*plan, Seq::empty()).ok && pending_lia_admission(stack@)));
                if let Some(remainder) = lia_check_affine_spine(plan)? {
                    return Ok(Some(remainder));
                }
            },
            LiaAdmissionStep::Parametric(matrix) => {
                if !matrix.is_wf() {
                    return Err(LiaCompileError::ModulusPeriodOverflow);
                }
                proof { reveal(lia_query_wf_spec); }
            },
            LiaAdmissionStep::MalformedInterval => {
                assert(!pending_lia_admission(prior));
                return Err(LiaCompileError::MalformedInterval);
            },
            LiaAdmissionStep::Done => return Ok(None),
        }
    }
}

/// Runtime well-formedness check verifying all intervals and moduli in `q`.
#[verifier::external_body]
pub fn lia_query_is_wf(q: &LiaExecutableQuery) -> (b: bool)
    ensures
        b == lia_query_wf_spec(*q),
{
    q.is_wf()
}

/// Trace-independent Presburger CTRA plan with certified finite horizon (`CRV.LiaCTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct LiaCTRAPlan {
    pub(crate) body: LiaExecutableQuery,
    pub(crate) past: ExactRat,
    pub(crate) future: ExactRat,
}

pub(crate) fn build_lia_ctra(body: LiaExecutableQuery, past: ExactRat, future: ExactRat)
    -> (out: LiaCTRAPlan)
    ensures
        out.body_spec() == body,
        out.past_spec() == past,
        out.future_spec() == future,
{
    LiaCTRAPlan { body, past, future }
}

impl LiaCTRAPlan {
    pub closed spec fn body_spec(&self) -> LiaExecutableQuery {
        self.body
    }

    pub closed spec fn past_spec(&self) -> ExactRat {
        self.past
    }

    pub closed spec fn future_spec(&self) -> ExactRat {
        self.future
    }

    pub fn body(&self) -> (res: &LiaExecutableQuery)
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
        lia_query_wf_spec(self.body_spec())
            && self.past_spec().wf()
            && self.future_spec().wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past_spec().view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future_spec().view_rat())
    }
}

pub open spec fn presburger_eval_poly(f: IntPoly, env: Seq<int>) -> int
    decreases f,
{
    match f {
        IntPoly::Const(n) => n.view_int(),
        IntPoly::Var(v) => presburger_env_at(env, v),
        IntPoly::Add(p, q) => (presburger_eval_poly(*p, env) + presburger_eval_poly(*q, env)),
        IntPoly::Sub(p, q) => (presburger_eval_poly(*p, env) - presburger_eval_poly(*q, env)),
        IntPoly::Mul(p, q) => (presburger_eval_poly(*p, env) * presburger_eval_poly(*q, env)),
    }
}

pub open spec fn presburger_eval_affine(f: ConstIntAffineExpr, env: Seq<int>) -> int
    decreases f,
{
    match f {
        ConstIntAffineExpr::Const(n) => n.view_int(),
        ConstIntAffineExpr::Var(v) => presburger_env_at(env, v),
        ConstIntAffineExpr::Add(p, q) => (presburger_eval_affine(*p, env) + presburger_eval_affine(*q, env)),
        ConstIntAffineExpr::Sub(p, q) => (presburger_eval_affine(*p, env) - presburger_eval_affine(*q, env)),
        ConstIntAffineExpr::Smul(n, p) => (n.view_int() * presburger_eval_affine(*p, env)),
    }
}

pub open spec fn presburger_eval_atom(f: IntArithAtom, env: Seq<int>) -> bool {
    match f {
        IntArithAtom::Cmp { op, lhs: p, rhs: q, .. } => cmp_eval_int_spec(op, presburger_eval_poly(p, env), presburger_eval_poly(q, env)),
        IntArithAtom::Congr { expr: p, modulus, rem, .. } => (0 < (modulus as int) && (presburger_eval_poly(p, env) % (modulus as int)) == (rem.view_int() % (modulus as int))),
    }
}

pub open spec fn presburger_eval_const_atom(f: ConstIntAtom, env: Seq<int>) -> bool {
    match f {
        ConstIntAtom::Cmp { op, lhs: p, rhs: q, .. } => cmp_eval_int_spec(op, presburger_eval_affine(p, env), presburger_eval_affine(q, env)),
        ConstIntAtom::Congr { expr: p, modulus, rem, .. } => (0 < (modulus as int) && (presburger_eval_affine(p, env) % (modulus as int)) == (rem.view_int() % (modulus as int))),
    }
}

pub open spec fn presburger_eval_param_atom(f: ParametricLiaAtom, env: Seq<int>, z: int) -> bool {
    match f {
        ParametricLiaAtom::Cmp { slope, bound, op, .. } => cmp_eval_int_spec(op, (presburger_eval_slope(slope, env) * z), presburger_eval_poly(bound, env)),
        ParametricLiaAtom::Congr { slope, intercept, modulus, rem, .. } => (0 < (modulus as int) && (((presburger_eval_slope(slope, env) * z) + presburger_eval_poly(intercept, env)) % (modulus as int)) == (rem.view_int() % (modulus as int))),
    }
}

pub open spec fn presburger_eval_param(f: ParametricLiaMatrix, env: Seq<int>, z: int) -> bool
    decreases f,
{
    match f {
        ParametricLiaMatrix::Atom(a) => presburger_eval_param_atom(a, env, z),
        ParametricLiaMatrix::Neg(p) => !(presburger_eval_param(*p, env, z)),
        ParametricLiaMatrix::Conj(p, q) => (presburger_eval_param(*p, env, z) && presburger_eval_param(*q, env, z)),
        ParametricLiaMatrix::Disj(p, q) => (presburger_eval_param(*p, env, z) || presburger_eval_param(*q, env, z)),
    }
}

pub open spec fn presburger_int_range(i: int, lo: int, hi: int) -> bool {
    lo <= i < hi
}

pub open spec fn presburger_eval_formula(f: IntFormula, trace: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(a) => presburger_eval_atom(a, env),
        IntFormula::Rel { rel, args, .. } => presburger_formula_rel_holds(trace.snapshots_spec()[i], rel, args@, env),
        IntFormula::Tp(v) => ((((trace.base_idx_spec() as int) as int) + (i as int)) == presburger_env_at(env, v)),
        IntFormula::Neg(p) => !(presburger_eval_formula(*p, trace, i, lo, hi, env)),
        IntFormula::Conj(p, q) => (presburger_eval_formula(*p, trace, i, lo, hi, env) && presburger_eval_formula(*q, trace, i, lo, hi, env)),
        IntFormula::Disj(p, q) => (presburger_eval_formula(*p, trace, i, lo, hi, env) || presburger_eval_formula(*q, trace, i, lo, hi, env)),
        IntFormula::Prev(interval, p) => (lo < i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[(i - 1)].view_rat())) && presburger_eval_formula(*p, trace, (i - 1), lo, hi, env))),
        IntFormula::Once(interval, p) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[j].view_rat())) && presburger_eval_formula(*p, trace, j, lo, hi, env)))),
        IntFormula::Since(interval, p, q) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[j].view_rat())) && (presburger_eval_formula(*q, trace, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_formula(*p, trace, k, lo, hi, env)))))))),
        IntFormula::Next(interval, p) => ((i + 1) < hi && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[(i + 1)].view_rat(), trace.ts_spec()[i].view_rat())) && presburger_eval_formula(*p, trace, (i + 1), lo, hi, env))),
        IntFormula::Eventually(interval, p) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[j].view_rat(), trace.ts_spec()[i].view_rat())) && presburger_eval_formula(*p, trace, j, lo, hi, env)))),
        IntFormula::Until(interval, p, q) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[j].view_rat(), trace.ts_spec()[i].view_rat())) && (presburger_eval_formula(*q, trace, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_formula(*p, trace, k, lo, hi, env)))))))),
        IntFormula::ExAdom(p) => (exists|a: int| #![trigger Seq::<int>::empty().push(a)] (presburger_value_in_window(trace, lo, hi, a) && presburger_eval_formula(*p, trace, i, lo, hi, (seq![a] + env)))),
        IntFormula::ExZ(p) => (exists|a: int| #![trigger Seq::<int>::empty().push(a)] presburger_eval_formula(*p, trace, i, lo, hi, (seq![a] + env))),
    }
}

proof fn lemma_int_domain_rebase(
    t: IntIndexedTrace, w: IntIndexedTrace, lo: int, hi: int, value: int,
)
    requires
        0 <= lo < hi <= t.snapshots_spec().len(),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        presburger_value_in_window(t, lo, hi, value)
            == presburger_value_in_window(w, 0, hi - lo, value),
{
    if presburger_value_in_window(t, lo, hi, value) {
        let k = choose|k: int| lo <= k < hi
            && #[trigger] int_snapshot_contains_spec(t.snapshots_spec()[k], value);
        assert(w.snapshots_spec()[k - lo] == t.snapshots_spec()[k]);
        assert(int_snapshot_contains_spec(w.snapshots_spec()[k - lo], value));
        assert(presburger_value_in_window(w, 0, hi - lo, value));
    }
    if presburger_value_in_window(w, 0, hi - lo, value) {
        let k = choose|k: int| 0 <= k < hi - lo
            && #[trigger] int_snapshot_contains_spec(w.snapshots_spec()[k], value);
        assert(w.snapshots_spec()[k] == t.snapshots_spec()[k + lo]);
        assert(int_snapshot_contains_spec(t.snapshots_spec()[k + lo], value));
        assert(presburger_value_in_window(t, lo, hi, value));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_int_formula_rebase(
    f: IntFormula, t: IntIndexedTrace, w: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>,
)
    requires
        t.wf_spec(),
        w.wf_spec(),
        0 <= lo <= i < hi <= t.ts_spec().len(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        presburger_eval_formula(f, t, i, lo, hi, env)
            == presburger_eval_formula(f, w, i - lo, 0, hi - lo, env),
    decreases f,
{
    let base = i - lo;
    let n = hi - lo;
    assert(w.ts_spec()[base] == t.ts_spec()[i]);
    match f {
        IntFormula::Atom(_) => {},
        IntFormula::Rel { .. } => {
            assert(w.snapshots_spec()[base] == t.snapshots_spec()[i]);
        },
        IntFormula::Tp(_) => {},
        IntFormula::Neg(p) => lemma_int_formula_rebase(*p, t, w, i, lo, hi, env),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
            lemma_int_formula_rebase(*p, t, w, i, lo, hi, env);
            lemma_int_formula_rebase(*q, t, w, i, lo, hi, env);
        },
        IntFormula::Prev(_, p) => {
            if lo < i {
                assert(w.ts_spec()[base - 1] == t.ts_spec()[i - 1]);
                lemma_int_formula_rebase(*p, t, w, i - 1, lo, hi, env);
            }
        },
        IntFormula::Next(_, p) => {
            if i + 1 < hi {
                assert(w.ts_spec()[base + 1] == t.ts_spec()[i + 1]);
                lemma_int_formula_rebase(*p, t, w, i + 1, lo, hi, env);
            }
        },
        IntFormula::ExAdom(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                (presburger_value_in_window(t, lo, hi, a) &&
                    presburger_eval_formula(*p, t, i, lo, hi, seq![a] + env))
                == (presburger_value_in_window(w, 0, n, a) &&
                    presburger_eval_formula(*p, w, base, 0, n, seq![a] + env)) by {
                lemma_int_domain_rebase(t, w, lo, hi, a);
                lemma_int_formula_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        IntFormula::ExZ(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                presburger_eval_formula(*p, t, i, lo, hi, seq![a] + env)
                == presburger_eval_formula(*p, w, base, 0, n, seq![a] + env) by {
                lemma_int_formula_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        IntFormula::Once(iv, p) => {
            if presburger_eval_formula(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && j <= i
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(), t.ts_spec()[j].view_rat()))
                    && presburger_eval_formula(*p, t, j, lo, hi, env);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_int_formula_rebase(*p, t, w, j, lo, hi, env);
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_formula(f, w, base, 0, n, env));
            }
            if presburger_eval_formula(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && j <= base
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[base].view_rat(), w.ts_spec()[j].view_rat()))
                    && presburger_eval_formula(*p, w, j, 0, n, env);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_int_formula_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_formula(f, t, i, lo, hi, env));
            }
        },
        IntFormula::Eventually(iv, p) => {
            if presburger_eval_formula(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && i <= j
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(), t.ts_spec()[i].view_rat()))
                    && presburger_eval_formula(*p, t, j, lo, hi, env);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_int_formula_rebase(*p, t, w, j, lo, hi, env);
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_formula(f, w, base, 0, n, env));
            }
            if presburger_eval_formula(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && base <= j
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[j].view_rat(), w.ts_spec()[base].view_rat()))
                    && presburger_eval_formula(*p, w, j, 0, n, env);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_int_formula_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_formula(f, t, i, lo, hi, env));
            }
        },
        IntFormula::Since(iv, p, q) => {
            if presburger_eval_formula(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && j <= i
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(), t.ts_spec()[j].view_rat()))
                    && presburger_eval_formula(*q, t, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k, lo, hi) ==> j < k ==> k <= i ==> presburger_eval_formula(*p, t, k, lo, hi, env));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_int_formula_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, 0, n)
                    implies (!(y < k && k <= base) || presburger_eval_formula(*p, w, k, 0, n, env)) by {
                    if y < k && k <= base {
                        let old_k = k + lo;
                        assert(presburger_int_range(old_k, lo, hi));
                        assert(j < old_k && old_k <= i);
                        assert(presburger_eval_formula(*p, t, old_k, lo, hi, env));
                        lemma_int_formula_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_formula(f, w, base, 0, n, env));
            }
            if presburger_eval_formula(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && j <= base
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[base].view_rat(), w.ts_spec()[j].view_rat()))
                    && presburger_eval_formula(*q, w, j, 0, n, env) && (forall|k: int| #[trigger] presburger_int_range(k, 0, n) ==> j < k ==> k <= base ==> presburger_eval_formula(*p, w, k, 0, n, env));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_int_formula_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, lo, hi)
                    implies (!(y < k && k <= i) || presburger_eval_formula(*p, t, k, lo, hi, env)) by {
                    if y < k && k <= i {
                        let old_k = k - lo;
                        assert(presburger_int_range(old_k, 0, n));
                        assert(j < old_k && old_k <= base);
                        assert(presburger_eval_formula(*p, w, old_k, 0, n, env));
                        lemma_int_formula_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_formula(f, t, i, lo, hi, env));
            }
        },
        IntFormula::Until(iv, p, q) => {
            if presburger_eval_formula(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && i <= j
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(), t.ts_spec()[i].view_rat()))
                    && presburger_eval_formula(*q, t, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k, lo, hi) ==> i <= k ==> k < j ==> presburger_eval_formula(*p, t, k, lo, hi, env));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_int_formula_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, 0, n)
                    implies (!(base <= k && k < y) || presburger_eval_formula(*p, w, k, 0, n, env)) by {
                    if base <= k && k < y {
                        let old_k = k + lo;
                        assert(presburger_int_range(old_k, lo, hi));
                        assert(i <= old_k && old_k < j);
                        assert(presburger_eval_formula(*p, t, old_k, lo, hi, env));
                        lemma_int_formula_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_formula(f, w, base, 0, n, env));
            }
            if presburger_eval_formula(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && base <= j
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[j].view_rat(), w.ts_spec()[base].view_rat()))
                    && presburger_eval_formula(*q, w, j, 0, n, env) && (forall|k: int| #[trigger] presburger_int_range(k, 0, n) ==> base <= k ==> k < j ==> presburger_eval_formula(*p, w, k, 0, n, env));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_int_formula_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, lo, hi)
                    implies (!(i <= k && k < y) || presburger_eval_formula(*p, t, k, lo, hi, env)) by {
                    if i <= k && k < y {
                        let old_k = k - lo;
                        assert(presburger_int_range(old_k, 0, n));
                        assert(base <= old_k && old_k < j);
                        assert(presburger_eval_formula(*p, w, old_k, 0, n, env));
                        lemma_int_formula_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_formula(f, t, i, lo, hi, env));
            }
        },
    }
}

pub open spec fn presburger_eval_affine_query(f: LiaQueryPlan, trace: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>) -> bool
    decreases f,
{
    match f {
        LiaQueryPlan::Atom(a) => presburger_eval_const_atom(a, env),
        LiaQueryPlan::Rel { rel, args, .. } => presburger_query_rel_holds(trace.snapshots_spec()[i], rel, args@, env),
        LiaQueryPlan::Tp(v) => ((((trace.base_idx_spec() as int) as int) + (i as int)) == presburger_env_at(env, v)),
        LiaQueryPlan::Neg(p) => !(presburger_eval_affine_query(*p, trace, i, lo, hi, env)),
        LiaQueryPlan::Conj(p, q) => (presburger_eval_affine_query(*p, trace, i, lo, hi, env) && presburger_eval_affine_query(*q, trace, i, lo, hi, env)),
        LiaQueryPlan::Disj(p, q) => (presburger_eval_affine_query(*p, trace, i, lo, hi, env) || presburger_eval_affine_query(*q, trace, i, lo, hi, env)),
        LiaQueryPlan::Project(p) => (exists|a: int| #![trigger Seq::<int>::empty().push(a)] presburger_eval_affine_query(*p, trace, i, lo, hi, (seq![a] + env))),
        LiaQueryPlan::Adom(p) => (exists|a: int| #![trigger Seq::<int>::empty().push(a)] (presburger_value_in_window(trace, lo, hi, a) && presburger_eval_affine_query(*p, trace, i, lo, hi, (seq![a] + env)))),
        LiaQueryPlan::Prev(interval, p) => (lo < i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[(i - 1)].view_rat())) && presburger_eval_affine_query(*p, trace, (i - 1), lo, hi, env))),
        LiaQueryPlan::Once(interval, p) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[j].view_rat())) && presburger_eval_affine_query(*p, trace, j, lo, hi, env)))),
        LiaQueryPlan::Since(interval, p, q) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[j].view_rat())) && (presburger_eval_affine_query(*q, trace, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_affine_query(*p, trace, k, lo, hi, env)))))))),
        LiaQueryPlan::Next(interval, p) => ((i + 1) < hi && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[(i + 1)].view_rat(), trace.ts_spec()[i].view_rat())) && presburger_eval_affine_query(*p, trace, (i + 1), lo, hi, env))),
        LiaQueryPlan::Eventually(interval, p) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[j].view_rat(), trace.ts_spec()[i].view_rat())) && presburger_eval_affine_query(*p, trace, j, lo, hi, env)))),
        LiaQueryPlan::Until(interval, p, q) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[j].view_rat(), trace.ts_spec()[i].view_rat())) && (presburger_eval_affine_query(*q, trace, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_affine_query(*p, trace, k, lo, hi, env)))))))),
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lia_affine_query_rebase(
    f: LiaQueryPlan, t: IntIndexedTrace, w: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>,
)
    requires
        t.wf_spec(),
        w.wf_spec(),
        0 <= lo <= i < hi <= t.ts_spec().len(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        presburger_eval_affine_query(f, t, i, lo, hi, env)
            == presburger_eval_affine_query(f, w, i - lo, 0, hi - lo, env),
    decreases f,
{
    let base = i - lo;
    let n = hi - lo;
    assert(w.ts_spec()[base] == t.ts_spec()[i]);
    match f {
        LiaQueryPlan::Atom(_) => {},
        LiaQueryPlan::Rel { .. } => {
            assert(w.snapshots_spec()[base] == t.snapshots_spec()[i]);
        },
        LiaQueryPlan::Tp(_) => {},
        LiaQueryPlan::Neg(p) => lemma_lia_affine_query_rebase(*p, t, w, i, lo, hi, env),
        LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q) => {
            lemma_lia_affine_query_rebase(*p, t, w, i, lo, hi, env);
            lemma_lia_affine_query_rebase(*q, t, w, i, lo, hi, env);
        },
        LiaQueryPlan::Prev(_, p) => {
            if lo < i {
                assert(w.ts_spec()[base - 1] == t.ts_spec()[i - 1]);
                lemma_lia_affine_query_rebase(*p, t, w, i - 1, lo, hi, env);
            }
        },
        LiaQueryPlan::Next(_, p) => {
            if i + 1 < hi {
                assert(w.ts_spec()[base + 1] == t.ts_spec()[i + 1]);
                lemma_lia_affine_query_rebase(*p, t, w, i + 1, lo, hi, env);
            }
        },
        LiaQueryPlan::Adom(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                (presburger_value_in_window(t, lo, hi, a) &&
                    presburger_eval_affine_query(*p, t, i, lo, hi, seq![a] + env))
                == (presburger_value_in_window(w, 0, n, a) &&
                    presburger_eval_affine_query(*p, w, base, 0, n, seq![a] + env)) by {
                lemma_int_domain_rebase(t, w, lo, hi, a);
                lemma_lia_affine_query_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        LiaQueryPlan::Project(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                presburger_eval_affine_query(*p, t, i, lo, hi, seq![a] + env)
                == presburger_eval_affine_query(*p, w, base, 0, n, seq![a] + env) by {
                lemma_lia_affine_query_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        LiaQueryPlan::Once(iv, p) => {
            if presburger_eval_affine_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && j <= i
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(), t.ts_spec()[j].view_rat()))
                    && presburger_eval_affine_query(*p, t, j, lo, hi, env);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_affine_query_rebase(*p, t, w, j, lo, hi, env);
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_affine_query(f, w, base, 0, n, env));
            }
            if presburger_eval_affine_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && j <= base
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[base].view_rat(), w.ts_spec()[j].view_rat()))
                    && presburger_eval_affine_query(*p, w, j, 0, n, env);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_affine_query_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_affine_query(f, t, i, lo, hi, env));
            }
        },
        LiaQueryPlan::Eventually(iv, p) => {
            if presburger_eval_affine_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && i <= j
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(), t.ts_spec()[i].view_rat()))
                    && presburger_eval_affine_query(*p, t, j, lo, hi, env);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_affine_query_rebase(*p, t, w, j, lo, hi, env);
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_affine_query(f, w, base, 0, n, env));
            }
            if presburger_eval_affine_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && base <= j
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[j].view_rat(), w.ts_spec()[base].view_rat()))
                    && presburger_eval_affine_query(*p, w, j, 0, n, env);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_affine_query_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_affine_query(f, t, i, lo, hi, env));
            }
        },
        LiaQueryPlan::Since(iv, p, q) => {
            if presburger_eval_affine_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && j <= i
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(), t.ts_spec()[j].view_rat()))
                    && presburger_eval_affine_query(*q, t, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k, lo, hi) ==> j < k ==> k <= i ==> presburger_eval_affine_query(*p, t, k, lo, hi, env));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_affine_query_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, 0, n)
                    implies (!(y < k && k <= base) || presburger_eval_affine_query(*p, w, k, 0, n, env)) by {
                    if y < k && k <= base {
                        let old_k = k + lo;
                        assert(presburger_int_range(old_k, lo, hi));
                        assert(j < old_k && old_k <= i);
                        assert(presburger_eval_affine_query(*p, t, old_k, lo, hi, env));
                        lemma_lia_affine_query_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_affine_query(f, w, base, 0, n, env));
            }
            if presburger_eval_affine_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && j <= base
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[base].view_rat(), w.ts_spec()[j].view_rat()))
                    && presburger_eval_affine_query(*q, w, j, 0, n, env) && (forall|k: int| #[trigger] presburger_int_range(k, 0, n) ==> j < k ==> k <= base ==> presburger_eval_affine_query(*p, w, k, 0, n, env));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_affine_query_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, lo, hi)
                    implies (!(y < k && k <= i) || presburger_eval_affine_query(*p, t, k, lo, hi, env)) by {
                    if y < k && k <= i {
                        let old_k = k - lo;
                        assert(presburger_int_range(old_k, 0, n));
                        assert(j < old_k && old_k <= base);
                        assert(presburger_eval_affine_query(*p, w, old_k, 0, n, env));
                        lemma_lia_affine_query_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_affine_query(f, t, i, lo, hi, env));
            }
        },
        LiaQueryPlan::Until(iv, p, q) => {
            if presburger_eval_affine_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && i <= j
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(), t.ts_spec()[i].view_rat()))
                    && presburger_eval_affine_query(*q, t, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k, lo, hi) ==> i <= k ==> k < j ==> presburger_eval_affine_query(*p, t, k, lo, hi, env));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_affine_query_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, 0, n)
                    implies (!(base <= k && k < y) || presburger_eval_affine_query(*p, w, k, 0, n, env)) by {
                    if base <= k && k < y {
                        let old_k = k + lo;
                        assert(presburger_int_range(old_k, lo, hi));
                        assert(i <= old_k && old_k < j);
                        assert(presburger_eval_affine_query(*p, t, old_k, lo, hi, env));
                        lemma_lia_affine_query_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_affine_query(f, w, base, 0, n, env));
            }
            if presburger_eval_affine_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && base <= j
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[j].view_rat(), w.ts_spec()[base].view_rat()))
                    && presburger_eval_affine_query(*q, w, j, 0, n, env) && (forall|k: int| #[trigger] presburger_int_range(k, 0, n) ==> base <= k ==> k < j ==> presburger_eval_affine_query(*p, w, k, 0, n, env));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_affine_query_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, lo, hi)
                    implies (!(i <= k && k < y) || presburger_eval_affine_query(*p, t, k, lo, hi, env)) by {
                    if i <= k && k < y {
                        let old_k = k - lo;
                        assert(presburger_int_range(old_k, 0, n));
                        assert(base <= old_k && old_k < j);
                        assert(presburger_eval_affine_query(*p, w, old_k, 0, n, env));
                        lemma_lia_affine_query_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_affine_query(f, t, i, lo, hi, env));
            }
        },
    }
}

pub open spec fn presburger_eval_executable_query(f: LiaExecutableQuery, trace: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>) -> bool
    decreases f,
{
    match f {
        LiaExecutableQuery::Affine(p) => presburger_eval_affine_query(p, trace, i, lo, hi, env),
        LiaExecutableQuery::Parametric(p) => (exists|a: int| presburger_eval_param(p, env, a)),
        LiaExecutableQuery::Neg(p) => !(presburger_eval_executable_query(*p, trace, i, lo, hi, env)),
        LiaExecutableQuery::Conj(p, q) => (presburger_eval_executable_query(*p, trace, i, lo, hi, env) && presburger_eval_executable_query(*q, trace, i, lo, hi, env)),
        LiaExecutableQuery::Disj(p, q) => (presburger_eval_executable_query(*p, trace, i, lo, hi, env) || presburger_eval_executable_query(*q, trace, i, lo, hi, env)),
        LiaExecutableQuery::Adom(p) => (exists|a: int| #![trigger Seq::<int>::empty().push(a)] (presburger_value_in_window(trace, lo, hi, a) && presburger_eval_executable_query(*p, trace, i, lo, hi, (seq![a] + env)))),
        LiaExecutableQuery::Prev(interval, p) => (lo < i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[(i - 1)].view_rat())) && presburger_eval_executable_query(*p, trace, (i - 1), lo, hi, env))),
        LiaExecutableQuery::Next(interval, p) => ((i + 1) < hi && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[(i + 1)].view_rat(), trace.ts_spec()[i].view_rat())) && presburger_eval_executable_query(*p, trace, (i + 1), lo, hi, env))),
        LiaExecutableQuery::Once(interval, p) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[j].view_rat())) && presburger_eval_executable_query(*p, trace, j, lo, hi, env)))),
        LiaExecutableQuery::Eventually(interval, p) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[j].view_rat(), trace.ts_spec()[i].view_rat())) && presburger_eval_executable_query(*p, trace, j, lo, hi, env)))),
        LiaExecutableQuery::Since(interval, p, q) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[i].view_rat(), trace.ts_spec()[j].view_rat())) && (presburger_eval_executable_query(*q, trace, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_executable_query(*p, trace, k, lo, hi, env)))))))),
        LiaExecutableQuery::Until(interval, p, q) => (exists|j: int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && (interval.contains_rat_spec(rat_sub(trace.ts_spec()[j].view_rat(), trace.ts_spec()[i].view_rat())) && (presburger_eval_executable_query(*q, trace, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_executable_query(*p, trace, k, lo, hi, env)))))))),
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lia_executable_query_rebase(
    f: LiaExecutableQuery, t: IntIndexedTrace, w: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>,
)
    requires
        t.wf_spec(),
        w.wf_spec(),
        0 <= lo <= i < hi <= t.ts_spec().len(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        presburger_eval_executable_query(f, t, i, lo, hi, env)
            == presburger_eval_executable_query(f, w, i - lo, 0, hi - lo, env),
    decreases f,
{
    let base = i - lo;
    let n = hi - lo;
    assert(w.ts_spec()[base] == t.ts_spec()[i]);
    match f {
        LiaExecutableQuery::Affine(p) => lemma_lia_affine_query_rebase(p, t, w, i, lo, hi, env),
        LiaExecutableQuery::Parametric(_) => {},
        LiaExecutableQuery::Neg(p) => lemma_lia_executable_query_rebase(*p, t, w, i, lo, hi, env),
        LiaExecutableQuery::Conj(p, q) | LiaExecutableQuery::Disj(p, q) => {
            lemma_lia_executable_query_rebase(*p, t, w, i, lo, hi, env);
            lemma_lia_executable_query_rebase(*q, t, w, i, lo, hi, env);
        },
        LiaExecutableQuery::Prev(_, p) => {
            if lo < i {
                assert(w.ts_spec()[base - 1] == t.ts_spec()[i - 1]);
                lemma_lia_executable_query_rebase(*p, t, w, i - 1, lo, hi, env);
            }
        },
        LiaExecutableQuery::Next(_, p) => {
            if i + 1 < hi {
                assert(w.ts_spec()[base + 1] == t.ts_spec()[i + 1]);
                lemma_lia_executable_query_rebase(*p, t, w, i + 1, lo, hi, env);
            }
        },
        LiaExecutableQuery::Adom(p) => {
            assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                (presburger_value_in_window(t, lo, hi, a) &&
                    presburger_eval_executable_query(*p, t, i, lo, hi, seq![a] + env))
                == (presburger_value_in_window(w, 0, n, a) &&
                    presburger_eval_executable_query(*p, w, base, 0, n, seq![a] + env)) by {
                lemma_int_domain_rebase(t, w, lo, hi, a);
                lemma_lia_executable_query_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        LiaExecutableQuery::Once(iv, p) => {
            if presburger_eval_executable_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && j <= i
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(), t.ts_spec()[j].view_rat()))
                    && presburger_eval_executable_query(*p, t, j, lo, hi, env);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_executable_query_rebase(*p, t, w, j, lo, hi, env);
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_executable_query(f, w, base, 0, n, env));
            }
            if presburger_eval_executable_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && j <= base
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[base].view_rat(), w.ts_spec()[j].view_rat()))
                    && presburger_eval_executable_query(*p, w, j, 0, n, env);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_executable_query_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_executable_query(f, t, i, lo, hi, env));
            }
        },
        LiaExecutableQuery::Eventually(iv, p) => {
            if presburger_eval_executable_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && i <= j
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(), t.ts_spec()[i].view_rat()))
                    && presburger_eval_executable_query(*p, t, j, lo, hi, env);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_executable_query_rebase(*p, t, w, j, lo, hi, env);
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_executable_query(f, w, base, 0, n, env));
            }
            if presburger_eval_executable_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && base <= j
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[j].view_rat(), w.ts_spec()[base].view_rat()))
                    && presburger_eval_executable_query(*p, w, j, 0, n, env);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_executable_query_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_executable_query(f, t, i, lo, hi, env));
            }
        },
        LiaExecutableQuery::Since(iv, p, q) => {
            if presburger_eval_executable_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && j <= i
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(), t.ts_spec()[j].view_rat()))
                    && presburger_eval_executable_query(*q, t, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k, lo, hi) ==> j < k ==> k <= i ==> presburger_eval_executable_query(*p, t, k, lo, hi, env));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_executable_query_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, 0, n)
                    implies (!(y < k && k <= base) || presburger_eval_executable_query(*p, w, k, 0, n, env)) by {
                    if y < k && k <= base {
                        let old_k = k + lo;
                        assert(presburger_int_range(old_k, lo, hi));
                        assert(j < old_k && old_k <= i);
                        assert(presburger_eval_executable_query(*p, t, old_k, lo, hi, env));
                        lemma_lia_executable_query_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_executable_query(f, w, base, 0, n, env));
            }
            if presburger_eval_executable_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && j <= base
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[base].view_rat(), w.ts_spec()[j].view_rat()))
                    && presburger_eval_executable_query(*q, w, j, 0, n, env) && (forall|k: int| #[trigger] presburger_int_range(k, 0, n) ==> j < k ==> k <= base ==> presburger_eval_executable_query(*p, w, k, 0, n, env));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_executable_query_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, lo, hi)
                    implies (!(y < k && k <= i) || presburger_eval_executable_query(*p, t, k, lo, hi, env)) by {
                    if y < k && k <= i {
                        let old_k = k - lo;
                        assert(presburger_int_range(old_k, 0, n));
                        assert(j < old_k && old_k <= base);
                        assert(presburger_eval_executable_query(*p, w, old_k, 0, n, env));
                        lemma_lia_executable_query_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_executable_query(f, t, i, lo, hi, env));
            }
        },
        LiaExecutableQuery::Until(iv, p, q) => {
            if presburger_eval_executable_query(f, t, i, lo, hi, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, lo, hi) && i <= j
                    && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(), t.ts_spec()[i].view_rat()))
                    && presburger_eval_executable_query(*q, t, j, lo, hi, env) && (forall|k: int| #[trigger] presburger_int_range(k, lo, hi) ==> i <= k ==> k < j ==> presburger_eval_executable_query(*p, t, k, lo, hi, env));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lia_executable_query_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, 0, n)
                    implies (!(base <= k && k < y) || presburger_eval_executable_query(*p, w, k, 0, n, env)) by {
                    if base <= k && k < y {
                        let old_k = k + lo;
                        assert(presburger_int_range(old_k, lo, hi));
                        assert(i <= old_k && old_k < j);
                        assert(presburger_eval_executable_query(*p, t, old_k, lo, hi, env));
                        lemma_lia_executable_query_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j - lo, 0, n));
                assert(presburger_eval_executable_query(f, w, base, 0, n, env));
            }
            if presburger_eval_executable_query(f, w, base, 0, n, env) {
                let j = choose|j: int| #[trigger] presburger_int_range(j, 0, n) && base <= j
                    && iv.contains_rat_spec(rat_sub(w.ts_spec()[j].view_rat(), w.ts_spec()[base].view_rat()))
                    && presburger_eval_executable_query(*q, w, j, 0, n, env) && (forall|k: int| #[trigger] presburger_int_range(k, 0, n) ==> base <= k ==> k < j ==> presburger_eval_executable_query(*p, w, k, 0, n, env));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lia_executable_query_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] presburger_int_range(k, lo, hi)
                    implies (!(i <= k && k < y) || presburger_eval_executable_query(*p, t, k, lo, hi, env)) by {
                    if i <= k && k < y {
                        let old_k = k - lo;
                        assert(presburger_int_range(old_k, 0, n));
                        assert(base <= old_k && old_k < j);
                        assert(presburger_eval_executable_query(*p, w, old_k, 0, n, env));
                        lemma_lia_executable_query_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(presburger_int_range(j + lo, lo, hi));
                assert(presburger_eval_executable_query(f, t, i, lo, hi, env));
            }
        },
    }
}

pub open spec fn presburger_eval_slope(slope: Option<IntPoly>, env: Seq<int>) -> int {
    match slope {
        Some(p) => presburger_eval_poly(p, env),
        None => 0,
    }
}

pub open spec fn presburger_env_at(env: Seq<int>, v: usize) -> int {
    if v < env.len() { env[v as int] } else { 0 }
}

pub open spec fn presburger_rows_for(rels: Seq<(String, Vec<Vec<ExactInt>>)>, name: String) -> Seq<Vec<ExactInt>>
    decreases rels.len(),
{
    if rels.len() == 0 {
        Seq::empty()
    } else if rels[0].0@ == name@ {
        rels[0].1@
    } else {
        presburger_rows_for(rels.drop_first(), name)
    }
}

pub open spec fn presburger_formula_rel_holds(s: IntSnapshot, rel: String, args: Seq<usize>, env: Seq<int>) -> bool {
    let rows = presburger_rows_for(s.relations_spec(), rel);
    exists|r: int| 0 <= r < rows.len() && (#[trigger] rows[r])@.len() == args.len()
        && (forall|k: int| 0 <= k < args.len() ==> (#[trigger] rows[r]@[k]).view_int() == presburger_env_at(env, args[k]))
}

pub open spec fn presburger_query_rel_holds(s: IntSnapshot, rel: String, args: Seq<ConstIntAffineExpr>, env: Seq<int>) -> bool {
    let rows = presburger_rows_for(s.relations_spec(), rel);
    exists|r: int| 0 <= r < rows.len() && (#[trigger] rows[r])@.len() == args.len()
        && (forall|k: int| 0 <= k < args.len() ==> (#[trigger] rows[r]@[k]).view_int() == presburger_eval_affine(args[k], env))
}

pub open spec fn presburger_value_in_window(trace: IntIndexedTrace, lo: int, hi: int, value: int) -> bool {
    exists|k: int| lo <= k < hi
        && #[trigger] int_snapshot_contains_spec(trace.snapshots_spec()[k], value)
}

pub open spec fn eval_lia_spec(f: IntFormula, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool {
    trace.wf_spec() && i < trace.ts_spec().len()
        && presburger_eval_formula(f, trace, i as int, 0, trace.ts_spec().len() as int,
            env.map_values(|value: ExactInt| value.view_int()))
}

pub open spec fn eval_lia_plan_spec(plan: LiaCTRAPlan, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool {
    trace.wf_spec() && i < trace.ts_spec().len()
        && (exists|lo: int, hi: int| window_bounds(trace.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi)
            && presburger_eval_executable_query(plan.body_spec(), trace, i as int, lo, hi,
                env.map_values(|value: ExactInt| value.view_int())))
}

pub(crate) proof fn lemma_int_trace_slice(t: IntIndexedTrace, lo: int, hi: int) -> (w: IntIndexedTrace)
    requires
        t.wf_spec(),
        0 <= lo < hi <= t.ts_spec().len(),
    ensures
        w.wf_spec(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
{
    let start = match t.range {
        Some((a, b)) if a <= b && b <= t.ts@.len() && b <= t.snapshots@.len() => a as int,
        _ => 0int,
    };
    assert(0 <= start + lo < start + hi <= t.ts@.len());
    assert(start + hi <= t.snapshots@.len());
    assert(start + hi <= usize::MAX);
    let w = IntIndexedTrace {
        range: Some(((start + lo) as usize, (start + hi) as usize)),
        base_idx: (t.base_idx_spec() + lo) as usize,
        ts: t.ts,
        snapshots: t.snapshots,
    };
    assert(w.ts_spec() =~= t.ts_spec().subrange(lo, hi));
    assert(w.snapshots_spec() =~= t.snapshots_spec().subrange(lo, hi));
    assert forall|i: int| 0 <= i < w.ts_spec().len() implies (#[trigger] w.ts_spec()[i]).wf() by {
        assert(w.ts_spec()[i] == t.ts_spec()[lo + i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < w.ts_spec().len() implies
        rat_le((#[trigger] w.ts_spec()[i]).view_rat(), (#[trigger] w.ts_spec()[j]).view_rat()) by {
        assert(w.ts_spec()[i] == t.ts_spec()[lo + i]);
        assert(w.ts_spec()[j] == t.ts_spec()[lo + j]);
    }
    w
}

pub open spec fn int_trace_wf_spec(trace: IntIndexedTrace) -> bool {
    trace.wf_spec()
}

pub open spec fn int_trace_len_spec(trace: IntIndexedTrace) -> nat {
    trace.ts_spec().len()
}

pub open spec fn presburger_env_max(a: nat, b: nat) -> nat {
    if a <= b { b } else { a }
}

pub open spec fn presburger_var_req(depth: nat, v: nat) -> nat {
    if (usize::MAX as nat) <= (if (v + 1nat) < depth { 0nat } else { ((v + 1nat) - depth) as nat }) { (usize::MAX as nat) } else { (if (v + 1nat) < depth { 0nat } else { ((v + 1nat) - depth) as nat }) }
}

pub open spec fn presburger_slope_env_len(depth: nat, slope: Option<IntPoly>) -> nat {
    match slope {
        Some(p) => presburger_poly_env_len(depth, p),
        None => 0,
    }
}

pub open spec fn presburger_poly_env_len(depth: nat, f: IntPoly) -> nat
    decreases f,
{
    match f {
        IntPoly::Const(_) => 0nat,
        IntPoly::Var(v) => presburger_var_req(depth, (v as nat)),
        IntPoly::Add(p, q)
            | IntPoly::Sub(p, q)
            | IntPoly::Mul(p, q) => presburger_env_max(presburger_poly_env_len(depth, *p), presburger_poly_env_len(depth, *q)),
    }
}

pub open spec fn presburger_affine_env_len(depth: nat, f: ConstIntAffineExpr) -> nat
    decreases f,
{
    match f {
        ConstIntAffineExpr::Const(_) => 0nat,
        ConstIntAffineExpr::Var(v) => presburger_var_req(depth, (v as nat)),
        ConstIntAffineExpr::Add(p, q)
            | ConstIntAffineExpr::Sub(p, q) => presburger_env_max(presburger_affine_env_len(depth, *p), presburger_affine_env_len(depth, *q)),
        ConstIntAffineExpr::Smul(_, p) => presburger_affine_env_len(depth, *p),
    }
}

pub open spec fn presburger_atom_env_len(depth: nat, f: IntArithAtom) -> nat {
    match f {
        IntArithAtom::Cmp { lhs: p, rhs: q, .. } => presburger_env_max(presburger_poly_env_len(depth, p), presburger_poly_env_len(depth, q)),
        IntArithAtom::Congr { expr: p, .. } => presburger_poly_env_len(depth, p),
    }
}

pub open spec fn presburger_const_atom_env_len(depth: nat, f: ConstIntAtom) -> nat {
    match f {
        ConstIntAtom::Cmp { lhs: p, rhs: q, .. } => presburger_env_max(presburger_affine_env_len(depth, p), presburger_affine_env_len(depth, q)),
        ConstIntAtom::Congr { expr: p, .. } => presburger_affine_env_len(depth, p),
    }
}

pub open spec fn presburger_parametric_atom_env_len(depth: nat, f: ParametricLiaAtom) -> nat {
    match f {
        ParametricLiaAtom::Cmp { slope, bound, .. } => presburger_env_max(presburger_slope_env_len(depth, slope), presburger_poly_env_len(depth, bound)),
        ParametricLiaAtom::Congr { slope, intercept, .. } => presburger_env_max(presburger_slope_env_len(depth, slope), presburger_poly_env_len(depth, intercept)),
    }
}

pub open spec fn presburger_parametric_env_len(depth: nat, f: ParametricLiaMatrix) -> nat
    decreases f,
{
    match f {
        ParametricLiaMatrix::Atom(a) => presburger_parametric_atom_env_len(depth, a),
        ParametricLiaMatrix::Neg(p) => presburger_parametric_env_len(depth, *p),
        ParametricLiaMatrix::Conj(p, q)
            | ParametricLiaMatrix::Disj(p, q) => presburger_env_max(presburger_parametric_env_len(depth, *p), presburger_parametric_env_len(depth, *q)),
    }
}

pub open spec fn presburger_formula_env_len(depth: nat, f: IntFormula) -> nat
    decreases f,
{
    match f {
        IntFormula::Atom(a) => presburger_atom_env_len(depth, a),
        IntFormula::Rel { args, .. } => args@.fold_left(0nat, |acc: nat, v: usize| presburger_env_max(acc, presburger_var_req(depth, (v as nat)))),
        IntFormula::Tp(v) => presburger_var_req(depth, (v as nat)),
        IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => presburger_formula_env_len(depth, *p),
        IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => presburger_env_max(presburger_formula_env_len(depth, *p), presburger_formula_env_len(depth, *q)),
        IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => presburger_formula_env_len((depth + 1nat), *p),
    }
}

pub open spec fn presburger_query_env_len(depth: nat, f: LiaQueryPlan) -> nat
    decreases f,
{
    match f {
        LiaQueryPlan::Atom(a) => presburger_const_atom_env_len(depth, a),
        LiaQueryPlan::Rel { args, .. } => args@.fold_left(0nat, |acc: nat, v: ConstIntAffineExpr| presburger_env_max(acc, presburger_affine_env_len(depth, v))),
        LiaQueryPlan::Tp(v) => presburger_var_req(depth, (v as nat)),
        LiaQueryPlan::Neg(p)
            | LiaQueryPlan::Prev(_, p)
            | LiaQueryPlan::Once(_, p)
            | LiaQueryPlan::Next(_, p)
            | LiaQueryPlan::Eventually(_, p) => presburger_query_env_len(depth, *p),
        LiaQueryPlan::Conj(p, q)
            | LiaQueryPlan::Disj(p, q)
            | LiaQueryPlan::Since(_, p, q)
            | LiaQueryPlan::Until(_, p, q) => presburger_env_max(presburger_query_env_len(depth, *p), presburger_query_env_len(depth, *q)),
        LiaQueryPlan::Adom(p)
            | LiaQueryPlan::Project(p) => presburger_query_env_len((depth + 1nat), *p),
    }
}

pub open spec fn presburger_exec_env_len(depth: nat, f: LiaExecutableQuery) -> nat
    decreases f,
{
    match f {
        LiaExecutableQuery::Affine(p) => presburger_query_env_len(depth, p),
        LiaExecutableQuery::Parametric(p) => presburger_parametric_env_len(depth, p),
        LiaExecutableQuery::Neg(p)
            | LiaExecutableQuery::Prev(_, p)
            | LiaExecutableQuery::Once(_, p)
            | LiaExecutableQuery::Next(_, p)
            | LiaExecutableQuery::Eventually(_, p) => presburger_exec_env_len(depth, *p),
        LiaExecutableQuery::Conj(p, q)
            | LiaExecutableQuery::Disj(p, q)
            | LiaExecutableQuery::Since(_, p, q)
            | LiaExecutableQuery::Until(_, p, q) => presburger_env_max(presburger_exec_env_len(depth, *p), presburger_exec_env_len(depth, *q)),
        LiaExecutableQuery::Adom(p) => presburger_exec_env_len((depth + 1nat), *p),
    }
}

pub open spec fn int_formula_min_env_spec(f: IntFormula) -> nat {
    presburger_formula_env_len(0nat, f)
}

pub open spec fn lia_query_min_env_spec(q: LiaExecutableQuery) -> nat {
    presburger_exec_env_len(0nat, q)
}

#[derive(Clone, Copy)]
enum LiaArityNode<'a> {
    Exec(&'a LiaExecutableQuery),
    Affine(&'a LiaQueryPlan),
    Matrix(&'a ParametricLiaMatrix),
    Expr(&'a ConstIntAffineExpr),
    Poly(&'a IntPoly),
    Args(&'a [ConstIntAffineExpr], usize),
}

type LiaArityFrame<'a> = (LiaArityNode<'a>, u128, Ghost<nat>);

enum LiaArityStep<'a> {
    TooShort,
    Done,
    One(LiaArityFrame<'a>),
    Two(LiaArityFrame<'a>, LiaArityFrame<'a>),
}

spec fn lia_arity_poly_weight(p: IntPoly) -> nat
    decreases p,
{
    match p {
        IntPoly::Add(p, q) | IntPoly::Sub(p, q) | IntPoly::Mul(p, q) =>
            1 + lia_arity_poly_weight(*p) + lia_arity_poly_weight(*q),
        _ => 1,
    }
}

spec fn lia_arity_expr_weight(p: ConstIntAffineExpr) -> nat
    decreases p,
{
    match p {
        ConstIntAffineExpr::Add(p, q) | ConstIntAffineExpr::Sub(p, q) =>
            1 + lia_arity_expr_weight(*p) + lia_arity_expr_weight(*q),
        ConstIntAffineExpr::Smul(_, p) => 1 + lia_arity_expr_weight(*p),
        _ => 1,
    }
}

spec fn lia_arity_args_weight(args: Seq<ConstIntAffineExpr>) -> nat
    decreases args.len(),
{
    if args.len() == 0 { 1 }
    else { 1 + lia_arity_expr_weight(args.last()) + lia_arity_args_weight(args.drop_last()) }
}

spec fn lia_arity_matrix_weight(m: ParametricLiaMatrix) -> nat
    decreases m,
{
    match m {
        ParametricLiaMatrix::Atom(a) => match a {
            ParametricLiaAtom::Cmp { slope, bound, .. }
            | ParametricLiaAtom::Congr { slope, intercept: bound, .. } =>
                1 + lia_arity_poly_weight(bound) + match slope {
                    Some(p) => lia_arity_poly_weight(p),
                    None => 0,
                },
        },
        ParametricLiaMatrix::Neg(p) => 1 + lia_arity_matrix_weight(*p),
        ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) =>
            1 + lia_arity_matrix_weight(*p) + lia_arity_matrix_weight(*q),
    }
}

spec fn lia_arity_query_weight(q: LiaQueryPlan) -> nat
    decreases q,
{
    match q {
        LiaQueryPlan::Atom(a) => match a {
            ConstIntAtom::Cmp { lhs, rhs, .. } =>
                1 + lia_arity_expr_weight(lhs) + lia_arity_expr_weight(rhs),
            ConstIntAtom::Congr { expr, .. } => 1 + lia_arity_expr_weight(expr),
        },
        LiaQueryPlan::Rel { args, .. } => 1 + lia_arity_args_weight(args@),
        LiaQueryPlan::Tp(_) => 1,
        LiaQueryPlan::Neg(p) | LiaQueryPlan::Adom(p) | LiaQueryPlan::Project(p)
        | LiaQueryPlan::Prev(_, p) | LiaQueryPlan::Once(_, p)
        | LiaQueryPlan::Next(_, p) | LiaQueryPlan::Eventually(_, p) => 1 + lia_arity_query_weight(*p),
        LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q)
        | LiaQueryPlan::Since(_, p, q) | LiaQueryPlan::Until(_, p, q) =>
            1 + lia_arity_query_weight(*p) + lia_arity_query_weight(*q),
    }
}

spec fn lia_arity_exec_weight(q: LiaExecutableQuery) -> nat
    decreases q,
{
    match q {
        LiaExecutableQuery::Affine(p) => 1 + lia_arity_query_weight(p),
        LiaExecutableQuery::Parametric(m) => 1 + lia_arity_matrix_weight(m),
        LiaExecutableQuery::Neg(p) | LiaExecutableQuery::Adom(p)
        | LiaExecutableQuery::Prev(_, p) | LiaExecutableQuery::Once(_, p)
        | LiaExecutableQuery::Next(_, p) | LiaExecutableQuery::Eventually(_, p) => 1 + lia_arity_exec_weight(*p),
        LiaExecutableQuery::Conj(p, q) | LiaExecutableQuery::Disj(p, q)
        | LiaExecutableQuery::Since(_, p, q) | LiaExecutableQuery::Until(_, p, q) =>
            1 + lia_arity_exec_weight(*p) + lia_arity_exec_weight(*q),
    }
}

spec fn lia_arity_weight(frame: LiaArityFrame) -> nat {
    match frame.0 {
        LiaArityNode::Exec(q) => lia_arity_exec_weight(*q),
        LiaArityNode::Affine(p) => lia_arity_query_weight(*p),
        LiaArityNode::Matrix(m) => lia_arity_matrix_weight(*m),
        LiaArityNode::Expr(e) => lia_arity_expr_weight(*e),
        LiaArityNode::Poly(p) => lia_arity_poly_weight(*p),
        LiaArityNode::Args(args, i) => lia_arity_args_weight(args@.take(i as int)),
    }
}

spec fn lia_arity_required(frame: LiaArityFrame) -> nat {
    let (node, _, depth) = frame;
    let d = depth@;
    match node {
        LiaArityNode::Exec(q) => presburger_exec_env_len(d, *q),
        LiaArityNode::Affine(p) => presburger_query_env_len(d, *p),
        LiaArityNode::Matrix(m) => presburger_parametric_env_len(d, *m),
        LiaArityNode::Expr(e) => presburger_affine_env_len(d, *e),
        LiaArityNode::Poly(p) => presburger_poly_env_len(d, *p),
        LiaArityNode::Args(args, i) => args@.take(i as int).fold_left(
            0nat, |acc: nat, v: ConstIntAffineExpr|
                presburger_env_max(acc, presburger_affine_env_len(d, v))),
    }
}

spec fn lia_arity_frame_valid(frame: LiaArityFrame) -> bool {
    lia_arity_depth_valid(frame.1, frame.2@) && match frame.0 {
        LiaArityNode::Args(args, i) => i <= args@.len(),
        _ => true,
    }
}

spec fn lia_arity_depth_valid(runtime: u128, exact: nat) -> bool {
    if exact > usize::MAX {
        runtime as int == usize::MAX as int + 1
    } else {
        runtime as nat == exact
    }
}

fn lia_arity_bind(depth: u128, _exact: Ghost<nat>) -> (next: (u128, Ghost<nat>))
    requires lia_arity_depth_valid(depth, _exact@),
    ensures lia_arity_depth_valid(next.0, next.1@), next.1@ == _exact@ + 1,
{
    (if depth > usize::MAX as u128 { depth } else { depth + 1 }, Ghost(_exact@ + 1))
}

fn lia_arity_var_fits(v: usize, depth: u128, _exact: Ghost<nat>, limit: usize) -> (fits: bool)
    requires lia_arity_depth_valid(depth, _exact@),
    ensures fits == (presburger_var_req(_exact@, v as nat) <= limit),
{
    if (v as u128) < depth || limit == usize::MAX {
        true
    } else {
        (v as u128) - depth < limit as u128
    }
}

spec fn lia_arity_step_valid(frame: LiaArityFrame, limit: usize, step: LiaArityStep) -> bool {
    match step {
        LiaArityStep::TooShort => lia_arity_required(frame) > limit,
        LiaArityStep::Done => lia_arity_required(frame) <= limit,
        LiaArityStep::One(p) =>
            lia_arity_frame_valid(p)
                && lia_arity_weight(p) < lia_arity_weight(frame)
                && (lia_arity_required(frame) <= limit <==> lia_arity_required(p) <= limit),
        LiaArityStep::Two(p, q) =>
            lia_arity_frame_valid(p) && lia_arity_frame_valid(q)
                && lia_arity_weight(p) + lia_arity_weight(q) < lia_arity_weight(frame)
                && (lia_arity_required(frame) <= limit <==>
                    lia_arity_required(p) <= limit && lia_arity_required(q) <= limit),
    }
}

fn lia_arity_args_step<'a>(
    args: &'a [ConstIntAffineExpr], i: usize, depth: u128, exact: Ghost<nat>, _limit: usize,
) -> (step: LiaArityStep<'a>)
    requires i <= args@.len(), lia_arity_depth_valid(depth, exact@),
    ensures lia_arity_step_valid((LiaArityNode::Args(args, i), depth, exact), _limit, step),
{
    use LiaArityNode as Node;
    if i == 0 {
        return LiaArityStep::Done;
    }
    let head = (Node::Expr(&args[i - 1]), depth, exact);
    let next = (Node::Args(args, i - 1), depth, exact);
    proof {
        let before = args@.take(i as int);
        assert(args@.take(i as int - 1) =~= before.drop_last());
        assert(before.last() == args@[i as int - 1]);
    }
    LiaArityStep::Two(head, next)
}

#[verifier::spinoff_prover]
fn lia_arity_children<'a>(frame: LiaArityFrame<'a>, limit: usize) -> (step: LiaArityStep<'a>)
    requires lia_arity_frame_valid(frame),
    ensures lia_arity_step_valid(frame, limit, step),
{
    use LiaArityNode as Node;
    use LiaArityStep as Step;
    let (node, depth, exact) = frame;
    match node {
        Node::Args(args, i) => lia_arity_args_step(args, i, depth, exact, limit),
        Node::Exec(q) => match q {
            LiaExecutableQuery::Affine(p) => Step::One((Node::Affine(p), depth, exact)),
            LiaExecutableQuery::Parametric(p) => Step::One((Node::Matrix(p), depth, exact)),
            LiaExecutableQuery::Neg(p) | LiaExecutableQuery::Prev(_, p)
            | LiaExecutableQuery::Next(_, p) | LiaExecutableQuery::Once(_, p)
            | LiaExecutableQuery::Eventually(_, p) => Step::One((Node::Exec(p), depth, exact)),
            LiaExecutableQuery::Conj(p, q) | LiaExecutableQuery::Disj(p, q)
            | LiaExecutableQuery::Since(_, p, q) | LiaExecutableQuery::Until(_, p, q) =>
                Step::Two((Node::Exec(p), depth, exact), (Node::Exec(q), depth, exact)),
            LiaExecutableQuery::Adom(p) => {
                let (d, e) = lia_arity_bind(depth, exact);
                Step::One((Node::Exec(p), d, e))
            },
        },
        Node::Affine(p) => match p {
            LiaQueryPlan::Atom(ConstIntAtom::Cmp { lhs, rhs, .. }) =>
                Step::Two((Node::Expr(lhs), depth, exact), (Node::Expr(rhs), depth, exact)),
            LiaQueryPlan::Atom(ConstIntAtom::Congr { expr, .. }) =>
                Step::One((Node::Expr(expr), depth, exact)),
            LiaQueryPlan::Rel { args, .. } => {
                assert(args@.take(args@.len() as int) =~= args@);
                Step::One((Node::Args(args.as_slice(), args.len()), depth, exact))
            },
            LiaQueryPlan::Tp(v) => {
                if lia_arity_var_fits(*v, depth, exact, limit) { Step::Done } else { Step::TooShort }
            },
            LiaQueryPlan::Neg(p) | LiaQueryPlan::Prev(_, p) | LiaQueryPlan::Next(_, p)
            | LiaQueryPlan::Once(_, p) | LiaQueryPlan::Eventually(_, p) =>
                Step::One((Node::Affine(p), depth, exact)),
            LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q)
            | LiaQueryPlan::Since(_, p, q) | LiaQueryPlan::Until(_, p, q) =>
                Step::Two((Node::Affine(p), depth, exact), (Node::Affine(q), depth, exact)),
            LiaQueryPlan::Adom(p) | LiaQueryPlan::Project(p) => {
                let (d, e) = lia_arity_bind(depth, exact);
                Step::One((Node::Affine(p), d, e))
            },
        },
        Node::Matrix(m) => match m {
            ParametricLiaMatrix::Atom(a) => match a {
                ParametricLiaAtom::Cmp { slope, bound, .. }
                | ParametricLiaAtom::Congr { slope, intercept: bound, .. } => {
                    let bound = (Node::Poly(bound), depth, exact);
                    match slope {
                        Some(p) => Step::Two((Node::Poly(p), depth, exact), bound),
                        None => Step::One(bound),
                    }
                },
            },
            ParametricLiaMatrix::Neg(p) => Step::One((Node::Matrix(p), depth, exact)),
            ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) =>
                Step::Two((Node::Matrix(p), depth, exact), (Node::Matrix(q), depth, exact)),
        },
        Node::Expr(e) => match e {
            ConstIntAffineExpr::Const(_) => Step::Done,
            ConstIntAffineExpr::Var(v) => {
                if lia_arity_var_fits(*v, depth, exact, limit) { Step::Done } else { Step::TooShort }
            },
            ConstIntAffineExpr::Add(p, q) | ConstIntAffineExpr::Sub(p, q) =>
                Step::Two((Node::Expr(p), depth, exact), (Node::Expr(q), depth, exact)),
            ConstIntAffineExpr::Smul(_, p) => Step::One((Node::Expr(p), depth, exact)),
        },
        Node::Poly(p) => match p {
            IntPoly::Const(_) => Step::Done,
            IntPoly::Var(v) => {
                if lia_arity_var_fits(*v, depth, exact, limit) { Step::Done } else { Step::TooShort }
            },
            IntPoly::Add(p, q) | IntPoly::Sub(p, q) | IntPoly::Mul(p, q) =>
                Step::Two((Node::Poly(p), depth, exact), (Node::Poly(q), depth, exact)),
        },
    }
}

spec fn lia_arity_work_weight(work: Seq<LiaArityFrame>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_arity_work_weight(work.drop_last()) + lia_arity_weight(work.last()) }
}

spec fn lia_arity_work_ok(work: Seq<LiaArityFrame>, limit: usize) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { lia_arity_work_ok(work.drop_last(), limit) && lia_arity_required(work.last()) <= limit }
}

spec fn lia_arity_valid_work(work: Seq<LiaArityFrame>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { lia_arity_valid_work(work.drop_last()) && lia_arity_frame_valid(work.last()) }
}

proof fn lemma_lia_arity_push(work: Seq<LiaArityFrame>, f: LiaArityFrame, limit: usize)
    ensures
        lia_arity_work_weight(work.push(f)) == lia_arity_work_weight(work) + lia_arity_weight(f),
        lia_arity_work_ok(work.push(f), limit) == (lia_arity_work_ok(work, limit) && lia_arity_required(f) <= limit),
        lia_arity_valid_work(work.push(f)) == (lia_arity_valid_work(work) && lia_arity_frame_valid(f)),
{
    assert(work.push(f).drop_last() =~= work);
}

fn lia_arity_frame_fits(first:LiaArityFrame, limit:usize) -> (fits:bool)
    requires lia_arity_frame_valid(first),
    ensures fits == (lia_arity_required(first) <= limit),
{
    let mut work = Vec::new();
    work.push(first);
    proof {
        lemma_lia_arity_push(Seq::empty(), first, limit);
    }
    while work.len() > 0
        invariant
            lia_arity_valid_work(work@),
            lia_arity_work_ok(work@, limit) == (lia_arity_required(first) <= limit),
        decreases lia_arity_work_weight(work@),
    {
        let ghost prior = work@;
        let f = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior =~= rest.push(f));
            lemma_lia_arity_push(rest, f, limit);
        }
        let step = lia_arity_children(f, limit);
        match step {
            LiaArityStep::TooShort => return false,
            LiaArityStep::Done => {
                assert(lia_arity_weight(f) > 0);
            },
            LiaArityStep::One(p) => {
                work.push(p);
                proof { lemma_lia_arity_push(rest, p, limit); }
            },
            LiaArityStep::Two(p, q) => {
                work.push(q);
                work.push(p);
                proof {
                    lemma_lia_arity_push(rest, q, limit);
                    lemma_lia_arity_push(rest.push(q), p, limit);
                }
            },
        }
    }
    true
}

fn lia_arity_fits(q:&LiaExecutableQuery,limit:usize) -> (fits:bool)
    ensures fits == (lia_query_min_env_spec(*q) <= limit),
{
    lia_arity_frame_fits((LiaArityNode::Exec(q),0u128,Ghost(0nat)),limit)
}

#[cfg(verus_keep_ghost)]
type LiaEvalAffineTerm<'a> = (&'a ConstIntAffineExpr, ExactInt);

spec fn lia_eval_affine_pending(work:Seq<LiaEvalAffineTerm>,env:Seq<int>) -> int
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        let term = work.last();
        lia_eval_affine_pending(work.drop_last(),env)+term.1.view_int()*presburger_eval_affine(*term.0,env)
    }
}

spec fn lia_eval_affine_weight(work:Seq<LiaEvalAffineTerm>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_eval_affine_weight(work.drop_last())+lia_arity_expr_weight(*work.last().0) }
}

spec fn lia_eval_affine_arity(work:Seq<LiaEvalAffineTerm>,length:nat) -> bool {
    forall|j:int| 0 <= j < work.len() ==> #[trigger] presburger_affine_env_len(0,*work[j].0) <= length
}

proof fn lemma_lia_eval_affine_push(work:Seq<LiaEvalAffineTerm>,term:LiaEvalAffineTerm,env:Seq<int>)
    ensures
        lia_eval_affine_pending(work.push(term),env) == lia_eval_affine_pending(work,env)
            + term.1.view_int()*presburger_eval_affine(*term.0,env),
        lia_eval_affine_weight(work.push(term)) == lia_eval_affine_weight(work)+lia_arity_expr_weight(*term.0),
        lia_eval_affine_arity(work,env.len()) && presburger_affine_env_len(0,*term.0) <= env.len()
            ==> lia_eval_affine_arity(work.push(term),env.len()),
{
    assert(work.push(term).drop_last() =~= work);
    let next = work.push(term);
    if lia_eval_affine_arity(work,env.len()) && presburger_affine_env_len(0,*term.0) <= env.len() {
        assert forall|i:int| 0 <= i < next.len()
            implies #[trigger] presburger_affine_env_len(0,*next[i].0) <= env.len() by {
            if i < work.len() {
                assert(next[i] == work[i]);
                assert(presburger_affine_env_len(0,*work[i].0) <= env.len());
            } else {
                assert(next[i] == term);
            }
        }
    }
}

#[verifier::spinoff_prover]
fn lia_eval_affine_checked(expr:&ConstIntAffineExpr,env:&[ExactInt]) -> (out:Option<ExactInt>)
    ensures match out {
        Some(value) => presburger_affine_env_len(0,*expr) <= env@.len()
            && value.view_int() == presburger_eval_affine(*expr,env@.map_values(|v:ExactInt| v.view_int())),
        None => presburger_affine_env_len(0,*expr) > env@.len(),
    },
{
    if !lia_arity_frame_fits((LiaArityNode::Expr(expr),0u128,Ghost(0nat)),env.len()) {
        return None;
    }
    let ghost model = env@.map_values(|v:ExactInt| v.view_int());
    let mut acc = ExactInt::zero();
    let mut work = Vec::new();
    let one = ExactInt::one();
    proof { lemma_lia_eval_affine_push(work@,(expr,one),model); }
    work.push((expr,one));
    while work.len() > 0
        invariant
            model == env@.map_values(|v:ExactInt| v.view_int()),
            presburger_affine_env_len(0,*expr) <= env@.len(),
            lia_eval_affine_arity(work@,model.len()),
            acc.view_int()+lia_eval_affine_pending(work@,model) == presburger_eval_affine(*expr,model),
        decreases lia_eval_affine_weight(work@),
    {
        let ghost prior = work@;
        let (node,scale) = work.pop().unwrap();
        let ghost rest = work@;
        let ghost weight = scale.view_int();
        let ghost initial = acc.view_int();
        proof {
            assert(prior =~= rest.push((node,scale)));
            lemma_lia_eval_affine_push(rest,(node,scale),model);
            assert(presburger_affine_env_len(0,*prior[prior.len() as int-1].0) <= model.len());
            assert forall|j:int| 0 <= j < rest.len() implies #[trigger] presburger_affine_env_len(0,*rest[j].0) <= model.len() by {
                assert(rest[j] == prior[j]);
            }
        }
        if scale.is_zero() {
            assert(lia_arity_expr_weight(*node) > 0);
            continue;
        }
        match node {
            ConstIntAffineExpr::Const(c) => {
                let term = scale.mul(c);
                acc = acc.add(&term);
            },
            ConstIntAffineExpr::Var(v) => {
                if *v < env.len() {
                    let term = scale.mul(&env[*v]);
                    acc = acc.add(&term);
                    assert(model[*v as int] == env@[*v as int].view_int());
                } else {
                    // The saturated arity bound permits this only at length usize::MAX.
                    assert(env@.len() == usize::MAX);
                    assert(presburger_env_at(model,*v) == 0);
                }
            },
            ConstIntAffineExpr::Add(l,r) | ConstIntAffineExpr::Sub(l,r) => {
                let rhs = if matches!(node,ConstIntAffineExpr::Sub(_, _)) { scale.neg() } else { scale.clone_int() };
                proof {
                    let a = presburger_eval_affine(**l,model);
                    let b = presburger_eval_affine(**r,model);
                    let left = (&**l,scale);
                    let right = (&**r,rhs);
                    lemma_lia_eval_affine_push(rest,right,model);
                    lemma_lia_eval_affine_push(rest.push(right),left,model);
                    if *node is Add {
                        assert(rhs.view_int() == weight);
                        assert(weight*(a+b) == weight*a+weight*b) by (nonlinear_arith);
                    } else {
                        assert(rhs.view_int() == -weight);
                        assert(weight*(a-b) == weight*a+(-weight)*b) by (nonlinear_arith);
                    }
                }
                work.push((&**r,rhs));
                work.push((&**l,scale));
            },
            ConstIntAffineExpr::Smul(c,p) => {
                let next = scale.mul(c);
                proof {
                    lemma_lia_eval_affine_push(rest,(&**p,next),model);
                    let a = c.view_int();
                    let b = presburger_eval_affine(**p,model);
                    assert(weight*(a*b) == (weight*a)*b) by (nonlinear_arith);
                }
                work.push((&**p,next));
            },
        }
    }
    Some(acc)
}

#[derive(Clone, Copy)]
enum LiaEvalPolyOp {
    Add,
    Sub,
    Mul,
}

impl LiaEvalPolyOp {
    spec fn apply(self,a:int,b:int) -> int {
        match self { Self::Add => a+b, Self::Sub => a-b, Self::Mul => a*b }
    }

    fn exact(self,a:&ExactInt,b:&ExactInt) -> (out:ExactInt)
        ensures out.view_int() == self.apply(a.view_int(),b.view_int()),
    {
        match self { Self::Add => a.add(b), Self::Sub => a.sub(b), Self::Mul => a.mul(b) }
    }
}

enum LiaEvalPolyFrame<'a> {
    Left(LiaEvalPolyOp,&'a IntPoly),
    Right(LiaEvalPolyOp,ExactInt),
}

spec fn lia_eval_poly_finish(stack:Seq<LiaEvalPolyFrame>, x:int, env:Seq<int>) -> int
    decreases stack.len(),
{
    if stack.len() == 0 { x } else {
        let v = match stack.last() {
            LiaEvalPolyFrame::Left(op,p) => op.apply(x,presburger_eval_poly(*p,env)),
            LiaEvalPolyFrame::Right(op,y) => op.apply(y.view_int(),x),
        };
        lia_eval_poly_finish(stack.drop_last(),v,env)
    }
}

spec fn lia_eval_poly_weight(stack:Seq<LiaEvalPolyFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 } else {
        lia_eval_poly_weight(stack.drop_last())+match stack.last() {
            LiaEvalPolyFrame::Left(_,p) => 2+3*lia_arity_poly_weight(*p),
            LiaEvalPolyFrame::Right(_,_) => 1,
        }
    }
}

spec fn lia_eval_poly_frame_fits(frame:LiaEvalPolyFrame,len:nat) -> bool {
    match frame {
        LiaEvalPolyFrame::Left(_,p) => presburger_poly_env_len(0,*p) <= len,
        LiaEvalPolyFrame::Right(_,_) => true,
    }
}

spec fn lia_eval_poly_stack_fits(stack:Seq<LiaEvalPolyFrame>,len:nat) -> bool {
    forall|j:int| 0 <= j < stack.len() ==> #[trigger] lia_eval_poly_frame_fits(stack[j],len)
}

proof fn lemma_lia_eval_poly_push(stack:Seq<LiaEvalPolyFrame>,frame:LiaEvalPolyFrame,env:Seq<int>,x:int)
    ensures
        lia_eval_poly_finish(stack.push(frame),x,env) == lia_eval_poly_finish(stack,match frame {
            LiaEvalPolyFrame::Left(op,p) => op.apply(x,presburger_eval_poly(*p,env)),
            LiaEvalPolyFrame::Right(op,y) => op.apply(y.view_int(),x),
        },env),
        lia_eval_poly_weight(stack.push(frame)) == lia_eval_poly_weight(stack)+match frame {
            LiaEvalPolyFrame::Left(_,p) => 2+3*lia_arity_poly_weight(*p),
            LiaEvalPolyFrame::Right(_,_) => 1,
        },
        lia_eval_poly_stack_fits(stack,env.len()) && lia_eval_poly_frame_fits(frame,env.len())
            ==> lia_eval_poly_stack_fits(stack.push(frame),env.len()),
{
    assert(stack.push(frame).drop_last() =~= stack);
}

#[verifier::spinoff_prover]
fn lia_eval_poly_checked(expr:&IntPoly,env:&[ExactInt]) -> (out:Option<ExactInt>)
    ensures match out {
        Some(value) => presburger_poly_env_len(0,*expr) <= env@.len()
            && value.view_int() == presburger_eval_poly(*expr,env@.map_values(|v:ExactInt| v.view_int())),
        None => presburger_poly_env_len(0,*expr) > env@.len(),
    },
{
    if !lia_arity_frame_fits((LiaArityNode::Poly(expr),0u128,Ghost(0nat)),env.len()) {
        return None;
    }
    let ghost model = env@.map_values(|v:ExactInt| v.view_int());
    let mut stack = Vec::new();
    let mut next = Some(expr);
    let mut value = ExactInt::zero();
    loop
        invariant
            model == env@.map_values(|v:ExactInt| v.view_int()),
            presburger_poly_env_len(0,*expr) <= env@.len(),
            lia_eval_poly_stack_fits(stack@,model.len()),
            next.is_some() ==> presburger_poly_env_len(0,*next.unwrap()) <= model.len(),
            lia_eval_poly_finish(stack@,match next { Some(p) => presburger_eval_poly(*p,model), None => value.view_int() },model)
                == presburger_eval_poly(*expr,model),
        decreases lia_eval_poly_weight(stack@)+match next { Some(p) => 3*lia_arity_poly_weight(*p), None => 0nat },
    {
        if let Some(node) = next {
            next = None;
            match node {
                IntPoly::Const(c) => value = c.clone_int(),
                IntPoly::Var(v) => {
                    if *v < env.len() {
                        value = env[*v].clone_int();
                        assert(model[*v as int] == env@[*v as int].view_int());
                    } else {
                        // This model case is possible only at saturated arity.
                        assert(env@.len() == usize::MAX);
                        value = ExactInt::zero();
                    }
                },
                IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
                    let op = match node {
                        IntPoly::Add(_,_) => LiaEvalPolyOp::Add,
                        IntPoly::Sub(_,_) => LiaEvalPolyOp::Sub,
                        _ => LiaEvalPolyOp::Mul,
                    };
                    let frame = LiaEvalPolyFrame::Left(op,&**r);
                    proof { lemma_lia_eval_poly_push(stack@,frame,model,presburger_eval_poly(**l,model)); }
                    stack.push(frame);
                    next = Some(&**l);
                },
            }
        } else if stack.len() == 0 {
            return Some(value);
        } else {
            let ghost prev = stack@;
            let frame = stack.pop().unwrap();
            let ghost rest = stack@;
            proof {
                assert(prev =~= rest.push(frame));
                lemma_lia_eval_poly_push(rest,frame,model,value.view_int());
                assert(lia_eval_poly_frame_fits(prev[prev.len() as int-1],model.len()));
                assert forall|j:int| 0 <= j < rest.len() implies #[trigger] lia_eval_poly_frame_fits(rest[j],model.len()) by {
                    assert(rest[j] == prev[j]);
                }
            }
            match frame {
                LiaEvalPolyFrame::Left(op,rhs) => {
                    let new = LiaEvalPolyFrame::Right(op,value);
                    proof { lemma_lia_eval_poly_push(rest,new,model,presburger_eval_poly(*rhs,model)); }
                    stack.push(new);
                    next = Some(rhs);
                    value = ExactInt::zero();
                },
                LiaEvalPolyFrame::Right(op,lhs) => value = op.exact(&lhs,&value),
            }
        }
    }
}

fn lia_eval_const_atom(atom:&ConstIntAtom,env:&[ExactInt]) -> (out:Option<bool>)
    ensures match out {
        Some(result) => presburger_const_atom_env_len(0,*atom) <= env@.len()
            && lia_const_atom_modulus_valid(*atom)
            && result == presburger_eval_const_atom(*atom,env@.map_values(|v:ExactInt| v.view_int())),
        None => presburger_const_atom_env_len(0,*atom) > env@.len() || !lia_const_atom_modulus_valid(*atom),
    },
{
    let ghost model = env@.map_values(|v:ExactInt| v.view_int());
    match atom {
        ConstIntAtom::Cmp {op,lhs,rhs} => {
            let a = match lia_eval_affine_checked(lhs,env) { Some(v) => v, None => return None };
            let b = match lia_eval_affine_checked(rhs,env) { Some(v) => v, None => return None };
            Some(cmp_eval_int(*op,&a,&b))
        },
        ConstIntAtom::Congr {expr,modulus,rem} => {
            if *modulus == 0 { return None; }
            let a = match lia_eval_affine_checked(expr,env) { Some(v) => v, None => return None };
            let m = ExactInt::from_usize(*modulus);
            let (_,x) = a.div_rem_euclid_pos(&m);
            let (_,y) = rem.div_rem_euclid_pos(&m);
            Some(x.eq_int(&y))
        },
    }
}

spec fn lia_const_atom_modulus_valid(atom:ConstIntAtom) -> bool {
    match atom { ConstIntAtom::Congr {modulus,..} => modulus > 0, _ => true }
}

fn lia_plan_wf_check(plan: &LiaCTRAPlan) -> (valid: bool)
    ensures valid == plan.wf(),
{
    let zero = ExactRat::zero();
    lia_query_is_wf(&plan.body)
        && exact_rat_is_wf(&plan.past)
        && exact_rat_is_wf(&plan.future)
        && !plan.past.lt_rat(&zero)
        && !plan.future.lt_rat(&zero)
}

spec fn lia_tuple_matches(row: Seq<ExactInt>, values: Seq<ExactInt>) -> bool {
    row.len() == values.len() && forall|k: int| 0 <= k < values.len()
        ==> (#[trigger] row[k]).view_int() == values[k].view_int()
}

fn lia_eval_tuple_matches(row: &[ExactInt], values: &[ExactInt]) -> (out: bool)
    ensures out == lia_tuple_matches(row@, values@),
{
    if row.len() != values.len() {
        return false;
    }
    let mut k = 0usize;
    while k < row.len()
        invariant
            row@.len() == values@.len(),
            k <= row@.len(),
            forall|a: int| 0 <= a < k ==> (#[trigger] row@[a]).view_int() == values@[a].view_int(),
        decreases row@.len() - k,
    {
        if !row[k].eq_int(&values[k]) {
            assert(!lia_tuple_matches(row@, values@));
            return false;
        }
        k += 1;
    }
    true
}

proof fn lemma_lia_eval_rows_step(rels: Seq<(String, Vec<Vec<ExactInt>>)>, name: String, k: int)
    requires 0 <= k < rels.len(),
    ensures
        rels[k].0@ == name@ ==> presburger_rows_for(rels.skip(k), name) == rels[k].1@,
        rels[k].0@ != name@ ==> presburger_rows_for(rels.skip(k), name) == presburger_rows_for(rels.skip(k+1), name),
{
    assert(rels.skip(k)[0] == rels[k]);
    assert(rels.skip(k).drop_first() =~= rels.skip(k+1));
}

fn lia_eval_rows<'a>(s: &'a IntSnapshot, name: &String) -> (out: &'a [Vec<ExactInt>])
    ensures out@ == presburger_rows_for(s.relations_spec(), *name),
{
    let rels = s.relations();
    let mut k = 0usize;
    assert(rels@.skip(0) =~= rels@);
    while k < rels.len()
        invariant
            k <= rels@.len(),
            rels@ == s.relations_spec(),
            presburger_rows_for(rels@, *name) == presburger_rows_for(rels@.skip(k as int), *name),
        decreases rels@.len() - k,
    {
        proof { lemma_lia_eval_rows_step(rels@, *name, k as int); }
        if rels[k].0.as_str() == name.as_str() {
            return rels[k].1.as_slice();
        }
        k += 1;
    }
    let none: &[Vec<ExactInt>] = &[];
    assert(rels@.skip(k as int) =~= Seq::<(String, Vec<Vec<ExactInt>>)>::empty());
    none
}

fn lia_eval_holds(s: &IntSnapshot, name: &String, values: &[ExactInt]) -> (out: bool)
    ensures out == (exists|k: int| 0 <= k < presburger_rows_for(s.relations_spec(), *name).len()
        && #[trigger] lia_tuple_matches(presburger_rows_for(s.relations_spec(), *name)[k]@, values@)),
{
    let rows = lia_eval_rows(s, name);
    let mut k = 0usize;
    while k < rows.len()
        invariant
            k <= rows@.len(),
            rows@ == presburger_rows_for(s.relations_spec(), *name),
            forall|a: int| 0 <= a < k ==> !#[trigger] lia_tuple_matches(rows@[a]@, values@),
        decreases rows@.len() - k,
    {
        if lia_eval_tuple_matches(rows[k].as_slice(), values) {
            assert(lia_tuple_matches(rows@[k as int]@, values@));
            return true;
        }
        k += 1;
    }
    false
}

#[verifier::spinoff_prover]
fn lia_eval_relation(
    s: &IntSnapshot, name: &String, args: &[ConstIntAffineExpr], env: &[ExactInt],
) -> (out: Option<bool>)
    ensures
        out.is_some() == (forall|k: int| 0 <= k < args@.len()
            ==> #[trigger] presburger_affine_env_len(0, args@[k]) <= env@.len()),
        out.is_some() ==> out.unwrap() == presburger_query_rel_holds(
            *s, *name, args@, env@.map_values(|v: ExactInt| v.view_int()),
        ),
{
    let mut values: Vec<ExactInt> = Vec::with_capacity(args.len());
    let mut k = 0usize;
    let ghost model = env@.map_values(|v: ExactInt| v.view_int());
    while k < args.len()
        invariant
            values@.len() == k,
            k <= args@.len(),
            model == env@.map_values(|v: ExactInt| v.view_int()),
            forall|j: int| 0 <= j < k ==> #[trigger] presburger_affine_env_len(0,args@[j]) <= env@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] values@[j]).view_int() == presburger_eval_affine(args@[j],model),
        decreases args@.len()-k,
    {
        let v = match lia_eval_affine_checked(&args[k], env) {
            Some(v) => v,
            None => {
                assert(presburger_affine_env_len(0,args@[k as int]) > env@.len());
                return None;
            },
        };
        values.push(v);
        k += 1;
    }
    let result = lia_eval_holds(s, name, values.as_slice());
    proof {
        let rows = presburger_rows_for(s.relations_spec(), *name);
        assert forall|i: int| 0 <= i < rows.len()
            implies #[trigger] lia_tuple_matches(rows[i]@, values@)
                == (rows[i]@.len() == args@.len()
                    && (forall|k: int| 0 <= k < args@.len() ==> (#[trigger] rows[i]@[k]).view_int()
                        == presburger_eval_affine(args@[k], model))) by {
            if rows[i]@.len() == args@.len() {
                assert forall|k: int| 0 <= k < args@.len()
                    implies (#[trigger] values@[k]).view_int() == presburger_eval_affine(args@[k], model) by {}
                if lia_tuple_matches(rows[i]@, values@) {
                    assert forall|k: int| 0 <= k < args@.len() implies
                        (#[trigger] rows[i]@[k]).view_int() == presburger_eval_affine(args@[k], model) by {}
                } else {
                    assert(!(forall|k: int| 0 <= k < args@.len() ==> (#[trigger] rows[i]@[k]).view_int()
                        == presburger_eval_affine(args@[k], model))) by {
                        let k = choose|k: int| 0 <= k < values@.len()
                            && (#[trigger] rows[i]@[k]).view_int() != values@[k].view_int();
                        assert(values@[k].view_int() == presburger_eval_affine(args@[k], model));
                    }
                }
            }
        }
        if result {
            let i = choose|i: int| 0 <= i < rows.len() && #[trigger] lia_tuple_matches(rows[i]@, values@);
            assert(rows[i]@.len() == args@.len());
            assert(presburger_query_rel_holds(*s, *name, args@, model));
        }
        if presburger_query_rel_holds(*s, *name, args@, model) {
            let i = choose|i: int| 0 <= i < rows.len() && (#[trigger] rows[i])@.len() == args@.len()
                && (forall|k: int| 0 <= k < args@.len() ==> (#[trigger] rows[i]@[k]).view_int()
                    == presburger_eval_affine(args@[k], model));
            assert(lia_tuple_matches(rows[i]@, values@));
            assert(result);
        }
    }
    Some(result)
}

fn lia_eval_timepoint(
    trace: &IntIndexedTrace, i: usize, var: usize, env: &[ExactInt],
) -> (out: Option<bool>)
    requires trace.wf_spec(), i < trace.ts_spec().len(),
    ensures
        out.is_some() == (presburger_var_req(0, var as nat) <= env@.len()),
        out.is_some() ==> out.unwrap() == (trace.base_idx_spec() as int + i as int
            == presburger_env_at(env@.map_values(|v: ExactInt| v.view_int()), var)),
{
    if var < env.len() {
        let target = ExactInt::from_usize(trace.base_idx() + i);
        let matched = env[var].eq_int(&target);
        assert(env@.map_values(|v: ExactInt| v.view_int())[var as int] == env@[var as int].view_int());
        Some(matched)
    } else if env.len() == usize::MAX {
        // The arity model saturates at usize::MAX.
        Some(trace.base_idx() == 0 && i == 0)
    } else {
        None
    }
}
spec fn lia_domain_has(values: Seq<ExactInt>, value: int) -> bool {
    exists|k:int| 0 <= k < values.len() && (#[trigger] values[k]).view_int() == value
}

spec fn lia_domain_unique(values: Seq<ExactInt>) -> bool {
    forall|i:int,j:int| 0 <= i < j < values.len() ==>
        (#[trigger] values[i]).view_int() != (#[trigger] values[j]).view_int()
}

fn lia_eval_domain_insert(mut values: Vec<ExactInt>, value: &ExactInt) -> (out: Vec<ExactInt>)
    requires lia_domain_unique(values@),
    ensures
        lia_domain_unique(out@),
        lia_domain_has(out@, value.view_int()),
        out@ == values@ || out@ == values@.push(*value),
        forall|v:int| #[trigger] lia_domain_has(out@,v) == (lia_domain_has(values@,v) || v == value.view_int()),
{
    let mut i = 0usize;
    while i < values.len()
        invariant
            lia_domain_unique(values@),
            i <= values@.len(),
            forall|k:int| 0 <= k < i ==> (#[trigger] values@[k]).view_int() != value.view_int(),
        decreases values@.len()-i,
    {
        if values[i].eq_int(value) {
            assert(lia_domain_has(values@,value.view_int()));
            return values;
        }
        i += 1;
    }
    let ghost before = values@;
    values.push(value.clone_int());
    proof {
        assert forall|i:int,j:int| 0 <= i < j < values@.len()
            implies (#[trigger] values@[i]).view_int() != (#[trigger] values@[j]).view_int() by {
            if j < before.len() {
                assert(values@[i] == before[i]);
                assert(values@[j] == before[j]);
            } else {
                assert(values@[i] == before[i]);
                assert(before[i].view_int() != value.view_int());
            }
        }
        assert forall|v:int| #[trigger] lia_domain_has(values@,v)
            implies lia_domain_has(before,v) || v == value.view_int() by {
            let k = choose|k:int| 0 <= k < values@.len() && (#[trigger] values@[k]).view_int() == v;
            if k < before.len() { assert(values@[k] == before[k]); }
        }
        assert forall|v:int| lia_domain_has(before,v) || v == value.view_int()
            implies #[trigger] lia_domain_has(values@,v) by {
            if v != value.view_int() {
                let k = choose|k:int| 0 <= k < before.len() && (#[trigger] before[k]).view_int() == v;
                assert(values@[k] == before[k]);
                assert(values@[k].view_int()==v);
            } else {
                assert(values@[before.len() as int].view_int()==v);
            }
        }
    }
    values
}

#[cfg(verus_keep_ghost)]
type LiaDomainCell = (int,int,int);

spec fn lia_eval_snapshot_cell(s: IntSnapshot, cell: LiaDomainCell) -> ExactInt {
    s.relations_spec()[cell.0].1@[cell.1]@[cell.2]
}

spec fn lia_eval_valid_cell(s: IntSnapshot, cell: LiaDomainCell) -> bool {
    0 <= cell.0 < s.relations_spec().len()
        && 0 <= cell.1 < s.relations_spec()[cell.0].1@.len()
        && 0 <= cell.2 < s.relations_spec()[cell.0].1@[cell.1]@.len()
}

spec fn lia_eval_before_cell(cell: LiaDomainCell, end: LiaDomainCell) -> bool {
    cell.0 < end.0 || (cell.0 == end.0
        && (cell.1 < end.1 || (cell.1 == end.1 && cell.2 < end.2)))
}

spec fn lia_eval_snapshot_domain_prefix(s: IntSnapshot, out: Seq<ExactInt>, end: LiaDomainCell) -> bool {
    &&& lia_domain_unique(out)
    &&& (forall|c:LiaDomainCell| #[trigger] lia_eval_valid_cell(s,c) && lia_eval_before_cell(c,end)
        ==> lia_domain_has(out,lia_eval_snapshot_cell(s,c).view_int()))
    &&& (forall|v:int| #[trigger] lia_domain_has(out,v) ==> int_snapshot_contains_spec(s,v))
}

#[verifier::spinoff_prover]
fn lia_eval_snapshot_domain(s: &IntSnapshot) -> (out: Vec<ExactInt>)
    ensures
        lia_domain_unique(out@),
        forall|v:int| #[trigger] lia_domain_has(out@,v) == int_snapshot_contains_spec(*s,v),
{
    let rels = s.relations();
    let mut out: Vec<ExactInt> = Vec::new();
    let mut r = 0usize;
    while r < rels.len()
        invariant
            r <= rels@.len(),
            rels@ == s.relations_spec(),
            lia_eval_snapshot_domain_prefix(*s,out@,(r as int,0,0)),
        decreases rels@.len()-r,
    {
        let rows = &rels[r].1;
        let mut j = 0usize;
        while j < rows.len()
            invariant
                j <= rows@.len(), r < rels@.len(),
                rels@ == s.relations_spec(), *rows == rels@[r as int].1,
                lia_eval_snapshot_domain_prefix(*s,out@,(r as int,j as int,0)),
            decreases rows@.len()-j,
        {
            let row = &rows[j];
            let mut k = 0usize;
            while k < row.len()
                invariant
                    k <= row@.len(), j < rows@.len(), r < rels@.len(),
                    rels@ == s.relations_spec(), *rows == rels@[r as int].1, *row == rows@[j as int],
                    lia_eval_snapshot_domain_prefix(*s,out@,(r as int,j as int,k as int)),
                decreases row@.len()-k,
            {
                let val = &row[k];
                let ghost past = out@;
                let ghost stop = (r as int,j as int,k as int);
                let ghost next = (r as int,j as int,k as int + 1);
                out = lia_eval_domain_insert(out,val);
                proof {
                    assert(s.relations_spec()[r as int].1@[j as int]@[k as int] == *val);
                    assert(int_snapshot_contains_spec(*s,val.view_int()));
                    assert forall|c:LiaDomainCell| #[trigger] lia_eval_valid_cell(*s,c)
                        && lia_eval_before_cell(c,next) implies
                        lia_domain_has(out@,lia_eval_snapshot_cell(*s,c).view_int()) by {
                        if c == stop {
                            assert(lia_eval_snapshot_cell(*s,c) == *val);
                        } else {
                            assert(lia_eval_before_cell(c,stop));
                            assert(lia_domain_has(past,lia_eval_snapshot_cell(*s,c).view_int()));
                        }
                    }
                    assert forall|v:int| #[trigger] lia_domain_has(out@,v) implies
                        int_snapshot_contains_spec(*s,v) by {
                        if v != val.view_int() {
                            assert(lia_domain_has(past,v));
                        }
                    }
                }
                k += 1;
            }
            proof {
                assert forall|c:LiaDomainCell| #[trigger] lia_eval_valid_cell(*s,c)
                    && lia_eval_before_cell(c,(r as int,j as int+1,0)) implies
                    lia_domain_has(out@,lia_eval_snapshot_cell(*s,c).view_int()) by {
                    assert(lia_eval_before_cell(c,(r as int,j as int,k as int)));
                }
            }
            j += 1;
        }
        proof {
            assert forall|c:LiaDomainCell| #[trigger] lia_eval_valid_cell(*s,c)
                && lia_eval_before_cell(c,(r as int+1,0,0)) implies
                lia_domain_has(out@,lia_eval_snapshot_cell(*s,c).view_int()) by {
                assert(lia_eval_before_cell(c,(r as int,j as int,0)));
            }
        }
        r += 1;
    }
    proof {
        let rs = s.relations_spec();
        assert forall|v:int| int_snapshot_contains_spec(*s,v) implies #[trigger] lia_domain_has(out@,v) by {
            let (r,j,k) = choose|r:int,j:int,k:int| 0<=r<rs.len()
                && 0<=j<rs[r].1@.len() && 0<=k<rs[r].1@[j]@.len()
                && #[trigger] rs[r].1@[j]@[k].view_int()==v;
            let c = (r,j,k);
            assert(lia_eval_valid_cell(*s,c));
            assert(lia_eval_before_cell(c,(rs.len() as int,0,0)));
        }
    }
    out
}

spec fn lia_eval_trace_domain_prefix(t: IntIndexedTrace, idx: int, value: int) -> bool {
    exists|i:int| 0 <= i < idx && #[trigger] int_snapshot_contains_spec(t.snapshots_spec()[i],value)
}

#[verifier::spinoff_prover]
fn lia_eval_trace_domain(t: &IntIndexedTrace) -> (out: Vec<ExactInt>)
    ensures
        lia_domain_unique(out@),
        forall|v:int| #[trigger] lia_domain_has(out@,v) ==
            presburger_value_in_window(*t,0,t.snapshots_spec().len() as int,v),
{
    let snapshots = t.snapshots();
    let mut out: Vec<ExactInt> = Vec::new();
    let mut i = 0usize;
    while i < snapshots.len()
        invariant
            i <= snapshots@.len(), snapshots@ == t.snapshots_spec(),
            lia_domain_unique(out@),
            forall|v:int| #[trigger] lia_domain_has(out@,v) == lia_eval_trace_domain_prefix(*t,i as int,v),
        decreases snapshots@.len()-i,
    {
        let local = lia_eval_snapshot_domain(&snapshots[i]);
        let mut j = 0usize;
        while j < local.len()
            invariant
                i < snapshots@.len(), snapshots@ == t.snapshots_spec(),
                j <= local@.len(),
                lia_domain_unique(out@),
                forall|v:int| #[trigger] lia_domain_has(local@,v) == int_snapshot_contains_spec(snapshots@[i as int],v),
                forall|v:int| #[trigger] lia_domain_has(out@,v)
                    == (lia_eval_trace_domain_prefix(*t,i as int,v) || lia_domain_has(local@.take(j as int),v)),
            decreases local@.len()-j,
        {
            let value = &local[j];
            let ghost old = out@;
            out = lia_eval_domain_insert(out,value);
            proof {
                let before = local@.take(j as int);
                let after = local@.take(j as int+1);
                assert(after =~= before.push(*value));
                assert forall|v:int| #[trigger] lia_domain_has(after,v)
                    == (lia_domain_has(before,v) || v == value.view_int()) by {
                    if lia_domain_has(after,v) {
                        let k=choose|k:int| 0 <= k < after.len() && (#[trigger] after[k]).view_int()==v;
                        if k < before.len() { assert(after[k] == before[k]); }
                    }
                    if lia_domain_has(before,v) {
                        let k=choose|k:int| 0 <= k < before.len() && (#[trigger] before[k]).view_int()==v;
                        assert(after[k] == before[k]);
                    }
                    assert(after[j as int] == *value);
                }
                assert forall|v:int| #[trigger] lia_domain_has(out@,v)
                    == (lia_eval_trace_domain_prefix(*t,i as int,v) || lia_domain_has(after,v)) by {
                    assert(lia_domain_has(old,v) == (lia_eval_trace_domain_prefix(*t,i as int,v)
                        || lia_domain_has(before,v)));
                }
            }
            j += 1;
        }
        proof {
            assert(local@.take(j as int) =~= local@);
            assert forall|v:int| #[trigger] lia_domain_has(out@,v) == lia_eval_trace_domain_prefix(*t,i as int+1,v) by {
                assert(lia_domain_has(local@,v) == int_snapshot_contains_spec(snapshots@[i as int],v));
                if lia_eval_trace_domain_prefix(*t,i as int+1,v) {
                    let k = choose|k:int| 0 <= k < i as int+1
                        && #[trigger] int_snapshot_contains_spec(t.snapshots_spec()[k],v);
                    if k < i { assert(lia_eval_trace_domain_prefix(*t,i as int,v)); }
                }
                if lia_eval_trace_domain_prefix(*t,i as int,v) {
                    let k = choose|k:int| 0 <= k < i
                        && #[trigger] int_snapshot_contains_spec(t.snapshots_spec()[k],v);
                    assert(k < i as int+1);
                }
            }
        }
        i += 1;
    }
    out
}

#[cfg(verus_keep_ghost)]
ghost enum LiaBoolView {
    Cmp(int,int,CmpOp),
    Congr(int,int,usize,int),
    Guard(bool),
    Neg(Box<LiaBoolView>),
    Conj(Box<LiaBoolView>,Box<LiaBoolView>),
    Disj(Box<LiaBoolView>,Box<LiaBoolView>),
}

spec fn lia_bool_view(p: BoolLIA) -> LiaBoolView
    decreases p,
{
    match p {
        BoolLIA::Cmp(a) => LiaBoolView::Cmp(a.a.view_int(),a.b.view_int(),a.op),
        BoolLIA::Congr(c) => LiaBoolView::Congr(c.a.view_int(),c.b.view_int(),c.modulus,c.rem.view_int()),
        BoolLIA::Guard(b) => LiaBoolView::Guard(b),
        BoolLIA::Neg(p) => LiaBoolView::Neg(Box::new(lia_bool_view(*p))),
        BoolLIA::Conj(p,q) => LiaBoolView::Conj(Box::new(lia_bool_view(*p)),Box::new(lia_bool_view(*q))),
        BoolLIA::Disj(p,q) => LiaBoolView::Disj(Box::new(lia_bool_view(*p)),Box::new(lia_bool_view(*q))),
    }
}

spec fn lia_eval_bool_view(p: LiaBoolView, z: int) -> bool
    decreases p,
{
    match p {
        LiaBoolView::Cmp(a,b,op) => cmp_eval_int_spec(op,a*z,b),
        LiaBoolView::Congr(a,b,m,r) => 0 < m && (a*z+b) % (m as int) == r % (m as int),
        LiaBoolView::Guard(b) => b,
        LiaBoolView::Neg(p) => !lia_eval_bool_view(*p,z),
        LiaBoolView::Conj(p,q) => lia_eval_bool_view(*p,z) && lia_eval_bool_view(*q,z),
        LiaBoolView::Disj(p,q) => lia_eval_bool_view(*p,z) || lia_eval_bool_view(*q,z),
    }
}

spec fn lia_eval_bool(p: BoolLIA, z: int) -> bool {
    lia_eval_bool_view(lia_bool_view(p),z)
}

spec fn lia_param_atom_model(a: ParametricLiaAtom, env: Seq<int>) -> LiaBoolView {
    match a {
        ParametricLiaAtom::Cmp { slope,bound,op } =>
            LiaBoolView::Cmp(presburger_eval_slope(slope,env),presburger_eval_poly(bound,env),op),
        ParametricLiaAtom::Congr { slope,intercept,modulus,rem } =>
            LiaBoolView::Congr(presburger_eval_slope(slope,env),presburger_eval_poly(intercept,env),
                modulus,rem.view_int()),
    }
}

spec fn lia_param_matrix_model(m: ParametricLiaMatrix, env: Seq<int>) -> LiaBoolView
    decreases m,
{
    match m {
        ParametricLiaMatrix::Atom(a) => lia_param_atom_model(a,env),
        ParametricLiaMatrix::Neg(p) => LiaBoolView::Neg(Box::new(lia_param_matrix_model(*p,env))),
        ParametricLiaMatrix::Conj(p,q) => LiaBoolView::Conj(
            Box::new(lia_param_matrix_model(*p,env)),Box::new(lia_param_matrix_model(*q,env))),
        ParametricLiaMatrix::Disj(p,q) => LiaBoolView::Disj(
            Box::new(lia_param_matrix_model(*p,env)),Box::new(lia_param_matrix_model(*q,env))),
    }
}

proof fn lemma_lia_param_eval(m: ParametricLiaMatrix, env: Seq<int>, z: int)
    ensures lia_eval_bool_view(lia_param_matrix_model(m,env),z) == presburger_eval_param(m,env,z),
    decreases m,
{
    match m {
        ParametricLiaMatrix::Atom(a) => { match a { ParametricLiaAtom::Cmp { .. } |
            ParametricLiaAtom::Congr { .. } => {} } },
        ParametricLiaMatrix::Neg(p) => lemma_lia_param_eval(*p,env,z),
        ParametricLiaMatrix::Conj(p,q) | ParametricLiaMatrix::Disj(p,q) => {
            lemma_lia_param_eval(*p,env,z);
            lemma_lia_param_eval(*q,env,z);
        },
    }
}

fn lia_eval_slope(slope: &Option<IntPoly>, env: &[ExactInt]) -> (out: Option<ExactInt>)
    ensures match out {
        Some(a) => presburger_slope_env_len(0,*slope) <= env@.len()
            && a.view_int() == presburger_eval_slope(*slope,env@.map_values(|v:ExactInt| v.view_int())),
        None => presburger_slope_env_len(0,*slope) > env@.len(),
    },
{
    match slope {
        Some(p) => lia_eval_poly_checked(p,env),
        None => Some(ExactInt::zero()),
    }
}

fn lia_eval_param_atom(a: &ParametricLiaAtom, env: &[ExactInt]) -> (out: Option<BoolLIA>)
    ensures match out {
        Some(p) => presburger_parametric_atom_env_len(0,*a) <= env@.len()
            && lia_bool_view(p)==lia_param_atom_model(*a,env@.map_values(|v:ExactInt| v.view_int())),
        None => presburger_parametric_atom_env_len(0,*a) > env@.len(),
    },
{
    match a {
        ParametricLiaAtom::Cmp { slope,bound,op } => {
            let a=lia_eval_slope(slope,env)?;
            let b=lia_eval_poly_checked(bound,env)?;
            Some(BoolLIA::Cmp(LinearIntAtom1D{a,b,op:*op}))
        },
        ParametricLiaAtom::Congr { slope,intercept,modulus,rem } => {
            let a=lia_eval_slope(slope,env)?;
            let b=lia_eval_poly_checked(intercept,env)?;
            Some(BoolLIA::Congr(CongrIntAtom1D{a,b,modulus:*modulus,rem:rem.clone_int()}))
        },
    }
}

enum LiaParamEvalFrame<'a> {
    Neg,
    Left(bool, &'a ParametricLiaMatrix),
    Right(bool, BoolLIA),
}

spec fn lia_param_eval_frame(frame: LiaParamEvalFrame, active: LiaBoolView, env: Seq<int>) -> LiaBoolView {
    match frame {
        LiaParamEvalFrame::Neg => LiaBoolView::Neg(Box::new(active)),
        LiaParamEvalFrame::Left(conj,p) => {
            let right=lia_param_matrix_model(*p,env);
            if conj { LiaBoolView::Conj(Box::new(active),Box::new(right)) }
            else { LiaBoolView::Disj(Box::new(active),Box::new(right)) }
        },
        LiaParamEvalFrame::Right(conj,p) => {
            let left=lia_bool_view(p);
            if conj { LiaBoolView::Conj(Box::new(left),Box::new(active)) }
            else { LiaBoolView::Disj(Box::new(left),Box::new(active)) }
        },
    }
}

spec fn lia_param_eval_stack(stack: Seq<LiaParamEvalFrame>, active: LiaBoolView, env: Seq<int>) -> LiaBoolView
    decreases stack.len(),
{
    if stack.len()==0 { active }
    else { lia_param_eval_stack(stack.drop_last(),lia_param_eval_frame(stack.last(),active,env),env) }
}

spec fn lia_param_eval_arity(frame: LiaParamEvalFrame, width: nat) -> bool {
    match frame {
        LiaParamEvalFrame::Left(_,p) => presburger_parametric_env_len(0,*p)<=width,
        _ => true,
    }
}

spec fn lia_param_eval_fits(stack: Seq<LiaParamEvalFrame>, width: nat) -> bool
    decreases stack.len(),
{
    stack.len()==0 || (lia_param_eval_arity(stack.last(),width) && lia_param_eval_fits(stack.drop_last(),width))
}

spec fn lia_param_eval_frame_cost(frame: LiaParamEvalFrame) -> nat {
    match frame {
        LiaParamEvalFrame::Left(_,p) => 2+3*matrix_tree_size(*p),
        _=>1,
    }
}

spec fn lia_param_eval_cost(stack: Seq<LiaParamEvalFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 {0}
    else {lia_param_eval_cost(stack.drop_last())+lia_param_eval_frame_cost(stack.last())}
}

proof fn lemma_lia_param_eval_push(
    stack: Seq<LiaParamEvalFrame>, frame:LiaParamEvalFrame, active:LiaBoolView, env:Seq<int>,
)
    ensures
        lia_param_eval_fits(stack.push(frame),env.len()) ==
            (lia_param_eval_fits(stack,env.len()) && lia_param_eval_arity(frame,env.len())),
        lia_param_eval_cost(stack.push(frame)) == lia_param_eval_cost(stack)+lia_param_eval_frame_cost(frame),
        lia_param_eval_stack(stack.push(frame),active,env) ==
            lia_param_eval_stack(stack,lia_param_eval_frame(frame,active,env),env),
{
    assert(stack.push(frame).drop_last() =~= stack);
}

#[verifier::spinoff_prover]
fn lia_eval_param_matrix(m: &ParametricLiaMatrix, env: &[ExactInt]) -> (out: Option<BoolLIA>)
    ensures match out {
        Some(p) => presburger_parametric_env_len(0,*m) <= env@.len()
            && lia_bool_view(p)==lia_param_matrix_model(*m,env@.map_values(|v:ExactInt| v.view_int())),
        None => presburger_parametric_env_len(0,*m) > env@.len(),
    },
{
    if !lia_arity_frame_fits((LiaArityNode::Matrix(m),0u128,Ghost(0nat)),env.len()) {
        return None;
    }
    let ghost model = env@.map_values(|v:ExactInt| v.view_int());
    let mut stack = Vec::new();
    let mut next = Some(m);
    let mut value = BoolLIA::Guard(false);
    loop
        invariant
            model == env@.map_values(|v:ExactInt| v.view_int()),
            presburger_parametric_env_len(0,*m)<=model.len(),
            lia_param_eval_fits(stack@,model.len()),
            next.is_some() ==> presburger_parametric_env_len(0,*next.unwrap())<=model.len(),
            lia_param_eval_stack(stack@,match next { Some(p)=>lia_param_matrix_model(*p,model),
                None=>lia_bool_view(value) },model)==lia_param_matrix_model(*m,model),
        decreases lia_param_eval_cost(stack@)+match next {Some(p)=>3*matrix_tree_size(*p),None=>0nat},
    {
        if let Some(node)=next {
            next=None;
            match node {
                ParametricLiaMatrix::Atom(a) => value=lia_eval_param_atom(a,env).unwrap(),
                ParametricLiaMatrix::Neg(p) => {
                    let frame=LiaParamEvalFrame::Neg;
                    proof { lemma_lia_param_eval_push(stack@,frame,lia_param_matrix_model(**p,model),model); }
                    stack.push(frame);
                    next=Some(&**p);
                },
                ParametricLiaMatrix::Conj(p,q) | ParametricLiaMatrix::Disj(p,q) => {
                    let conj=matches!(node,ParametricLiaMatrix::Conj(_, _));
                    let frame=LiaParamEvalFrame::Left(conj,&**q);
                    proof { lemma_lia_param_eval_push(stack@,frame,lia_param_matrix_model(**p,model),model); }
                    stack.push(frame);
                    next=Some(&**p);
                },
            }
        } else if stack.len()==0 {
            return Some(value);
        } else {
            let ghost old=stack@;
            let frame=stack.pop().unwrap();
            let ghost rest=stack@;
            proof {
                assert(old =~= rest.push(frame));
                lemma_lia_param_eval_push(rest,frame,lia_bool_view(value),model);
            }
            match frame {
                LiaParamEvalFrame::Neg => value=BoolLIA::Neg(Box::new(value)),
                LiaParamEvalFrame::Left(conj,q) => {
                    let frame=LiaParamEvalFrame::Right(conj,value);
                    proof { lemma_lia_param_eval_push(rest,frame,lia_param_matrix_model(*q,model),model); }
                    stack.push(frame);
                    next=Some(q);
                    value=BoolLIA::Guard(false);
                },
                LiaParamEvalFrame::Right(conj,p) => {
                    value=if conj { BoolLIA::Conj(Box::new(p),Box::new(value)) }
                        else { BoolLIA::Disj(Box::new(p),Box::new(value)) };
                },
            }
        }
    }
}

fn lia_eval_bool_cmp(atom: &LinearIntAtom1D, z: &ExactInt) -> (out: bool)
    ensures out == lia_eval_bool(BoolLIA::Cmp(*atom),z.view_int()),
{
    let lhs=atom.a.mul(z);
    cmp_eval_int(atom.op,&lhs,&atom.b)
}

fn lia_eval_bool_congr(atom: &CongrIntAtom1D, z: &ExactInt) -> (out: bool)
    ensures out == lia_eval_bool(BoolLIA::Congr(*atom),z.view_int()),
{
    if atom.modulus==0 { return false; }
    let lhs=atom.a.mul(z).add(&atom.b);
    let modulus=ExactInt::from_usize(atom.modulus);
    let (_,expected)=atom.rem.div_rem_euclid_pos(&modulus);
    let (_,actual)=lhs.div_rem_euclid_pos(&modulus);
    actual.eq_int(&expected)
}

enum LiaBoolEvalFrame<'a> {
    Neg,
    Right(bool,&'a BoolLIA),
}

spec fn lia_eval_bool_combine(conj:bool,p:bool,q:bool) -> bool {
    if conj {p && q} else {p || q}
}

spec fn lia_eval_bool_stack(frames:Seq<LiaBoolEvalFrame>,b:bool,z:int) -> bool
    decreases frames.len(),
{
    if frames.len()==0 { b } else {
        let c=match frames.last() {
            LiaBoolEvalFrame::Neg=>!b,
            LiaBoolEvalFrame::Right(conj,p)=>lia_eval_bool_combine(conj,b,lia_eval_bool(*p,z)),
        };
        lia_eval_bool_stack(frames.drop_last(),c,z)
    }
}

spec fn lia_bool_cost(p:BoolLIA) -> nat
    decreases p,
{
    match p {
        BoolLIA::Neg(p)=>2+lia_bool_cost(*p),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>2+lia_bool_cost(*p)+lia_bool_cost(*q),
        _=>1,
    }
}

spec fn lia_bool_frame_cost(frame:LiaBoolEvalFrame) -> nat {
    match frame {
        LiaBoolEvalFrame::Neg=>1,
        LiaBoolEvalFrame::Right(_,p)=>1+lia_bool_cost(*p),
    }
}

spec fn lia_bool_stack_cost(frames:Seq<LiaBoolEvalFrame>) -> nat
    decreases frames.len(),
{
    if frames.len()==0 {0}
    else { lia_bool_stack_cost(frames.drop_last())+lia_bool_frame_cost(frames.last()) }
}

proof fn lemma_lia_eval_bool_push(frames:Seq<LiaBoolEvalFrame>,frame:LiaBoolEvalFrame,b:bool,z:int)
    ensures
        lia_bool_stack_cost(frames.push(frame))==lia_bool_stack_cost(frames)+lia_bool_frame_cost(frame),
        lia_eval_bool_stack(frames.push(frame),b,z)==lia_eval_bool_stack(frames,match frame {
            LiaBoolEvalFrame::Neg=>!b,
            LiaBoolEvalFrame::Right(conj,p)=>lia_eval_bool_combine(conj,b,lia_eval_bool(*p,z)),
        },z),
{
    assert(frames.push(frame).drop_last() =~= frames);
}

#[verifier::spinoff_prover]
fn lia_eval_bool_checked(root:&BoolLIA,z:&ExactInt) -> (out:bool)
    ensures out==lia_eval_bool(*root,z.view_int()),
{
    let mut frames=Vec::new();
    let mut next=Some(root);
    let mut value=false;
    let ghost k=z.view_int();
    loop
        invariant
            k==z.view_int(),
            lia_eval_bool_stack(frames@,match next { Some(p)=>lia_eval_bool(*p,k),None=>value },k)
                ==lia_eval_bool(*root,k),
        decreases lia_bool_stack_cost(frames@)+match next { Some(p)=>lia_bool_cost(*p),None=>0nat },
    {
        if let Some(node)=next {
            next=None;
            match node {
                BoolLIA::Cmp(a)=>value=lia_eval_bool_cmp(a,z),
                BoolLIA::Congr(c)=>value=lia_eval_bool_congr(c,z),
                BoolLIA::Guard(b)=>value=*b,
                BoolLIA::Neg(p)=>{
                    let f=LiaBoolEvalFrame::Neg;
                    proof { lemma_lia_eval_bool_push(frames@,f,lia_eval_bool(**p,k),k); }
                    frames.push(f);
                    next=Some(&**p);
                },
                BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
                    let f=LiaBoolEvalFrame::Right(matches!(node,BoolLIA::Conj(_, _)),&**q);
                    proof { lemma_lia_eval_bool_push(frames@,f,lia_eval_bool(**p,k),k); }
                    frames.push(f);
                    next=Some(&**p);
                },
            }
        } else if frames.len()==0 {
            return value;
        } else {
            let ghost before=frames@;
            let f=frames.pop().unwrap();
            proof {
                assert(before =~= frames@.push(f));
                lemma_lia_eval_bool_push(frames@,f,value,k);
            }
            match f {
                LiaBoolEvalFrame::Neg=>value=!value,
                LiaBoolEvalFrame::Right(conj,p)=>{
                    if conj==value { next=Some(p); }
                },
            }
        }
    }
}

struct LiaEvalConjBounds {
    guards: bool,
    lowers: Vec<ExactInt>,
    uppers: Vec<ExactInt>,
    excluded: Vec<ExactInt>,
}

impl LiaEvalConjBounds {
    spec fn permits(&self,z:int) -> bool {
        self.guards &&
            lia_lower_bounds(self.lowers@,z) && lia_upper_bounds(self.uppers@,z) &&
            !crate::lia_rqc::contains_int_elem(self.excluded@,z)
    }
}

spec fn lia_lower_bounds(bounds:Seq<ExactInt>,z:int) -> bool {
    forall|i:int| 0<=i<bounds.len() ==> (#[trigger] bounds[i]).view_int()<=z
}

spec fn lia_upper_bounds(bounds:Seq<ExactInt>,z:int) -> bool {
    forall|i:int| 0<=i<bounds.len() ==> z<=(#[trigger] bounds[i]).view_int()
}

proof fn lemma_lia_bound_push(xs:Seq<ExactInt>,x:ExactInt,z:int)
    ensures
        lia_lower_bounds(xs.push(x),z) == (lia_lower_bounds(xs,z) && x.view_int()<=z),
        lia_upper_bounds(xs.push(x),z) == (lia_upper_bounds(xs,z) && z<=x.view_int()),
{
    let ys=xs.push(x);
    assert(ys[xs.len() as int]==x);
    assert forall|i:int| 0<=i<xs.len() implies #[trigger] xs[i]==#[trigger] ys[i] by { if i < xs.len() { assert(xs[i] == ys[i]); } }
    if lia_lower_bounds(xs,z) && x.view_int()<=z {
        assert forall|i:int| 0<=i<ys.len() implies (#[trigger] ys[i]).view_int()<=z by { if i < xs.len() { assert(xs[i] == ys[i]); } }
    }
    if lia_lower_bounds(ys,z) {
        assert forall|i:int| 0<=i<xs.len() implies (#[trigger] xs[i]).view_int()<=z by { if i < xs.len() { assert(xs[i] == ys[i]); } }
    }
    if lia_upper_bounds(xs,z) && z<=x.view_int() {
        assert forall|i:int| 0<=i<ys.len() implies z<=(#[trigger] ys[i]).view_int() by { if i < xs.len() { assert(xs[i] == ys[i]); } }
    }
    if lia_upper_bounds(ys,z) {
        assert forall|i:int| 0<=i<xs.len() implies z<=(#[trigger] xs[i]).view_int() by { if i < xs.len() { assert(xs[i] == ys[i]); } }
    }
}

fn lia_eval_conj_bound(mut state:LiaEvalConjBounds, bound: crate::lia_rqc::LiaSplitBound) -> (out:LiaEvalConjBounds)
    ensures
        forall|z:int| #[trigger] out.permits(z) == (state.permits(z) && bound.holds_int_spec(z)),
{
    use crate::lia_rqc::LiaSplitBound;
    let ghost old=state;
    let ghost rule=bound;
    match bound {
        LiaSplitBound::Guard(b)=>state.guards=state.guards && b,
        LiaSplitBound::Lower(l)=>state.lowers.push(l),
        LiaSplitBound::Upper(u)=>state.uppers.push(u),
        LiaSplitBound::Exact(i)=>{
            state.lowers.push(i.clone_int());
            state.uppers.push(i);
        },
        LiaSplitBound::Neq(e)=>state.excluded.push(e),
    }
    proof {
        assert forall|z:int| #[trigger] state.permits(z) == (old.permits(z) && rule.holds_int_spec(z)) by {
            match rule {
                LiaSplitBound::Guard(_) => {},
                LiaSplitBound::Lower(l) => lemma_lia_bound_push(old.lowers@,l,z),
                LiaSplitBound::Upper(u) => lemma_lia_bound_push(old.uppers@,u,z),
                LiaSplitBound::Exact(i) => {
                    lemma_lia_bound_push(old.lowers@,i,z);
                    lemma_lia_bound_push(old.uppers@,i,z);
                },
                LiaSplitBound::Neq(e) => {
                    if crate::lia_rqc::contains_int_elem(state.excluded@,z) {
                        let j=choose|j:int| 0<=j<state.excluded@.len() && (#[trigger] state.excluded@[j]).view_int()==z;
                        if j<old.excluded@.len() { assert(state.excluded@[j]==old.excluded@[j]); }
                    }
                    if crate::lia_rqc::contains_int_elem(old.excluded@,z) {
                        let j=choose|j:int| 0<=j<old.excluded@.len() && (#[trigger] old.excluded@[j]).view_int()==z;
                        assert(state.excluded@[j]==old.excluded@[j]);
                    }
                    assert(state.excluded@[old.excluded@.len() as int]==e);
                },
            }
        }
    }
    state
}

spec fn lia_conj_admissible(p: BoolLIA) -> bool
    decreases p,
{
    match p {
        BoolLIA::Cmp(_) | BoolLIA::Guard(_)=>true,
        BoolLIA::Congr(c)=>c.modulus>0 && c.a.view_int()==0,
        BoolLIA::Neg(_) | BoolLIA::Disj(_,_)=>false,
        BoolLIA::Conj(p,q)=>lia_conj_admissible(*p) && lia_conj_admissible(*q),
    }
}

spec fn lia_conj_work_fit(work:Seq<&BoolLIA>) -> bool
    decreases work.len(),
{
    work.len()==0 || (lia_conj_admissible(*work.last()) && lia_conj_work_fit(work.drop_last()))
}

spec fn lia_conj_work_true(work:Seq<&BoolLIA>,z:int) -> bool
    decreases work.len(),
{
    work.len()==0 || (lia_eval_bool(*work.last(),z) && lia_conj_work_true(work.drop_last(),z))
}

spec fn lia_conj_work_cost(work:Seq<&BoolLIA>) -> nat
    decreases work.len(),
{
    if work.len()==0 {0} else { lia_bool_cost(*work.last())+lia_conj_work_cost(work.drop_last()) }
}

proof fn lemma_lia_eval_conj_push(work:Seq<&BoolLIA>, p:&BoolLIA)
    ensures
        lia_conj_work_fit(work.push(p))==(lia_conj_admissible(*p) && lia_conj_work_fit(work)),
        lia_conj_work_cost(work.push(p))==lia_bool_cost(*p)+lia_conj_work_cost(work),
        forall|z:int| #[trigger] lia_conj_work_true(work.push(p),z)==
            (lia_eval_bool(*p,z) && lia_conj_work_true(work,z)),
{
    assert(work.push(p).drop_last() =~= work);
}

#[verifier::spinoff_prover]
fn lia_eval_decide_helly(root: &BoolLIA) -> (out:Option<(bool,LiaRqcTierUsed)>)
    ensures
        out.is_some()==lia_conj_admissible(*root),
        out.is_some() ==> out.unwrap().0==(exists|z:int| lia_eval_bool(*root,z)),
{
    let mut work:Vec<&BoolLIA>=Vec::new();
    let mut state=LiaEvalConjBounds { guards:true, lowers:Vec::new(), uppers:Vec::new(), excluded:Vec::new() };
    proof { lemma_lia_eval_conj_push(work@,root); }
    work.push(root);
    while work.len()>0
        invariant
            lia_conj_work_fit(work@)==lia_conj_admissible(*root),
            forall|z:int| #[trigger] lia_eval_bool(*root,z) ==
                (state.permits(z) && lia_conj_work_true(work@,z)),
        decreases lia_conj_work_cost(work@),
    {
        let ghost prior=work@;
        let p=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(p));
            lemma_lia_eval_conj_push(rest,p);
        }
        let ghost old=state;
        let b=match p {
            BoolLIA::Guard(b)=>crate::lia_rqc::LiaSplitBound::Guard(*b),
            BoolLIA::Cmp(a)=>crate::lia_rqc::lia_sign_split_bound(&a.a,&a.b,a.op),
            BoolLIA::Congr(c)=>{
                if c.modulus==0 || !c.a.is_zero() { return None; }
                let b=lia_eval_bool_congr(c,&ExactInt::zero());
                proof {
                    assert forall|z:int| #[trigger] lia_eval_bool(*p,z)==b by {
                        assert(c.a.view_int()*z==0) by (nonlinear_arith) requires c.a.view_int()==0;
                    }
                }
                crate::lia_rqc::LiaSplitBound::Guard(b)
            },
            BoolLIA::Neg(_) | BoolLIA::Disj(_,_)=>return None,
            BoolLIA::Conj(x,y)=>{
                proof {
                    lemma_lia_eval_conj_push(rest,&**y);
                    lemma_lia_eval_conj_push(rest.push(&**y),&**x);
                    assert forall|z:int| #[trigger] lia_conj_work_true(rest.push(&**y).push(&**x),z)
                        == lia_conj_work_true(prior,z) by {
                        assert(lia_conj_work_true(rest.push(&**y),z) == (lia_eval_bool(**y,z) && lia_conj_work_true(rest,z)));
                    }
                }
                work.push(&**y);
                work.push(&**x);
                continue;
            },
        };
        assert(lia_conj_admissible(*p));
        assert forall|z:int| #[trigger] b.holds_int_spec(z)==lia_eval_bool(*p,z) by {
            match *p { BoolLIA::Cmp(_) => {}, BoolLIA::Congr(_) => {}, BoolLIA::Guard(_) => {}, _=>{} }
        }
        state=lia_eval_conj_bound(state,b);
        proof {
            assert forall|z:int| #[trigger] lia_eval_bool(*root,z) ==
                (state.permits(z) && lia_conj_work_true(rest,z)) by {
                assert(lia_eval_bool(*root,z) == (old.permits(z) && lia_conj_work_true(prior,z)));
                assert(state.permits(z) == (old.permits(z) && b.holds_int_spec(z)));
            }
        }
    }
    let (answer,probed_excl)=crate::lia_rqc::lia_helly_decide_with_probe(
        state.guards,&state.lowers,&state.uppers,&state.excluded);
    proof {
        let lows=state.lowers@;
        let ups=state.uppers@;
        let excluded=state.excluded@;
        if answer {
            let z=choose|z:int| (forall|i:int| 0<=i<lows.len() ==> (#[trigger] lows[i]).view_int()<=z)
                && (forall|i:int| 0<=i<ups.len() ==> z<=(#[trigger] ups[i]).view_int())
                && !crate::lia_rqc::contains_int_elem(excluded,z);
            assert(state.permits(z));
        }
        if exists|z:int| #[trigger] state.permits(z) {
            let z=choose|z:int| #[trigger] state.permits(z);
            assert(lia_lower_bounds(lows,z) && lia_upper_bounds(ups,z));
            assert(crate::lia_rqc::lia_helly_spec(state.guards,lows,ups,excluded));
        }
        if answer {
            let z=choose|z:int| #[trigger] state.permits(z);
            assert(lia_eval_bool(*root,z));
        }
        if exists|z:int| lia_eval_bool(*root,z) {
            let z=choose|z:int| lia_eval_bool(*root,z);
            assert(state.permits(z));
        }
    }
    Some((answer,LiaRqcTierUsed::Helly {probed_excl}))
}

spec fn lia_reduced_period(c:CongrIntAtom1D) -> int {
    let m=c.modulus as int;
    if m==0 {0} else {m/a_gcd(c.a.view_int()%m,m)}
}

fn lia_eval_reduced_period(c:&CongrIntAtom1D) -> (out:usize)
    ensures out as int==lia_reduced_period(*c),
{
    if c.modulus==0 {
        return 0;
    }
    if c.a.is_zero() {
        proof {
            use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse,lemma_fundamental_div_mod_converse_mod};
            let m=c.modulus as int;
            lemma_fundamental_div_mod_converse_mod(0,m,0,0);
            lemma_fundamental_div_mod_converse(m,m,1,0);
            reveal_with_fuel(a_gcd,2);
            assert(a_gcd(0,m)==m);
            assert(lia_reduced_period(*c)==1);
        }
        return 1;
    }
    let modulus=ExactInt::from_usize(c.modulus);
    let (_,rem)=c.a.div_rem_euclid_pos(&modulus);
    let r=rem.try_to_usize().unwrap();
    let g=matrix_period_gcd(r,c.modulus);
    proof { lemma_gcd_nonnegative(r as int,c.modulus as int); }
    c.modulus/g
}

proof fn lemma_lia_reduced_period_divides(c:CongrIntAtom1D)
    requires c.modulus>0,
    ensures 0<lia_reduced_period(c), shape_divides(lia_reduced_period(c), c.modulus as int),
        shape_divides(c.modulus as int,c.a.view_int()*lia_reduced_period(c)),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_mod_bound};
    let m=c.modulus as int;
    let a=c.a.view_int();
    let g=a_gcd(a%m,m);
    let t=m/g;
    let f=(a%m)/g;
    let q=a/m;
    lemma_mod_bound(a,m);
    lemma_gcd_nonnegative(a%m,m);
    lemma_fundamental_div_mod(a%m,g);
    lemma_fundamental_div_mod(m,g);
    lemma_fundamental_div_mod(a,m);
    assert(m==g*t && a==m*q+g*f);
    assert(t>0 && a*t==m*(q*t+f)) by (nonlinear_arith)
        requires m>0,g>0,m==g*t,a==m*q+g*f;
    assert(t*g==m) by (nonlinear_arith) requires m==g*t;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(m,t,g,0);
    lemma_shape_divides(t,m);
    assert(shape_divides(m,a*t));
}

spec fn lia_period_satisfies(root:BoolLIA,n:int) -> bool
    decreases root,
{
    match root {
        BoolLIA::Cmp(_) | BoolLIA::Guard(_) => true,
        BoolLIA::Congr(c) => c.modulus>0 && shape_divides(lia_reduced_period(c),n),
        BoolLIA::Neg(p) => lia_period_satisfies(*p,n),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q) =>
            lia_period_satisfies(*p,n) && lia_period_satisfies(*q,n),
    }
}

spec fn lia_period_pending(work:Seq<&BoolLIA>,n:int) -> bool
    decreases work.len(),
{
    work.len()==0 || (lia_period_satisfies(*work.last(),n) && lia_period_pending(work.drop_last(),n))
}

spec fn lia_period_weight(work:Seq<&BoolLIA>) -> nat
    decreases work.len(),
{
    if work.len()==0 {0} else {lia_bool_cost(*work.last())+lia_period_weight(work.drop_last())}
}

proof fn lemma_lia_eval_period_push(work:Seq<&BoolLIA>,p:&BoolLIA)
    ensures
        lia_period_weight(work.push(p))==lia_period_weight(work)+lia_bool_cost(*p),
        forall|n:int| #[trigger] lia_period_pending(work.push(p),n)==
            (lia_period_pending(work,n) && lia_period_satisfies(*p,n)),
{
    assert(work.push(p).drop_last() =~= work);
}

#[verifier::spinoff_prover]
fn lia_eval_joint_period(root:&BoolLIA) -> (out:Option<usize>)
    ensures match out {
        Some(p)=>0<p<=MAX_LIA_ENUM_PERIOD && lia_period_satisfies(*root,p as int)
            && (forall|n:int| #[trigger] lia_period_satisfies(*root,n)
                ==> shape_divides(p as int,n)),
        None=>forall|n:int| 0<n<=MAX_LIA_ENUM_PERIOD ==> !#[trigger] lia_period_satisfies(*root,n),
    },
{
    let mut period=1usize;
    let mut work:Vec<&BoolLIA>=Vec::new();
    proof {
        lemma_lia_eval_period_push(work@,root);
        assert forall|n:int| #[trigger] lia_period_satisfies(*root,n)
            == (shape_divides(1,n) && lia_period_pending(work@.push(root),n)) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(n,1,n,0);
            lemma_shape_divides(1,n);
        }
    }
    work.push(root);
    while work.len()>0
        invariant
            0<period<=MAX_LIA_ENUM_PERIOD,
            forall|n:int| #[trigger] lia_period_satisfies(*root,n)
                == (shape_divides(period as int,n) && lia_period_pending(work@,n)),
        decreases lia_period_weight(work@),
    {
        let ghost prior=work@;
        let node=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(node));
            lemma_lia_eval_period_push(rest,node);
        }
        match node {
            BoolLIA::Cmp(_) | BoolLIA::Guard(_)=>{},
            BoolLIA::Congr(c)=>{
                if c.modulus==0 {
                    assert forall|n:int| 0<n<=MAX_LIA_ENUM_PERIOD implies !#[trigger] lia_period_satisfies(*root,n) by {
                        assert(!lia_period_satisfies(*node,n));
                        assert(!lia_period_pending(prior,n));
                    }
                    return None;
                }
                let factor=lia_eval_reduced_period(c);
                proof { lemma_lia_reduced_period_divides(*c); }
                let ghost old=period as int;
                match bounded_shape_lcm(period,factor) {
                    None=>{
                        assert forall|n:int| 0<n<=MAX_LIA_ENUM_PERIOD implies !#[trigger] lia_period_satisfies(*root,n) by {
                            lemma_positive_shape_lcm_divides(old,factor as int,n);
                            if lia_period_satisfies(*root,n) {
                                assert(shape_divides(old,n) && lia_period_pending(prior,n));
                                assert(shape_divides(factor as int,n));
                                lemma_shape_divides_le(a_lcm(old,factor as int),n);
                            }
                        }
                        return None;
                    },
                    Some(new)=>{
                        period=new;
                        assert forall|n:int| #[trigger] lia_period_satisfies(*root,n)
                            == (shape_divides(new as int,n) && lia_period_pending(rest,n)) by {
                            lemma_positive_shape_lcm_divides(old,factor as int,n);
                            assert(lia_period_pending(prior,n)
                                == (shape_divides(factor as int,n) && lia_period_pending(rest,n)));
                        }
                    },
                }
                proof { lemma_positive_lcm_bounds(old,factor as int); }
            },
            BoolLIA::Neg(p)=>{
                proof { lemma_lia_eval_period_push(rest,&**p); }
                work.push(&**p);
            },
            BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
                proof {
                    lemma_lia_eval_period_push(rest,&**q);
                    lemma_lia_eval_period_push(rest.push(&**q),&**p);
                    assert forall|n:int| #[trigger] lia_period_pending(rest.push(&**q).push(&**p),n)
                        == lia_period_pending(prior,n) by {
                        assert(lia_period_pending(rest.push(&**q),n)
                            == (lia_period_pending(rest,n) && lia_period_satisfies(**q,n)));
                    }
                }
                work.push(&**q);
                work.push(&**p);
            },
        }
    }
    proof {
        vstd::arithmetic::div_mod::lemma_mod_self_0(period as int);
        lemma_shape_divides(period as int,period as int);
    }
    Some(period)
}

proof fn lemma_lia_period_mod_value(c:CongrIntAtom1D,p:int,x:int,y:int)
    requires
        p>0, c.modulus>0, shape_divides(lia_reduced_period(c),p), x%p==y%p,
    ensures lia_eval_bool(BoolLIA::Congr(c),x)==lia_eval_bool(BoolLIA::Congr(c),y),
{
    use vstd::arithmetic::div_mod::{lemma_mod_equivalence,lemma_fundamental_div_mod,lemma_fundamental_div_mod_converse_mod};
    let m=c.modulus as int;
    let a=c.a.view_int();
    let b=c.b.view_int();
    let r=lia_reduced_period(c);
    lemma_lia_reduced_period_divides(c);
    let k=choose|k:int| #[trigger] (r*k)==p;
    let f=choose|k:int| #[trigger] (m*k)==a*r;
    lemma_mod_equivalence(x,y,p);
    lemma_fundamental_div_mod(x-y,p);
    let q=(x-y)/p;
    assert((a*x+b)-(a*y+b)==m*(q*k*f)) by (nonlinear_arith)
        requires r*k==p,m*f==a*r,x-y==p*q;
    lemma_fundamental_div_mod_converse_mod((a*x+b)-(a*y+b),m,q*k*f,0);
    lemma_mod_equivalence(a*x+b,a*y+b,m);
}

spec fn lia_cut_pending_equal(work:Seq<&BoolLIA>,x:int,y:int) -> bool
    decreases work.len(),
{
    work.len()==0 || (lia_eval_bool(*work.last(),x)==lia_eval_bool(*work.last(),y)
        && lia_cut_pending_equal(work.drop_last(),x,y))
}

proof fn lemma_lia_cut_pending_push(work:Seq<&BoolLIA>,p:&BoolLIA)
    ensures
        lia_period_weight(work.push(p))==lia_period_weight(work)+lia_bool_cost(*p),
        forall|x:int,y:int| #[trigger] lia_cut_pending_equal(work.push(p),x,y)
            == ((lia_eval_bool(*p,x)==lia_eval_bool(*p,y)) && lia_cut_pending_equal(work,x,y)),
{
    assert(work.push(p).drop_last() =~= work);
}

spec fn lia_cut_holds_order(formula:BoolLIA,cuts:Seq<ExactInt>,period:int) -> bool {
    forall|x:int,y:int| x%period==y%period && #[trigger] crate::lia_rqc::lia_same_cut_order(cuts,x,y)
        ==> lia_eval_bool(formula,x)==lia_eval_bool(formula,y)
}

proof fn lemma_lia_cut_push_order(cuts:Seq<ExactInt>,v:ExactInt,x:int,y:int)
    requires crate::lia_rqc::lia_same_cut_order(cuts.push(v),x,y),
    ensures
        crate::lia_rqc::lia_same_cut_order(cuts,x,y),
        (x<v.view_int())==(y<v.view_int()),
        (x==v.view_int())==(y==v.view_int()),
{
    let next=cuts.push(v);
    assert(next[cuts.len() as int]==v);
    assert forall|i:int| 0<=i<cuts.len() implies {
        let c=(#[trigger] cuts[i]).view_int();
        (x<c)==(y<c) && (x==c)==(y==c)
    } by {
        assert(next[i]==cuts[i]);
    }
}

fn lia_eval_cut_value(rule:&crate::lia_rqc::LiaSplitBound) -> (out:Option<ExactInt>)
    ensures match (*rule,out) {
        (crate::lia_rqc::LiaSplitBound::Guard(_),None) => true,
        (crate::lia_rqc::LiaSplitBound::Lower(c),Some(v)) |
        (crate::lia_rqc::LiaSplitBound::Upper(c),Some(v)) |
        (crate::lia_rqc::LiaSplitBound::Exact(c),Some(v)) |
        (crate::lia_rqc::LiaSplitBound::Neq(c),Some(v)) => c==v,
        _=>false,
    },
{
    use crate::lia_rqc::LiaSplitBound;
    match rule {
        LiaSplitBound::Guard(_)=>None,
        LiaSplitBound::Lower(c) | LiaSplitBound::Upper(c) |
        LiaSplitBound::Exact(c) | LiaSplitBound::Neq(c)=>Some(c.clone_int()),
    }
}

spec fn lia_cut_work_count(work:Seq<&BoolLIA>) -> nat
    decreases work.len(),
{
    if work.len()==0 {0} else { lia_bool_cmp_count(*work.last())+lia_cut_work_count(work.drop_last()) }
}

spec fn lia_bool_cmp_count(p:BoolLIA) -> nat
    decreases p,
{
    match p {
        BoolLIA::Cmp(_) => 1,
        BoolLIA::Neg(p)=>lia_bool_cmp_count(*p),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>lia_bool_cmp_count(*p)+lia_bool_cmp_count(*q),
        _=>0,
    }
}

proof fn lemma_lia_cut_work_count_push(work:Seq<&BoolLIA>,p:&BoolLIA)
    ensures lia_cut_work_count(work.push(p))==lia_cut_work_count(work)+lia_bool_cmp_count(*p),
{
    assert(work.push(p).drop_last() =~= work);
}

#[verifier::spinoff_prover]
fn lia_eval_collect_cuts(formula:&BoolLIA, Ghost(period):Ghost<int>) -> (out:Vec<ExactInt>)
    requires 0<period, lia_period_satisfies(*formula,period),
    ensures
        lia_cut_holds_order(*formula,out@,period),
        out@.len()<=lia_bool_cmp_count(*formula),
{
    #[cfg(verus_keep_ghost)]
    use crate::lia_rqc::{LiaSplitBound, lia_same_cut_order};
    use crate::lia_rqc::lia_sign_split_bound;
    let mut values:Vec<ExactInt>=Vec::new();
    let mut work:Vec<&BoolLIA>=Vec::new();
    proof {
        lemma_lia_cut_pending_push(work@,formula);
        lemma_lia_cut_work_count_push(work@,formula);
        lemma_lia_eval_period_push(work@,formula);
    }
    work.push(formula);
    while work.len()>0
        invariant
            0<period,
            lia_period_pending(work@,period),
            values@.len()+lia_cut_work_count(work@)<=lia_bool_cmp_count(*formula),
            forall|x:int,y:int| x%period==y%period && #[trigger] lia_same_cut_order(values@,x,y)
                && lia_cut_pending_equal(work@,x,y) ==> lia_eval_bool(*formula,x)==lia_eval_bool(*formula,y),
        decreases lia_period_weight(work@),
    {
        let ghost prior=work@;
        let ghost cuts=values@;
        let node=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(node));
            lemma_lia_cut_pending_push(rest,node);
            lemma_lia_cut_work_count_push(rest,node);
            lemma_lia_eval_period_push(rest,node);
        }
        match node {
            BoolLIA::Cmp(a)=>{
                let bound=lia_sign_split_bound(&a.a,&a.b,a.op);
                let cut=lia_eval_cut_value(&bound);
                if let Some(v)=cut { values.push(v); }
                assert forall|x:int,y:int| x%period==y%period && #[trigger] lia_same_cut_order(values@,x,y)
                    && lia_cut_pending_equal(rest,x,y)
                    implies lia_eval_bool(*formula,x)==lia_eval_bool(*formula,y) by {
                    if let Some(v)=cut {
                        lemma_lia_cut_push_order(cuts,v,x,y);
                    }
                    match bound {
                        LiaSplitBound::Guard(_) => {},
                        LiaSplitBound::Lower(_) | LiaSplitBound::Upper(_) |
                        LiaSplitBound::Exact(_) | LiaSplitBound::Neq(_) => {},
                    }
                    assert(bound.holds_int_spec(x)==bound.holds_int_spec(y));
                    assert(lia_eval_bool(*node,x)==lia_eval_bool(*node,y));
                    assert(lia_cut_pending_equal(prior,x,y));
                }
            },
            BoolLIA::Congr(c)=>{
                assert forall|x:int,y:int| x%period==y%period && #[trigger] lia_same_cut_order(values@,x,y)
                    && lia_cut_pending_equal(rest,x,y)
                    implies lia_eval_bool(*formula,x)==lia_eval_bool(*formula,y) by {
                    lemma_lia_period_mod_value(*c,period,x,y);
                    assert(lia_cut_pending_equal(prior,x,y));
                }
            },
            BoolLIA::Guard(_)=>{},
            BoolLIA::Neg(p)=>{
                proof {
                    lemma_lia_cut_pending_push(rest,&**p);
                    lemma_lia_cut_work_count_push(rest,&**p);
                    lemma_lia_eval_period_push(rest,&**p);
                }
                work.push(&**p);
            },
            BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
                proof {
                    lemma_lia_cut_pending_push(rest,&**q);
                    lemma_lia_cut_pending_push(rest.push(&**q),&**p);
                    lemma_lia_cut_work_count_push(rest,&**q);
                    lemma_lia_cut_work_count_push(rest.push(&**q),&**p);
                    lemma_lia_eval_period_push(rest,&**q);
                    lemma_lia_eval_period_push(rest.push(&**q),&**p);
                    let further=rest.push(&**q).push(&**p);
                    assert forall|x:int,y:int| #[trigger] lia_cut_pending_equal(further,x,y)
                        implies lia_cut_pending_equal(prior,x,y) by {
                        assert(lia_cut_pending_equal(rest.push(&**q),x,y));
                        assert(lia_eval_bool(**q,x)==lia_eval_bool(**q,y));
                        assert(lia_eval_bool(**p,x)==lia_eval_bool(**p,y));
                    }
                }
                work.push(&**q);
                work.push(&**p);
            },
        }
    }
    values
}

fn lia_eval_some_sample(formula:&BoolLIA,points:&[ExactInt]) -> (satisfiable:bool)
    ensures satisfiable==(exists|i:int| 0<=i<points@.len()
        && #[trigger] lia_eval_bool(*formula,points@[i].view_int())),
{
    let mut i=0usize;
    while i<points.len()
        invariant
            i<=points@.len(),
            forall|j:int| 0<=j<i ==> !#[trigger] lia_eval_bool(*formula,points@[j].view_int()),
        decreases points@.len()-i,
    {
        if lia_eval_bool_checked(formula,&points[i]) {
            assert(lia_eval_bool(*formula,points@[i as int].view_int()));
            return true;
        }
        i+=1;
    }
    false
}

spec fn lia_enumeration_capacity(cuts:nat,period:int) -> bool {
    (cuts+1)*(period+1) <= usize::MAX
        && (cuts+1)*(period+1)*vstd::layout::size_of::<ExactInt>() <= isize::MAX
}

fn lia_eval_sample_size(cuts:usize, period:usize) -> (ok:bool)
    ensures ok==lia_enumeration_capacity(cuts as nat,period as int),
{
    proof { lemma_matrix_size_multiplication(cuts as int,period as int); }
    let Some(c)=cuts.checked_add(1) else {return false;};
    let Some(p)=period.checked_add(1) else {return false;};
    let Some(count)=c.checked_mul(p) else {return false;};
    let Some(bytes)=count.checked_mul(std::mem::size_of::<ExactInt>()) else {return false;};
    bytes<=isize::MAX as usize
}

#[verifier::spinoff_prover]
fn lia_eval_cut_sample(formula:&BoolLIA,period:usize)
    -> (out:Result<(bool,LiaRqcTierUsed),LiaCompileError>)
    requires 0<period<=MAX_LIA_ENUM_PERIOD, lia_period_satisfies(*formula,period as int),
    ensures
        lia_enumeration_capacity(lia_bool_cmp_count(*formula),period as int) ==> out.is_ok(),
        out.is_ok() ==> out.unwrap().0==(exists|z:int| lia_eval_bool(*formula,z)),
{
    let raw=lia_eval_collect_cuts(formula,Ghost(period as int));
    let cuts=crate::lia_rqc::sort_and_dedup_ints(&raw);
    proof {
        assert forall|x:int,y:int| #[trigger] crate::lia_rqc::lia_same_cut_order(cuts@,x,y)
            implies crate::lia_rqc::lia_same_cut_order(raw@,x,y) by {
            assert forall|i:int| 0<=i<raw@.len() implies {
                let v=(#[trigger] raw@[i]).view_int();
                (x<v)==(y<v) && (x==v)==(y==v)
            } by {
                assert(crate::lia_rqc::contains_int_elem(cuts@,raw@[i].view_int()));
                let j=choose|j:int| 0<=j<cuts@.len() && (#[trigger] cuts@[j]).view_int()==raw@[i].view_int();
                assert((x<cuts@[j].view_int())==(y<cuts@[j].view_int()));
            }
        }
        assert(lia_cut_holds_order(*formula,cuts@,period as int));
    }
    if !lia_eval_sample_size(cuts.len(),period) {
        assert(!lia_enumeration_capacity(lia_bool_cmp_count(*formula),period as int)) by (nonlinear_arith)
            requires cuts@.len()<=lia_bool_cmp_count(*formula), period>0,
                !lia_enumeration_capacity(cuts@.len(),period as int),
                vstd::layout::size_of::<ExactInt>()>=0;
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    let samples=crate::lia_rqc::build_lia_sample_points(&cuts,period);
    let satisfiable=lia_eval_some_sample(formula,&samples);
    proof {
        if satisfiable {
            let i=choose|i:int| 0<=i<samples@.len() && #[trigger] lia_eval_bool(*formula,samples@[i].view_int());
            assert(lia_eval_bool(*formula,samples@[i].view_int()));
        }
        if exists|z:int| lia_eval_bool(*formula,z) {
            let z=choose|z:int| lia_eval_bool(*formula,z);
            assert(crate::lia_rqc::lia_cut_has_sample(cuts@,samples@,period as int,z));
            let x=choose|x:int| #[trigger] crate::lia_rqc::contains_int_elem(samples@,x)
                && x%(period as int)==z%(period as int)
                && crate::lia_rqc::lia_same_cut_order(cuts@,z,x);
            assert(crate::lia_rqc::lia_same_cut_order(cuts@,z,x));
            assert(lia_eval_bool(*formula,x));
            let i=choose|i:int| 0<=i<samples@.len() && (#[trigger] samples@[i]).view_int()==x;
            assert(lia_eval_bool(*formula,samples@[i].view_int()));
            assert(satisfiable);
        }
    }
    Ok((satisfiable,LiaRqcTierUsed::CutSample {sample_count:samples.len(),period}))
}


spec fn lia_can_sample(formula:BoolLIA,budget:int) -> bool {
    0<budget<=MAX_LIA_ENUM_PERIOD && lia_period_satisfies(formula,budget)
        && lia_enumeration_capacity(lia_bool_cmp_count(formula),budget)
}

#[verifier::spinoff_prover]
fn lia_eval_bounded_sample(formula:&BoolLIA) -> (out:Result<(bool,LiaRqcTierUsed),LiaCompileError>)
    ensures
        out.is_ok() ==> out.unwrap().0==(exists|z:int| lia_eval_bool(*formula,z)),
        forall|p:int| #[trigger] lia_can_sample(*formula,p) ==> out.is_ok(),
{
    let period=match lia_eval_joint_period(formula) {
        Some(period)=>period,
        None=>{
            assert forall|p:int| #[trigger] lia_can_sample(*formula,p) implies false by {
                assert(lia_period_satisfies(*formula,p));
            }
            return Err(LiaCompileError::ModulusPeriodOverflow);
        },
    };
    proof {
        assert forall|p:int| #[trigger] lia_can_sample(*formula,p)
            implies lia_enumeration_capacity(lia_bool_cmp_count(*formula),period as int) by {
            assert(lia_period_satisfies(*formula,p));
            lemma_shape_divides_le(period as int,p);
            let c=lia_bool_cmp_count(*formula);
            let n=vstd::layout::size_of::<ExactInt>();
            assert(lia_enumeration_capacity(c,period as int)) by (nonlinear_arith)
                requires 0<period<=p, c>=0, n>=0, lia_enumeration_capacity(c,p);
        }
    }
    lia_eval_cut_sample(formula,period)
}

#[verifier::spinoff_prover]
fn lia_eval_extended_gcd(a:&ExactInt,b:&ExactInt) -> (out:(ExactInt,ExactInt,ExactInt))
    requires b.view_int()>0,
    ensures
        out.0.view_int()>0,
        out.1.view_int()*a.view_int()+out.2.view_int()*b.view_int()==out.0.view_int(),
        shape_divides(out.0.view_int(),a.view_int()),
        shape_divides(out.0.view_int(),b.view_int()),
{
    let mut r=a.abs_int();
    let mut d=b.clone_int();
    let mut s=ExactInt::one();
    let mut u=ExactInt::zero();
    let mut t=ExactInt::zero();
    let mut v=ExactInt::one();
    let ghost ax=r.view_int();
    let ghost original_divisor=b.view_int();
    while d.is_positive()
        invariant
            ax==a_abs(a.view_int()), original_divisor==b.view_int(), original_divisor>0,
            r.view_int()>=0, d.view_int()>=0,
            a_gcd(r.view_int(),d.view_int())==a_gcd(ax,original_divisor),
            s.view_int()*ax+t.view_int()*original_divisor==r.view_int(),
            u.view_int()*ax+v.view_int()*original_divisor==d.view_int(),
        decreases d.view_int(),
    {
        let (q,rem)=r.div_rem_euclid_pos(&d);
        let s_next=s.sub(&q.mul(&u));
        let t_next=t.sub(&q.mul(&v));
        proof {
            let xv=s.view_int();
            let yv=t.view_int();
            let uv=u.view_int();
            let vv=v.view_int();
            let k=q.view_int();
            let rv=r.view_int();
            let dv=d.view_int();
            let next=rem.view_int();
            let nx=s_next.view_int();
            let ny=t_next.view_int();
            assert(a_gcd(rv,dv)==a_gcd(dv,next));
            assert(nx*ax+ny*original_divisor==next) by (nonlinear_arith)
                requires xv*ax+yv*original_divisor==rv,uv*ax+vv*original_divisor==dv,dv*k+next==rv,nx==xv-k*uv,ny==yv-k*vv;
        }
        r=d;
        d=rem;
        s=u;
        u=s_next;
        t=v;
        v=t_next;
    }
    proof {
        lemma_gcd_nonnegative(ax,original_divisor);
        assert(a_gcd(r.view_int(),d.view_int())==r.view_int());
        lemma_shape_divides(r.view_int(),ax);
        lemma_shape_divides(r.view_int(),original_divisor);
        if a.view_int()<0 {
            let k=choose|k:int| #[trigger] (r.view_int()*k)==ax;
            assert(r.view_int()*(-k)==a.view_int()) by (nonlinear_arith)
                requires r.view_int()*k==ax, ax== -a.view_int();
        }
    }
    let signed=if a.is_negative() {s.neg()} else {s};
    assert(signed.view_int()*a.view_int()+t.view_int()*original_divisor==r.view_int()) by (nonlinear_arith)
        requires s.view_int()*ax+t.view_int()*original_divisor==r.view_int(),
            (signed.view_int()==s.view_int() && ax==a.view_int())
                || (signed.view_int()== -s.view_int() && ax== -a.view_int());
    (r,signed,t)
}

#[verifier::spinoff_prover]
proof fn lemma_lia_congr_reduced(
    a:int,rhs:int,m:int,g:int,u:int,v:int,z:int,
)
    requires
        m>0,g>0, u*a+v*m==g,
        shape_divides(g,a), shape_divides(g,m), shape_divides(g,rhs),
    ensures
        m/g>0,
        (a*z-rhs)%m==0 <==> (z-u*(rhs/g))%(m/g)==0,
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_fundamental_div_mod_converse_mod};
    lemma_shape_divides(g,a);
    lemma_shape_divides(g,m);
    lemma_shape_divides(g,rhs);
    lemma_fundamental_div_mod(a,g);
    lemma_fundamental_div_mod(m,g);
    lemma_fundamental_div_mod(rhs,g);
    let am=a/g;
    let mm=m/g;
    let rm=rhs/g;
    assert(0<mm && u*am+v*mm==1) by (nonlinear_arith)
        requires m>0,g>0,a==g*am,m==g*mm,u*a+v*m==g;
    if (a*z-rhs)%m==0 {
        lemma_fundamental_div_mod(a*z-rhs,m);
        let k=(a*z-rhs)/m;
        assert(am*z-rm==mm*k) by (nonlinear_arith)
            requires g>0,a==g*am,m==g*mm,rhs==g*rm,a*z-rhs==m*k;
        assert(z-u*rm==mm*(u*k+v*z)) by (nonlinear_arith)
            requires am*z-rm==mm*k,u*am+v*mm==1;
        lemma_fundamental_div_mod_converse_mod(z-u*rm,mm,u*k+v*z,0);
    }
    if (z-u*rm)%mm==0 {
        lemma_fundamental_div_mod(z-u*rm,mm);
        let k=(z-u*rm)/mm;
        assert(am*z-rm==mm*(am*k-v*rm)) by (nonlinear_arith)
            requires z-u*rm==mm*k,u*am+v*mm==1;
        assert(a*z-rhs==m*(am*k-v*rm)) by (nonlinear_arith)
            requires a==g*am,rhs==g*rm,m==g*mm,am*z-rm==mm*(am*k-v*rm);
        lemma_fundamental_div_mod_converse_mod(a*z-rhs,m,am*k-v*rm,0);
    }
}

proof fn lemma_lia_congr_impossible(a:int,b:int,m:int,g:int,z:int)
    requires
        m>0,g>0, shape_divides(g,a),shape_divides(g,m), !shape_divides(g,b),
    ensures (a*z-b)%m!=0,
{
    if (a*z-b)%m==0 {
        lemma_shape_divides(m,a*z-b);
        let from_a=choose|k:int| #[trigger] (g*k)==a;
        let from_m=choose|k:int| #[trigger] (g*k)==m;
        let k=choose|k:int| #[trigger] (m*k)==a*z-b;
        assert(g*(from_a*z-from_m*k)==b) by (nonlinear_arith)
            requires g*from_a==a,g*from_m==m,m*k==a*z-b;
    }
}

struct LiaProgression {
    residue: ExactInt,
    step: ExactInt,
}

impl LiaProgression {
    spec fn wf(&self) -> bool {
        0<self.step.view_int() && 0<=self.residue.view_int()<self.step.view_int()
    }

    spec fn contains(&self,z:int) -> bool {
        z%self.step.view_int()==self.residue.view_int()
    }
}

#[verifier::spinoff_prover]
fn lia_eval_linear_congr_solution(a:&ExactInt,rhs:&ExactInt,m:&ExactInt) -> (out:Option<LiaProgression>)
    requires 0<m.view_int(),
    ensures match out {
        Some(p)=>p.wf() && (forall|z:int| #[trigger] p.contains(z)
            == ((a.view_int()*z-rhs.view_int())%m.view_int()==0)),
        None=>forall|z:int| (#[trigger] ((a.view_int()*z-rhs.view_int())%m.view_int()))!=0,
    },
{
    let (g,u,v)=lia_eval_extended_gcd(a,m);
    let (b,r)=rhs.div_rem_euclid_pos(&g);
    if !r.is_zero() {
        proof {
            let xv=a.view_int();
            let yv=rhs.view_int();
            let mv=m.view_int();
            let gv=g.view_int();
            lemma_shape_divides(gv,yv);
            assert forall|z:int| (#[trigger] ((xv*z-yv)%mv))!=0 by {
                lemma_lia_congr_impossible(xv,yv,mv,gv,z);
            }
        }
        return None;
    }
    let (step,remainder)=m.div_rem_euclid_pos(&g);
    proof {
        lemma_shape_divides(g.view_int(),rhs.view_int());
        lemma_shape_divides(g.view_int(),m.view_int());
        assert(remainder.view_int()==0);
        assert(step.view_int()>0) by (nonlinear_arith)
            requires m.view_int()>0,g.view_int()>0,m.view_int()==g.view_int()*step.view_int();
    }
    let raw=u.mul(&b);
    let (_,residue)=raw.div_rem_euclid_pos(&step);
    let p=LiaProgression {residue,step};
    assert forall|z:int| #[trigger] p.contains(z) == ((a.view_int()*z-rhs.view_int())%m.view_int()==0) by {
        lemma_lia_congr_reduced(a.view_int(),rhs.view_int(),m.view_int(),g.view_int(),u.view_int(),v.view_int(),z);
        vstd::arithmetic::div_mod::lemma_mod_equivalence(z,raw.view_int(),p.step.view_int());
    }
    Some(p)
}

proof fn lemma_lia_crt_progression(p:LiaProgression,z:int)
    requires p.wf(),
    ensures
        p.contains(z) ==> z==p.residue.view_int()+p.step.view_int()*(z/p.step.view_int()),
        forall|k:int| #[trigger] p.contains(p.residue.view_int()+p.step.view_int()*k),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_fundamental_div_mod_converse_mod};
    let r=p.residue.view_int();
    let m=p.step.view_int();
    lemma_fundamental_div_mod(z,m);
    assert forall|k:int| #[trigger] p.contains(r+m*k) by {
        lemma_fundamental_div_mod_converse_mod(r+m*k,m,k,r);
    }
}

#[verifier::spinoff_prover]
fn lia_eval_crt_merge(current:&LiaProgression,next:&LiaProgression) -> (out:Option<LiaProgression>)
    requires current.wf(),next.wf(),
    ensures match out {
        Some(p)=>p.wf() && (forall|z:int| #[trigger] p.contains(z) ==
            (current.contains(z) && next.contains(z))),
        None=>forall|z:int| !(#[trigger] current.contains(z) && #[trigger] next.contains(z)),
    },
{
    let delta=next.residue.sub(&current.residue);
    let Some(k)=lia_eval_linear_congr_solution(&current.step,&delta,&next.step) else {
        proof {
            assert forall|z:int| #[trigger] current.contains(z) implies !#[trigger] next.contains(z) by {
                lemma_lia_crt_progression(*current,z);
                let witness=z/current.step.view_int();
                let m=next.step.view_int();
                assert(current.step.view_int()*witness-delta.view_int()==z-next.residue.view_int());
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(next.residue.view_int(),m,0,next.residue.view_int());
                vstd::arithmetic::div_mod::lemma_mod_equivalence(z,next.residue.view_int(),m);
            }
        }
        return None;
    };
    let step=current.step.mul(&k.step);
    let raw=current.residue.add(&current.step.mul(&k.residue));
    assert(step.view_int()>0) by (nonlinear_arith)
        requires step.view_int()==current.step.view_int()*k.step.view_int(),
            current.step.view_int()>0,k.step.view_int()>0;
    let (_,residue)=raw.div_rem_euclid_pos(&step);
    let out=LiaProgression {step,residue};
    proof {
        use vstd::arithmetic::div_mod::*;
        let a=current.residue.view_int();
        let m=current.step.view_int();
        let b=next.residue.view_int();
        let n=next.step.view_int();
        let r=k.residue.view_int();
        let s=k.step.view_int();
        assert forall|z:int| #[trigger] out.contains(z) implies
            current.contains(z) && next.contains(z) by {
            lemma_mod_equivalence(z,raw.view_int(),out.step.view_int());
            let q=(z-raw.view_int())/out.step.view_int();
            lemma_fundamental_div_mod(z-raw.view_int(),out.step.view_int());
            let witness=r+s*q;
            assert(z==a+m*witness) by (nonlinear_arith)
                requires raw.view_int()==a+m*r,out.step.view_int()==m*s,
                    z-raw.view_int()==out.step.view_int()*q,witness==r+s*q;
            lemma_lia_crt_progression(*current,z);
            lemma_lia_crt_progression(k,witness);
            assert(current.contains(z) && k.contains(witness));
            assert((z-b)%n==0);
            lemma_mod_equivalence(z,b,n);
            lemma_fundamental_div_mod_converse_mod(b,n,0,b);
        }
        assert forall|z:int| current.contains(z) && next.contains(z) implies #[trigger] out.contains(z) by {
            lemma_lia_crt_progression(*current,z);
            let witness=z/m;
            lemma_fundamental_div_mod_converse_mod(b,n,0,b);
            lemma_mod_equivalence(z,b,n);
            assert((m*witness-delta.view_int())%n==0);
            assert(k.contains(witness));
            lemma_lia_crt_progression(k,witness);
            let q=witness/s;
            assert(z-raw.view_int()==out.step.view_int()*q) by (nonlinear_arith)
                requires z==a+m*witness,witness==r+s*q,raw.view_int()==a+m*r,out.step.view_int()==m*s;
            lemma_fundamental_div_mod_converse_mod(z-raw.view_int(),out.step.view_int(),q,0);
            lemma_mod_equivalence(z,raw.view_int(),out.step.view_int());
        }
    }
    Some(out)
}

fn lia_eval_crt_atom(atom:&CongrIntAtom1D) -> (out:Option<LiaProgression>)
    requires atom.modulus>0,
    ensures match out {
        Some(p)=>p.wf() && (forall|z:int| #[trigger] p.contains(z)==lia_eval_bool(BoolLIA::Congr(*atom),z)),
        None=>forall|z:int| !#[trigger] lia_eval_bool(BoolLIA::Congr(*atom),z),
    },
{
    let m=ExactInt::from_usize(atom.modulus);
    let rhs=atom.rem.sub(&atom.b);
    let out=lia_eval_linear_congr_solution(&atom.a,&rhs,&m);
    proof {
        assert forall|z:int| #[trigger] lia_eval_bool(BoolLIA::Congr(*atom),z)
            == ((atom.a.view_int()*z-rhs.view_int())%m.view_int()==0) by {
            vstd::arithmetic::div_mod::lemma_mod_equivalence(atom.a.view_int()*z+atom.b.view_int(),
                atom.rem.view_int(),m.view_int());
        }
    }
    out
}

spec fn lia_crt_prefix(congrs:Seq<CongrIntAtom1D>,n:int,z:int) -> bool {
    forall|i:int| 0<=i<n ==> #[trigger] lia_eval_bool(BoolLIA::Congr(congrs[i]),z)
}

#[verifier::spinoff_prover]
fn lia_eval_crt_system(congrs:&[CongrIntAtom1D]) -> (out:Option<LiaProgression>)
    ensures match out {
        Some(p)=>p.wf() && (forall|z:int| #[trigger] p.contains(z)
            == lia_crt_prefix(congrs@,congrs@.len() as int,z)),
        None=>forall|z:int| !#[trigger] lia_crt_prefix(congrs@,congrs@.len() as int,z),
    },
{
    let mut current=LiaProgression {residue:ExactInt::zero(),step:ExactInt::one()};
    assert forall|z:int| #[trigger] current.contains(z)==lia_crt_prefix(congrs@,0,z) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(z,1,z,0);
    }
    let mut i=0usize;
    while i<congrs.len()
        invariant
            i<=congrs@.len(), current.wf(),
            forall|z:int| #[trigger] current.contains(z)==lia_crt_prefix(congrs@,i as int,z),
        decreases congrs@.len()-i,
    {
        let c=&congrs[i];
        let ghost prior=current;
        let next=if c.modulus==0 {None} else { lia_eval_crt_atom(c) };
        let merged=if let Some(ref next)=next {lia_eval_crt_merge(&current,next)} else {None};
        let Some(p)=merged else {
            assert forall|z:int| !#[trigger] lia_crt_prefix(congrs@,congrs@.len() as int,z) by {
                if lia_crt_prefix(congrs@,congrs@.len() as int,z) {
                    assert(lia_eval_bool(BoolLIA::Congr(*c),z));
                    assert forall|j:int| 0<=j<i implies #[trigger] lia_eval_bool(BoolLIA::Congr(congrs@[j]),z) by {}
                    assert(prior.contains(z));
                    assert(next.unwrap().contains(z));
                }
            }
            return None;
        };
        proof {
            assert forall|z:int| #[trigger] p.contains(z)==lia_crt_prefix(congrs@,i as int+1,z) by {
                let b=next.unwrap();
                assert(p.contains(z)==(prior.contains(z) && b.contains(z)));
                assert(b.contains(z)==lia_eval_bool(BoolLIA::Congr(*c),z));
                if p.contains(z) {
                    assert forall|j:int| 0<=j<i as int+1 implies #[trigger] lia_eval_bool(BoolLIA::Congr(congrs@[j]),z) by {
                        if j==i { assert(congrs@[j]==*c); }
                    }
                }
                if lia_crt_prefix(congrs@,i as int+1,z) {
                    assert(lia_eval_bool(BoolLIA::Congr(*c),z));
                    assert forall|j:int| 0<=j<i implies #[trigger] lia_eval_bool(BoolLIA::Congr(congrs@[j]),z) by {}
                }
            }
        }
        current=p;
        i+=1;
    }
    Some(current)
}

#[derive(Clone,Copy)]
enum LiaCrtBoundKind {
    Lower,
    Upper,
    Exclude,
}

impl LiaCrtBoundKind {
    spec fn permits(self,v:int,z:int) -> bool {
        match self {
            Self::Lower=>v<=z,
            Self::Upper=>z<=v,
            Self::Exclude=>z!=v,
        }
    }
}

fn lia_eval_crt_shift_bound(v:&ExactInt,p:&LiaProgression,kind:LiaCrtBoundKind) -> (out:Option<ExactInt>)
    requires p.wf(),
    ensures
        forall|k:int| #[trigger] kind.permits(v.view_int(),p.residue.view_int()+p.step.view_int()*k) ==
            match out {
                Some(q)=>kind.permits(q.view_int(),k),
                None=>true,
            },
{
    let b=v.sub(&p.residue);
    let ghost d=p.step.view_int();
    let out=match kind {
        LiaCrtBoundKind::Lower=>Some(crate::lia_rqc::ceil_div_pos(&b,&p.step)),
        LiaCrtBoundKind::Upper=>Some(crate::lia_rqc::floor_div_pos(&b,&p.step)),
        LiaCrtBoundKind::Exclude=>{
            let (q,r)=b.div_rem_euclid_pos(&p.step);
            if r.is_zero() {Some(q)} else {None}
        },
    };
    proof {
        assert forall|k:int| #[trigger] kind.permits(v.view_int(),p.residue.view_int()+d*k) ==
            match out { Some(q)=>kind.permits(q.view_int(),k), None=>true } by {
            match kind {
                LiaCrtBoundKind::Lower=>{
                    let q=out.unwrap().view_int();
                    if q<=k {
                        assert(d*q<=d*k) by (nonlinear_arith) requires d>0,q<=k;
                    } else {
                        assert(d*k<=d*(q-1)) by (nonlinear_arith) requires d>0,k<q;
                    }
                },
                LiaCrtBoundKind::Upper=>{
                    let q=out.unwrap().view_int();
                    if k<=q {
                        assert(d*k<=d*q) by (nonlinear_arith) requires d>0,k<=q;
                    } else {
                        assert(d*(q+1)<=d*k) by (nonlinear_arith) requires d>0,k>q;
                    }
                },
                LiaCrtBoundKind::Exclude=>{
                    use vstd::arithmetic::div_mod::*;
                    if let Some(q)=out {
                        assert((d*k==b.view_int())==(k==q.view_int())) by (nonlinear_arith)
                            requires d>0,d*q.view_int()==b.view_int();
                    } else {
                        if d*k==b.view_int() {
                            lemma_fundamental_div_mod_converse_mod(b.view_int(),d,k,0);
                        }
                    }
                },
            }
        }
    }
    out
}

spec fn lia_crt_check_bounds(bounds:Seq<ExactInt>,kind:LiaCrtBoundKind,z:int) -> bool {
    forall|i:int| 0<=i<bounds.len() ==> #[trigger] kind.permits(bounds[i].view_int(),z)
}

proof fn lemma_lia_crt_check_push(bounds:Seq<ExactInt>,v:ExactInt,kind:LiaCrtBoundKind,z:int)
    ensures lia_crt_check_bounds(bounds.push(v),kind,z)
        == (lia_crt_check_bounds(bounds,kind,z) && kind.permits(v.view_int(),z)),
{
    let set=bounds.push(v);
    assert(set[bounds.len() as int]==v);
    if lia_crt_check_bounds(set,kind,z) {
        assert forall|i:int| 0<=i<bounds.len() implies #[trigger] kind.permits(bounds[i].view_int(),z) by {
            assert(set[i]==bounds[i]);
        }
    }
    if lia_crt_check_bounds(bounds,kind,z) && kind.permits(v.view_int(),z) {
        assert forall|i:int| 0<=i<set.len() implies #[trigger] kind.permits(set[i].view_int(),z) by {
            if i<bounds.len() { assert(set[i]==bounds[i]); }
        }
    }
}

#[verifier::spinoff_prover]
fn lia_eval_crt_shift_bounds(bounds:&[ExactInt],p:&LiaProgression,kind:LiaCrtBoundKind) -> (out:Vec<ExactInt>)
    requires p.wf(),
    ensures
        forall|k:int| #[trigger] lia_crt_check_bounds(out@,kind,k) ==
            lia_crt_check_bounds(bounds@,kind,p.residue.view_int()+p.step.view_int()*k),
{
    let mut out:Vec<ExactInt>=Vec::new();
    let mut i=0usize;
    while i<bounds.len()
        invariant p.wf(),i<=bounds@.len(),
            forall|k:int| #[trigger] lia_crt_check_bounds(out@,kind,k) ==
                lia_crt_check_bounds(bounds@.take(i as int),kind,p.residue.view_int()+p.step.view_int()*k),
        decreases bounds@.len()-i,
    {
        let v=&bounds[i];
        let ghost prior=out@;
        let answer=lia_eval_crt_shift_bound(v,p,kind);
        if let Some(q)=answer {out.push(q);}
        proof {
            let from=bounds@.take(i as int);
            let to=bounds@.take(i as int+1);
            assert(to =~= from.push(*v));
            assert forall|k:int| #[trigger] lia_crt_check_bounds(out@,kind,k) ==
                lia_crt_check_bounds(to,kind,p.residue.view_int()+p.step.view_int()*k) by {
                let z=p.residue.view_int()+p.step.view_int()*k;
                lemma_lia_crt_check_push(from,*v,kind,z);
                assert(lia_crt_check_bounds(prior,kind,k)==lia_crt_check_bounds(from,kind,z));
                assert(kind.permits(v.view_int(),z) == match answer {
                    Some(q)=>kind.permits(q.view_int(),k), None=>true });
                if let Some(q)=answer {
                    lemma_lia_crt_check_push(prior,q,kind,k);
                }
            }
        }
        i+=1;
    }
    assert(bounds@.take(i as int) =~= bounds@);
    out
}

spec fn lia_crt_held(lowers:Seq<ExactInt>,uppers:Seq<ExactInt>,excluded:Seq<ExactInt>,z:int) -> bool {
    lia_crt_check_bounds(lowers,LiaCrtBoundKind::Lower,z)
        && lia_crt_check_bounds(uppers,LiaCrtBoundKind::Upper,z)
        && lia_crt_check_bounds(excluded,LiaCrtBoundKind::Exclude,z)
}

proof fn lemma_lia_crt_helly(lowers:Seq<ExactInt>,uppers:Seq<ExactInt>,excluded:Seq<ExactInt>)
    ensures crate::lia_rqc::lia_helly_spec(true,lowers,uppers,excluded)
        == (exists|k:int| #[trigger] lia_crt_held(lowers,uppers,excluded,k)),
{
    use crate::lia_rqc::{contains_int_elem,lia_helly_spec};
    if lia_helly_spec(true,lowers,uppers,excluded) {
        let k=choose|k:int| (forall|i:int| 0<=i<lowers.len() ==> (#[trigger] lowers[i]).view_int()<=k)
            && (forall|i:int| 0<=i<uppers.len() ==> k<=(#[trigger] uppers[i]).view_int())
            && !contains_int_elem(excluded,k);
        assert forall|i:int| 0<=i<excluded.len() implies
            #[trigger] LiaCrtBoundKind::Exclude.permits(excluded[i].view_int(),k) by {
            assert(excluded[i].view_int()!=k);
        }
        assert(lia_crt_held(lowers,uppers,excluded,k));
    }
    if exists|k:int| #[trigger] lia_crt_held(lowers,uppers,excluded,k) {
        let k=choose|k:int| #[trigger] lia_crt_held(lowers,uppers,excluded,k);
        if contains_int_elem(excluded,k) {
            let i=choose|i:int| 0<=i<excluded.len() && (#[trigger] excluded[i]).view_int()==k;
            assert(LiaCrtBoundKind::Exclude.permits(excluded[i].view_int(),k));
        }
        assert forall|i:int| 0<=i<lowers.len() implies (#[trigger] lowers[i]).view_int()<=k by {
            assert(LiaCrtBoundKind::Lower.permits(lowers[i].view_int(),k));
        }
        assert forall|i:int| 0<=i<uppers.len() implies k<=(#[trigger] uppers[i]).view_int() by {
            assert(LiaCrtBoundKind::Upper.permits(uppers[i].view_int(),k));
        }
        assert(lia_helly_spec(true,lowers,uppers,excluded));
    }
}

#[verifier::spinoff_prover]
fn lia_eval_crt_bounds(
    guards:bool,lowers:&[ExactInt],uppers:&[ExactInt],excluded:&[ExactInt],congrs:&[CongrIntAtom1D],
) -> (out:(bool,LiaRqcTierUsed))
    ensures out.0 == (guards && (exists|z:int| #[trigger] lia_crt_held(lowers@,uppers@,excluded@,z)
        && lia_crt_prefix(congrs@,congrs@.len() as int,z))),
{
    if !guards {
        return (false,LiaRqcTierUsed::Helly {probed_excl:false});
    }
    let Some(p)=lia_eval_crt_system(congrs) else {
        return (false,LiaRqcTierUsed::Helly {probed_excl:false});
    };
    let xl=lia_eval_crt_shift_bounds(lowers,&p,LiaCrtBoundKind::Lower);
    let xu=lia_eval_crt_shift_bounds(uppers,&p,LiaCrtBoundKind::Upper);
    let xe=lia_eval_crt_shift_bounds(excluded,&p,LiaCrtBoundKind::Exclude);
    let (answer,probed_excl)=crate::lia_rqc::lia_helly_decide_with_probe(true,&xl,&xu,&xe);
    proof {
        lemma_lia_crt_helly(xl@,xu@,xe@);
        if answer {
            let k=choose|k:int| #[trigger] lia_crt_held(xl@,xu@,xe@,k);
            let z=p.residue.view_int()+p.step.view_int()*k;
            lemma_lia_crt_progression(p,z);
            assert(p.contains(z));
            assert(lia_crt_held(lowers@,uppers@,excluded@,z));
        }
        if exists|z:int| #[trigger] lia_crt_held(lowers@,uppers@,excluded@,z)
            && lia_crt_prefix(congrs@,congrs@.len() as int,z) {
            let z=choose|z:int| #[trigger] lia_crt_held(lowers@,uppers@,excluded@,z)
                && lia_crt_prefix(congrs@,congrs@.len() as int,z);
            assert(p.contains(z));
            lemma_lia_crt_progression(p,z);
            let k=z/p.step.view_int();
            assert(lia_crt_held(xl@,xu@,xe@,k));
            assert(answer);
        }
    }
    (answer,LiaRqcTierUsed::Helly {probed_excl})
}

#[derive(Clone,Copy)]
enum LiaBoolCheck {
    Constant,
    PositiveModuli,
}

spec fn lia_bool_check(p:BoolLIA,check:LiaBoolCheck) -> bool
    decreases p,
{
    match p {
        BoolLIA::Cmp(a)=>!(check is Constant) || a.a.view_int()==0,
        BoolLIA::Congr(c)=>if check is Constant {c.a.view_int()==0} else {c.modulus>0},
        BoolLIA::Guard(_)=>true,
        BoolLIA::Neg(p)=>lia_bool_check(*p,check),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>lia_bool_check(*p,check) && lia_bool_check(*q,check),
    }
}

spec fn lia_bool_check_pending(work:Seq<&BoolLIA>,check:LiaBoolCheck) -> bool
    decreases work.len(),
{
    work.len()==0 || (lia_bool_check(*work.last(),check) && lia_bool_check_pending(work.drop_last(),check))
}

proof fn lemma_lia_bool_check_push(work:Seq<&BoolLIA>,p:&BoolLIA,check:LiaBoolCheck)
    ensures
        lia_period_weight(work.push(p))==lia_period_weight(work)+lia_bool_cost(*p),
        lia_bool_check_pending(work.push(p),check)==(lia_bool_check(*p,check) && lia_bool_check_pending(work,check)),
{
    assert(work.push(p).drop_last() =~= work);
}

fn lia_eval_check_formula(root:&BoolLIA,check:LiaBoolCheck) -> (out:bool)
    ensures out==lia_bool_check(*root,check),
{
    let mut work:Vec<&BoolLIA>=Vec::new();
    proof { lemma_lia_bool_check_push(work@,root,check); }
    work.push(root);
    while work.len()>0
        invariant lia_bool_check_pending(work@,check)==lia_bool_check(*root,check),
        decreases lia_period_weight(work@),
    {
        let ghost prior=work@;
        let p=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(p));
            lemma_lia_bool_check_push(rest,p,check);
        }
        match p {
            BoolLIA::Cmp(a)=>{
                if matches!(check,LiaBoolCheck::Constant) && !a.a.is_zero() {return false;}
            },
            BoolLIA::Congr(c)=>{
                if matches!(check,LiaBoolCheck::Constant) {
                    if !c.a.is_zero() {return false;}
                } else if c.modulus==0 {
                    return false;
                }
            },
            BoolLIA::Guard(_)=>{},
            BoolLIA::Neg(q)=>{
                proof { lemma_lia_bool_check_push(rest,&**q,check); }
                work.push(&**q);
            },
            BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
                proof {
                    lemma_lia_bool_check_push(rest,&**q,check);
                    lemma_lia_bool_check_push(rest.push(&**q),&**p,check);
                }
                work.push(&**q);
                work.push(&**p);
            },
        }
        assert(lia_bool_cost(*p)>0);
    }
    true
}

proof fn lemma_lia_zfree_truth(p:BoolLIA,z:int)
    requires lia_bool_check(p,LiaBoolCheck::Constant),
    ensures lia_eval_bool(p,z)==lia_eval_bool(p,0),
    decreases p,
{
    match p {
        BoolLIA::Cmp(a)=>{ assert(a.a.view_int()*z==0) by (nonlinear_arith) requires a.a.view_int()==0; },
        BoolLIA::Congr(c)=>{ assert(c.a.view_int()*z==0) by (nonlinear_arith) requires c.a.view_int()==0; },
        BoolLIA::Guard(_)=>{},
        BoolLIA::Neg(p)=>lemma_lia_zfree_truth(*p,z),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
            lemma_lia_zfree_truth(*p,z);
            lemma_lia_zfree_truth(*q,z);
        },
    }
}

spec fn lia_crt_admits(p:BoolLIA) -> bool
    decreases p,
{
    match p {
        BoolLIA::Cmp(_) | BoolLIA::Guard(_)=>true,
        BoolLIA::Congr(c)=>c.modulus>0,
        BoolLIA::Neg(_) | BoolLIA::Disj(_,_)=>lia_bool_check(p,LiaBoolCheck::Constant)
            && lia_bool_check(p,LiaBoolCheck::PositiveModuli),
        BoolLIA::Conj(p,q)=>lia_crt_admits(*p) && lia_crt_admits(*q),
    }
}

spec fn lia_crt_ready_work(work:Seq<&BoolLIA>) -> bool
    decreases work.len(),
{
    work.len()==0 || (lia_crt_admits(*work.last()) && lia_crt_ready_work(work.drop_last()))
}

proof fn lemma_lia_crt_work_push(work:Seq<&BoolLIA>,p:&BoolLIA)
    ensures
        lia_crt_ready_work(work.push(p))==(lia_crt_admits(*p) && lia_crt_ready_work(work)),
        lia_period_weight(work.push(p))==lia_period_weight(work)+lia_bool_cost(*p),
        forall|z:int| #[trigger] lia_conj_work_true(work.push(p),z)==
            (lia_eval_bool(*p,z) && lia_conj_work_true(work,z)),
{
    assert(work.push(p).drop_last() =~= work);
}

proof fn lemma_lia_congr_prefix_push(congrs:Seq<CongrIntAtom1D>,c:CongrIntAtom1D,z:int)
    ensures lia_crt_prefix(congrs.push(c),congrs.len() as int+1,z)
        == (lia_crt_prefix(congrs,congrs.len() as int,z) && lia_eval_bool(BoolLIA::Congr(c),z)),
{
    let next=congrs.push(c);
    assert(next[congrs.len() as int]==c);
    assert forall|i:int| 0<=i<congrs.len() implies #[trigger] next[i]==#[trigger] congrs[i] by {}
    if lia_crt_prefix(next,congrs.len() as int+1,z) {
        assert forall|i:int| 0<=i<congrs.len()
            implies #[trigger] lia_eval_bool(BoolLIA::Congr(congrs[i]),z) by {
            assert(lia_eval_bool(BoolLIA::Congr(next[i]),z));
        }
    }
    if lia_crt_prefix(congrs,congrs.len() as int,z) && lia_eval_bool(BoolLIA::Congr(c),z) {
        assert forall|i:int| 0<=i<next.len()
            implies #[trigger] lia_eval_bool(BoolLIA::Congr(next[i]),z) by {
            if i<congrs.len() {
                assert(lia_eval_bool(BoolLIA::Congr(congrs[i]),z));
            }
        }
    }
}

#[verifier::spinoff_prover]
fn lia_eval_collect_crt(root:&BoolLIA) -> (out:Option<(LiaEvalConjBounds,Vec<CongrIntAtom1D>)>)
    ensures
        out.is_some()==lia_crt_admits(*root),
        out.is_some() ==> forall|z:int| #[trigger] lia_eval_bool(*root,z)
            == (out.unwrap().0.permits(z) && lia_crt_prefix(out.unwrap().1@,out.unwrap().1@.len() as int,z)),
{
    let mut work=Vec::new();
    let mut state=LiaEvalConjBounds {guards:true,lowers:Vec::new(),uppers:Vec::new(),excluded:Vec::new()};
    let mut congrs:Vec<CongrIntAtom1D>=Vec::new();
    proof { lemma_lia_crt_work_push(work@,root); }
    work.push(root);
    while work.len()>0
        invariant
            lia_crt_ready_work(work@)==lia_crt_admits(*root),
            forall|z:int| #[trigger] lia_eval_bool(*root,z)
                ==(state.permits(z) && lia_crt_prefix(congrs@,congrs@.len() as int,z)
                    && lia_conj_work_true(work@,z)),
        decreases lia_period_weight(work@),
    {
        let ghost prior=work@;
        let node=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(node));
            lemma_lia_crt_work_push(rest,node);
        }
        use crate::lia_rqc::LiaSplitBound;
        let rule=match node {
            BoolLIA::Guard(b)=>LiaSplitBound::Guard(*b),
            BoolLIA::Cmp(a)=>crate::lia_rqc::lia_sign_split_bound(&a.a,&a.b,a.op),
            BoolLIA::Congr(c)=>{
                if c.modulus==0 {return None;}
                if c.a.is_zero() {
                    let b=lia_eval_bool_congr(c,&ExactInt::zero());
                    proof {
                        assert forall|z:int| #[trigger] lia_eval_bool(*node,z)==b by {
                            lemma_lia_zfree_truth(*node,z);
                        }
                    }
                    LiaSplitBound::Guard(b)
                } else {
                    let ghost old=congrs@;
                    let saved=CongrIntAtom1D {a:c.a.clone_int(),b:c.b.clone_int(),
                        modulus:c.modulus,rem:c.rem.clone_int()};
                    assert(saved==*c);
                    congrs.push(saved);
                    proof {
                        assert forall|z:int| #[trigger] lia_eval_bool(*root,z) ==
                            (state.permits(z) && lia_crt_prefix(congrs@,congrs@.len() as int,z)
                                && lia_conj_work_true(rest,z)) by {
                            lemma_lia_congr_prefix_push(old,*c,z);
                            assert(lia_conj_work_true(prior,z)
                                == (lia_eval_bool(*node,z) && lia_conj_work_true(rest,z)));
                        }
                    }
                    continue;
                }
            },
            BoolLIA::Conj(p,q)=>{
                proof {
                    lemma_lia_crt_work_push(rest,&**q);
                    lemma_lia_crt_work_push(rest.push(&**q),&**p);
                    assert forall|z:int| #[trigger] lia_conj_work_true(rest.push(&**q).push(&**p),z)
                        == lia_conj_work_true(prior,z) by {
                        assert(lia_conj_work_true(rest.push(&**q),z)
                            == (lia_eval_bool(**q,z) && lia_conj_work_true(rest,z)));
                    }
                }
                work.push(&**q);
                work.push(&**p);
                continue;
            },
            BoolLIA::Neg(_) | BoolLIA::Disj(_,_)=>{
                if !lia_eval_check_formula(node,LiaBoolCheck::Constant)
                    || !lia_eval_check_formula(node,LiaBoolCheck::PositiveModuli) {return None;}
                let b=lia_eval_bool_checked(node,&ExactInt::zero());
                proof {
                    assert forall|z:int| #[trigger] lia_eval_bool(*node,z)==b by { lemma_lia_zfree_truth(*node,z); }
                }
                LiaSplitBound::Guard(b)
            },
        };
        assert forall|z:int| #[trigger] rule.holds_int_spec(z)==lia_eval_bool(*node,z) by {
            match *node { BoolLIA::Cmp(_) => {}, BoolLIA::Guard(_) => {}, _=>{} }
        }
        let ghost old=state;
        state=lia_eval_conj_bound(state,rule);
        proof {
            assert forall|z:int| #[trigger] lia_eval_bool(*root,z) ==
                (state.permits(z) && lia_crt_prefix(congrs@,congrs@.len() as int,z) && lia_conj_work_true(rest,z)) by {
                assert(lia_eval_bool(*root,z)
                    == (old.permits(z) && lia_crt_prefix(congrs@,congrs@.len() as int,z) && lia_conj_work_true(prior,z)));
                assert(state.permits(z) == (old.permits(z) && rule.holds_int_spec(z)));
            }
        }
    }
    Some((state,congrs))
}

#[verifier::spinoff_prover]
fn lia_eval_tiered_one(formula:&BoolLIA) -> (out:Result<(bool,LiaRqcTierUsed),LiaCompileError>)
    ensures
        out.is_ok() ==> out.unwrap().0==(exists|z:int| lia_eval_bool(*formula,z)),
        !lia_bool_check(*formula,LiaBoolCheck::PositiveModuli) ==> out==Err(LiaCompileError::InvalidModulus),
        lia_crt_admits(*formula) ==> out.is_ok(),
        forall|p:int| #[trigger] lia_can_sample(*formula,p) ==> out.is_ok(),
{
    if let Some(answer)=lia_eval_decide_helly(formula) {
        proof { lemma_lia_helly_moduli(*formula); }
        return Ok(answer);
    }
    if !lia_eval_check_formula(formula,LiaBoolCheck::PositiveModuli) {
        proof {
            lemma_lia_crt_moduli(*formula);
            assert forall|p:int| #[trigger] lia_can_sample(*formula,p) implies false by {
                lemma_lia_period_has_moduli(*formula,p);
            }
        }
        return Err(LiaCompileError::InvalidModulus);
    }
    let conjunction=lia_eval_collect_crt(formula);
    let sampled=lia_eval_bounded_sample(formula);
    if sampled.is_ok() { return sampled; }
    let Some((bounds,congrs))=conjunction else {return sampled;};
    let answer=lia_eval_crt_bounds(bounds.guards,&bounds.lowers,&bounds.uppers,&bounds.excluded,&congrs);
    proof {
        assert forall|z:int| #[trigger] bounds.permits(z)
            == (bounds.guards && lia_crt_held(bounds.lowers@,bounds.uppers@,bounds.excluded@,z)) by {
            lemma_lia_crt_same_bound_model(bounds.lowers@,bounds.uppers@,bounds.excluded@,z);
        }
        if answer.0 {
            let z=choose|z:int| #[trigger] lia_crt_held(bounds.lowers@,bounds.uppers@,bounds.excluded@,z)
                && lia_crt_prefix(congrs@,congrs@.len() as int,z);
            assert(bounds.permits(z));
            assert(lia_eval_bool(*formula,z));
        }
        if exists|z:int| lia_eval_bool(*formula,z) {
            let z=choose|z:int| lia_eval_bool(*formula,z);
            assert(bounds.permits(z));
            assert(lia_crt_held(bounds.lowers@,bounds.uppers@,bounds.excluded@,z));
        }
    }
    Ok(answer)
}

proof fn lemma_lia_helly_moduli(p:BoolLIA)
    requires lia_conj_admissible(p),
    ensures lia_bool_check(p,LiaBoolCheck::PositiveModuli),
    decreases p,
{
    if let BoolLIA::Conj(a,b)=p {
        lemma_lia_helly_moduli(*a);
        lemma_lia_helly_moduli(*b);
    }
}

proof fn lemma_lia_crt_moduli(p:BoolLIA)
    ensures lia_crt_admits(p) ==> lia_bool_check(p,LiaBoolCheck::PositiveModuli),
    decreases p,
{
    if let BoolLIA::Conj(a,b)=p {
        lemma_lia_crt_moduli(*a);
        lemma_lia_crt_moduli(*b);
    }
}

proof fn lemma_lia_crt_same_bound_model(lowers:Seq<ExactInt>,uppers:Seq<ExactInt>,excluded:Seq<ExactInt>,z:int)
    ensures lia_crt_held(lowers,uppers,excluded,z)==(lia_lower_bounds(lowers,z)
        && lia_upper_bounds(uppers,z) && !crate::lia_rqc::contains_int_elem(excluded,z)),
{
    if lia_crt_held(lowers,uppers,excluded,z) {
        assert forall|i:int| 0<=i<lowers.len() implies (#[trigger] lowers[i]).view_int()<=z by {
            assert(LiaCrtBoundKind::Lower.permits(lowers[i].view_int(),z));
        }
        assert forall|i:int| 0<=i<uppers.len() implies z<=(#[trigger] uppers[i]).view_int() by {
            assert(LiaCrtBoundKind::Upper.permits(uppers[i].view_int(),z));
        }
        if crate::lia_rqc::contains_int_elem(excluded,z) {
            let i=choose|i:int| 0<=i<excluded.len() && (#[trigger] excluded[i]).view_int()==z;
            assert(LiaCrtBoundKind::Exclude.permits(excluded[i].view_int(),z));
        }
    } else if lia_lower_bounds(lowers,z) && lia_upper_bounds(uppers,z)
        && !crate::lia_rqc::contains_int_elem(excluded,z) {
        assert forall|i:int| 0<=i<lowers.len() implies #[trigger] LiaCrtBoundKind::Lower.permits(lowers[i].view_int(),z) by {
            assert(lowers[i].view_int()<=z);
        }
        assert forall|i:int| 0<=i<uppers.len() implies #[trigger] LiaCrtBoundKind::Upper.permits(uppers[i].view_int(),z) by {
            assert(z<=uppers[i].view_int());
        }
        assert forall|i:int| 0<=i<excluded.len() implies #[trigger] LiaCrtBoundKind::Exclude.permits(excluded[i].view_int(),z) by {
            assert(excluded[i].view_int()!=z);
        }
    }
}

proof fn lemma_lia_period_weaken(p:BoolLIA,base:int,next:int)
    requires lia_period_satisfies(p,base), shape_divides(base,next),
    ensures lia_period_satisfies(p,next),
    decreases p,
{
    match p {
        BoolLIA::Congr(c)=>lemma_shape_divides_trans(lia_reduced_period(c),base,next),
        BoolLIA::Neg(p)=>lemma_lia_period_weaken(*p,base,next),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
            lemma_lia_period_weaken(*p,base,next);
            lemma_lia_period_weaken(*q,base,next);
        },
        _=>{},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_param_stats(p:BoolLIA,m:ParametricLiaMatrix,env:Seq<int>)
    requires lia_bool_view(p)==lia_param_matrix_model(m,env),
    ensures
        lia_bool_cmp_count(p)==matrix_stats(m).2,
        matrix_stats(m).0 ==> matrix_stats(m).3>0
            && lia_bool_check(p,LiaBoolCheck::PositiveModuli)
            && lia_period_satisfies(p,matrix_stats(m).3),
        matrix_stats(m).0 && matrix_stats(m).1 ==> lia_crt_admits(p),
    decreases p,
{
    match (p,m) {
        (BoolLIA::Cmp(_),ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp {..}))=>{},
        (BoolLIA::Congr(c),ParametricLiaMatrix::Atom(ParametricLiaAtom::Congr {modulus,..}))=>{
            assert(c.modulus==modulus);
            if modulus>0 { lemma_lia_reduced_period_divides(c); }
        },
        (BoolLIA::Neg(p),ParametricLiaMatrix::Neg(q))=>{
            lemma_lia_param_stats(*p,*q,env);
        },
        (BoolLIA::Conj(a,b),ParametricLiaMatrix::Conj(p,q)) |
        (BoolLIA::Disj(a,b),ParametricLiaMatrix::Disj(p,q))=>{
            lemma_lia_param_stats(*a,*p,env);
            lemma_lia_param_stats(*b,*q,env);
            if matrix_stats(m).0 {
                let pa=matrix_stats(*p).3;
                let pb=matrix_stats(*q).3;
                let all=matrix_stats(m).3;
                lemma_positive_shape_lcm_divides(pa,pb,all);
                lemma_lia_period_weaken(*a,pa,all);
                lemma_lia_period_weaken(*b,pb,all);
            }
        },
        _=>assert(false),
    }
}

#[verifier::spinoff_prover]
fn lia_eval_parametric_decision(matrix:&ParametricLiaMatrix,env:&[ExactInt])
    -> (out:Result<bool,LiaCompileError>)
    ensures
        matrix_fits(*matrix) && presburger_parametric_env_len(0,*matrix)<=env@.len() ==> out.is_ok(),
        out.is_ok() ==> {
            let model=env@.map_values(|v:ExactInt| v.view_int());
            out.unwrap()==(exists|z:int| #[trigger] presburger_eval_param(*matrix,model,z))
        },
{
    let Some(p)=lia_eval_param_matrix(matrix,env) else {return Err(LiaCompileError::MalformedInterval);};
    let ghost model=env@.map_values(|v:ExactInt| v.view_int());
    proof {
        lemma_lia_param_stats(p,*matrix,model);
        assert forall|z:int| #[trigger] lia_eval_bool(p,z)==presburger_eval_param(*matrix,model,z) by {
            lemma_lia_param_eval(*matrix,model,z);
        }
    }
    let ans=lia_eval_tiered_one(&p);
    proof {
        if matrix_fits(*matrix) {
            let stats=matrix_stats(*matrix);
            if !stats.1 {
                assert(lia_can_sample(p,stats.3));
            }
        }
        if let Ok((ok,_))=ans {
            if ok {
                let z=choose|z:int| lia_eval_bool(p,z);
                assert(presburger_eval_param(*matrix,model,z));
            }
            if exists|z:int| #[trigger] presburger_eval_param(*matrix,model,z) {
                let z=choose|z:int| #[trigger] presburger_eval_param(*matrix,model,z);
                assert(lia_eval_bool(p,z));
            }
        }
    }
    match ans {Ok((value,_))=>Ok(value),Err(error)=>Err(error)}
}


proof fn lemma_lia_period_has_moduli(p:BoolLIA,budget:int)
    requires lia_period_satisfies(p,budget),
    ensures lia_bool_check(p,LiaBoolCheck::PositiveModuli),
    decreases p,
{
    match p {
        BoolLIA::Neg(p)=>lemma_lia_period_has_moduli(*p,budget),
        BoolLIA::Conj(p,q) | BoolLIA::Disj(p,q)=>{
            lemma_lia_period_has_moduli(*p,budget);
            lemma_lia_period_has_moduli(*q,budget);
        },
        _=>{},
    }
}

fn prepare_lia_plan_eval(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> (prepared: Result<(IntIndexedTrace, usize), LiaEvalError>)
    ensures
        match prepared {
            Ok((window, local)) => {
                let lo = anchor as int - local as int;
                let hi = lo + window.ts_spec().len() as int;
                plan.wf()
                    && trace.wf_spec()
                    && anchor < trace.ts_spec().len()
                    && env@.len() >= lia_query_min_env_spec(plan.body_spec())
                    && window.wf_spec()
                    && local < window.ts_spec().len()
                    && window_bounds(trace.ts_spec(), anchor as int, plan.past_spec(), plan.future_spec(), lo, hi)
                    && window.ts_spec() =~= trace.ts_spec().subrange(lo, hi)
                    && window.snapshots_spec() =~= trace.snapshots_spec().subrange(lo, hi)
                    && window.base_idx_spec() as int == trace.base_idx_spec() as int + lo
            },
            Err(LiaEvalError::MalformedTrace) =>
                !trace.wf_spec() || anchor >= trace.ts_spec().len(),
            Err(LiaEvalError::MalformedEnv) =>
                trace.wf_spec() && anchor < trace.ts_spec().len()
                    && plan.wf() && env@.len() < lia_query_min_env_spec(plan.body_spec()),
            Err(LiaEvalError::InvalidPlan) =>
                trace.wf_spec() && anchor < trace.ts_spec().len() && !plan.wf(),
            Err(LiaEvalError::Compile(_)) => false,
        },
{
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(LiaEvalError::MalformedTrace);
    }
    if !lia_plan_wf_check(plan) {
        return Err(LiaEvalError::InvalidPlan);
    }
    if !lia_arity_fits(&plan.body, env.len()) {
        return Err(LiaEvalError::MalformedEnv);
    }
    Ok(trace.slice_trace(anchor, &plan.past, &plan.future))
}

spec fn same_lia_expr_shape(a: ConstIntAffineExpr, b: ConstIntAffineExpr) -> bool
    decreases a,
{
    match (a, b) {
        (ConstIntAffineExpr::Const(x), ConstIntAffineExpr::Const(y)) => x.view_int() == y.view_int(),
        (ConstIntAffineExpr::Var(x), ConstIntAffineExpr::Var(y)) => x == y,
        (ConstIntAffineExpr::Add(l, r), ConstIntAffineExpr::Add(p, q))
        | (ConstIntAffineExpr::Sub(l, r), ConstIntAffineExpr::Sub(p, q)) =>
            same_lia_expr_shape(*l,*p) && same_lia_expr_shape(*r,*q),
        (ConstIntAffineExpr::Smul(x,p), ConstIntAffineExpr::Smul(y,q)) =>
            x.view_int() == y.view_int() && same_lia_expr_shape(*p,*q),
        _ => false,
    }
}

proof fn lemma_same_lia_expr_semantics(a: ConstIntAffineExpr, b: ConstIntAffineExpr, d: nat, env: Seq<int>)
    requires same_lia_expr_shape(a,b),
    ensures
        presburger_eval_affine(a,env) == presburger_eval_affine(b,env),
        presburger_affine_env_len(d,a) == presburger_affine_env_len(d,b),
    decreases a,
{
    match (a,b) {
        (ConstIntAffineExpr::Add(l,r), ConstIntAffineExpr::Add(p,q))
        | (ConstIntAffineExpr::Sub(l,r), ConstIntAffineExpr::Sub(p,q)) => {
            lemma_same_lia_expr_semantics(*l,*p,d,env);
            lemma_same_lia_expr_semantics(*r,*q,d,env);
        },
        (ConstIntAffineExpr::Smul(_,p), ConstIntAffineExpr::Smul(_,q)) =>
            lemma_same_lia_expr_semantics(*p,*q,d,env),
        _ => {},
    }
}

#[cfg(verus_keep_ghost)]
type LiaExprPair<'a> = (&'a ConstIntAffineExpr, &'a ConstIntAffineExpr);

spec fn pending_lia_same(work: Seq<LiaExprPair>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (same_lia_expr_shape(*work.last().0, *work.last().1)
        && pending_lia_same(work.drop_last()))
}

spec fn pending_lia_same_work(work: Seq<LiaExprPair>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_arity_expr_weight(*work.last().0) + pending_lia_same_work(work.drop_last()) }
}

proof fn lemma_lia_same_push(work: Seq<LiaExprPair>, pair: LiaExprPair)
    ensures
        pending_lia_same(work.push(pair)) ==
            (same_lia_expr_shape(*pair.0,*pair.1) && pending_lia_same(work)),
        pending_lia_same_work(work.push(pair)) == lia_arity_expr_weight(*pair.0) + pending_lia_same_work(work),
{
    assert(work.push(pair).drop_last() =~= work);
}

fn same_lia_expr(a: &ConstIntAffineExpr, b: &ConstIntAffineExpr) -> (yes: bool)
    ensures yes == same_lia_expr_shape(*a,*b),
{
    let mut work = Vec::new();
    proof { lemma_lia_same_push(Seq::empty(), (a,b)); }
    work.push((a,b));
    while work.len() > 0
        invariant pending_lia_same(work@) == same_lia_expr_shape(*a,*b),
        decreases pending_lia_same_work(work@),
    {
        let ghost prior = work@;
        let (x,y) = work.pop().unwrap();
        assert(prior =~= work@.push((x,y)));
        proof { lemma_lia_same_push(work@, (x,y)); }
        match (x,y) {
            (ConstIntAffineExpr::Const(u), ConstIntAffineExpr::Const(v)) =>
                if !u.eq_int(v) { return false; },
            (ConstIntAffineExpr::Var(u), ConstIntAffineExpr::Var(v)) =>
                if *u != *v { return false; },
            (ConstIntAffineExpr::Add(l,r), ConstIntAffineExpr::Add(p,q))
            | (ConstIntAffineExpr::Sub(l,r), ConstIntAffineExpr::Sub(p,q)) => {
                let left = (&**l,&**p);
                let right = (&**r,&**q);
                proof {
                    lemma_lia_same_push(work@, right);
                    lemma_lia_same_push(work@.push(right), left);
                }
                work.push(right);
                work.push(left);
            },
            (ConstIntAffineExpr::Smul(u,p), ConstIntAffineExpr::Smul(v,q)) => {
                if !u.eq_int(v) { return false; }
                let pair = (&**p,&**q);
                proof { lemma_lia_same_push(work@, pair); }
                work.push(pair);
            },
            _ => return false,
        }
    }
    true
}

proof fn lemma_lia_eq_from_bounds(
    lhs: ConstIntAffineExpr, rhs: ConstIntAffineExpr,
    lhs2: ConstIntAffineExpr, rhs2: ConstIntAffineExpr, op: CmpOp, op2: CmpOp,
)
    requires
        same_lia_expr_shape(lhs,lhs2), same_lia_expr_shape(rhs,rhs2),
        (op == CmpOp::Ge && op2 == CmpOp::Le) || (op == CmpOp::Le && op2 == CmpOp::Ge),
    ensures
        forall|env: Seq<int>| #[trigger] cmp_eval_int_spec(CmpOp::Eq,
            presburger_eval_affine(lhs,env), presburger_eval_affine(rhs,env))
            == (cmp_eval_int_spec(op,presburger_eval_affine(lhs,env),presburger_eval_affine(rhs,env))
                && cmp_eval_int_spec(op2,presburger_eval_affine(lhs2,env),presburger_eval_affine(rhs2,env))),
        forall|d: nat| #[trigger] presburger_affine_env_len(d,lhs) == presburger_affine_env_len(d,lhs2),
        forall|d: nat| #[trigger] presburger_affine_env_len(d,rhs) == presburger_affine_env_len(d,rhs2),
{
    assert forall|env: Seq<int>| #[trigger] cmp_eval_int_spec(CmpOp::Eq,
        presburger_eval_affine(lhs,env), presburger_eval_affine(rhs,env))
        == (cmp_eval_int_spec(op,presburger_eval_affine(lhs,env),presburger_eval_affine(rhs,env))
            && cmp_eval_int_spec(op2,presburger_eval_affine(lhs2,env),presburger_eval_affine(rhs2,env))) by {
        lemma_same_lia_expr_semantics(lhs,lhs2,0,env);
        lemma_same_lia_expr_semantics(rhs,rhs2,0,env);
    }
    assert forall|d: nat| #[trigger] presburger_affine_env_len(d,lhs) == presburger_affine_env_len(d,lhs2) by {
        lemma_same_lia_expr_semantics(lhs,lhs2,d,Seq::empty());
    }
    assert forall|d: nat| #[trigger] presburger_affine_env_len(d,rhs) == presburger_affine_env_len(d,rhs2) by {
        lemma_same_lia_expr_semantics(rhs,rhs2,d,Seq::empty());
    }
}

#[verifier::spinoff_prover]
fn compile_lia_conjunction(a: LiaQueryPlan, b: LiaQueryPlan) -> (out: LiaQueryPlan)
    ensures
        forall|t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>|
            #[trigger] presburger_eval_affine_query(out,t,i,lo,hi,env) ==
                (presburger_eval_affine_query(a,t,i,lo,hi,env)
                 && presburger_eval_affine_query(b,t,i,lo,hi,env)),
        forall|d: nat| #[trigger] presburger_query_env_len(d,out) ==
            presburger_env_max(presburger_query_env_len(d,a),presburger_query_env_len(d,b)),
{
    let ghost original = a;
    let mut left = a;
    if let (
        LiaQueryPlan::Atom(ConstIntAtom::Cmp { lhs: a_lhs, rhs: a_rhs, op: a_op }),
        LiaQueryPlan::Atom(ConstIntAtom::Cmp { lhs: b_lhs, rhs: b_rhs, op: b_op }),
    ) = (&mut left, &b) {
        if matches!((*a_op, *b_op), (CmpOp::Le, CmpOp::Ge) | (CmpOp::Ge, CmpOp::Le))
            && same_lia_expr(a_lhs,b_lhs) && same_lia_expr(a_rhs,b_rhs)
        {
            proof { lemma_lia_eq_from_bounds(*a_lhs,*a_rhs,*b_lhs,*b_rhs,*a_op,*b_op); }
            *a_op = CmpOp::Eq;
            proof {
                assert forall|t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>|
                    #[trigger] presburger_eval_affine_query(left,t,i,lo,hi,env) ==
                        (presburger_eval_affine_query(original,t,i,lo,hi,env)
                         && presburger_eval_affine_query(b,t,i,lo,hi,env)) by {};
                assert forall|d: nat| #[trigger] presburger_query_env_len(d,left) ==
                    presburger_env_max(presburger_query_env_len(d,original),presburger_query_env_len(d,b)) by {};
            }
            return left;
        }
    }
    LiaQueryPlan::Conj(Box::new(left), Box::new(b))
}


spec fn lia_source_nodes(f: IntFormula) -> nat
    decreases f,
{
    match f {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => 1,
        IntFormula::Neg(p) | IntFormula::ExZ(p) | IntFormula::ExAdom(p)
        | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
        | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) => 1 + lia_source_nodes(*p),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q)
        | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) =>
            1 + lia_source_nodes(*p) + lia_source_nodes(*q),
    }
}

spec fn lia_children_ready(
    f: IntFormula, a: Option<LiaExecutableQuery>, b: Option<LiaExecutableQuery>,
) -> bool {
    match f {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
        IntFormula::Neg(p) | IntFormula::ExZ(p) | IntFormula::ExAdom(p)
        | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
        | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) =>
            lia_refines_query(*p, a),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q)
        | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) =>
            lia_refines_query(*p, a) && lia_refines_query(*q, b),
    }
}

enum LiaLowerFrame<'a> {
    Unary(&'a IntFormula),
    Left(&'a IntFormula, &'a IntFormula),
    Right(&'a IntFormula, Option<LiaExecutableQuery>),
}

spec fn lia_frame_parent(frame: LiaLowerFrame) -> IntFormula {
    match frame {
        LiaLowerFrame::Unary(parent) | LiaLowerFrame::Left(parent, _)
        | LiaLowerFrame::Right(parent, _) => *parent,
    }
}

spec fn lia_frame_matches(frame: LiaLowerFrame, focus: IntFormula) -> bool {
    let parent = lia_frame_parent(frame);
    match frame {
        LiaLowerFrame::Unary(_) => match parent {
            IntFormula::Neg(p) | IntFormula::ExZ(p) | IntFormula::ExAdom(p)
            | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
            | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) => focus == *p,
            _ => false,
        },
        LiaLowerFrame::Left(_, next) => match parent {
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) =>
                focus == *p && *next == *q,
            _ => false,
        },
        LiaLowerFrame::Right(_, compiled_left) => match parent {
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) =>
                focus == *q && lia_refines_query(*p, compiled_left),
            _ => false,
        },
    }
}

spec fn lia_lower_chain(stack: Seq<LiaLowerFrame>, focus: IntFormula, root: IntFormula) -> bool
    decreases stack.len(),
{
    &&& lia_valid_source(focus)
    &&& if stack.len() == 0 { focus == root }
        else {
            lia_frame_matches(stack.last(), focus)
                && lia_lower_chain(stack.drop_last(), lia_frame_parent(stack.last()), root)
        }
}

spec fn lia_lower_weight(stack: Seq<LiaLowerFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { lia_lower_weight(stack.drop_last()) + match stack.last() {
        LiaLowerFrame::Left(_, rhs) => 2 + 3 * lia_source_nodes(*rhs),
        _ => 1,
    } }
}

proof fn lemma_lia_lower_push(
    stack: Seq<LiaLowerFrame>, frame: LiaLowerFrame, focus: IntFormula, root: IntFormula,
)
    ensures
        lia_lower_chain(stack.push(frame), focus, root) ==
            (lia_valid_source(focus) && lia_frame_matches(frame, focus)
                && lia_lower_chain(stack, lia_frame_parent(frame), root)),
        lia_lower_weight(stack.push(frame)) == lia_lower_weight(stack) + match frame {
            LiaLowerFrame::Left(_, rhs) => 2 + 3 * lia_source_nodes(*rhs),
            _ => 1,
        },
{
    assert(stack.push(frame).drop_last() =~= stack);
    assert(stack.push(frame).last() == frame);
}

#[verifier::spinoff_prover]
fn lower_lia_program(f: &IntFormula) -> (out: Result<Option<LiaExecutableQuery>,LiaCompileError>)
    requires lia_valid_source(*f),
    ensures match out { Ok(q) => lia_refines_query(*f,q), Err(_) => true },
{
    let mut focus = f;
    let mut descending = true;
    let mut compiled = None;
    let mut stack = Vec::new();
    loop
        invariant
            lia_lower_chain(stack@, *focus, *f),
            !descending ==> lia_refines_query(*focus, compiled),
        decreases lia_lower_weight(stack@) + if descending { 3 * lia_source_nodes(*focus) } else { 0nat },
    {
        if descending {
            match focus {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                    compiled = compile_lia_node(focus, None, None)?;
                    descending = false;
                },
                IntFormula::Neg(p) | IntFormula::ExZ(p) | IntFormula::ExAdom(p)
                | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
                | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) => {
                    let frame = LiaLowerFrame::Unary(focus);
                    proof { lemma_lia_lower_push(stack@, frame, **p, *f); }
                    stack.push(frame);
                    focus = p;
                },
                IntFormula::Conj(p, q) | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) => {
                    let frame = LiaLowerFrame::Left(focus, &**q);
                    proof { lemma_lia_lower_push(stack@, frame, **p, *f); }
                    stack.push(frame);
                    focus = p;
                },
            }
        } else if stack.len() == 0 {
            return Ok(compiled);
        } else {
            let ghost prior = stack@;
            let frame = stack.pop().unwrap();
            assert(prior =~= stack@.push(frame));
            proof { lemma_lia_lower_push(stack@, frame, *focus, *f); }
            match frame {
                LiaLowerFrame::Unary(parent) => {
                    compiled = compile_lia_node(parent, compiled, None)?;
                    focus = parent;
                },
                LiaLowerFrame::Left(parent, right) => {
                    let frame = LiaLowerFrame::Right(parent, compiled);
                    proof { lemma_lia_lower_push(stack@, frame, *right, *f); }
                    stack.push(frame);
                    focus = right;
                    compiled = None;
                    descending = true;
                },
                LiaLowerFrame::Right(parent, left) => {
                    compiled = compile_lia_node(parent, left, compiled)?;
                    focus = parent;
                },
            }
        }
    }
}

spec fn lia_valid_source(f: IntFormula) -> bool {
    crate::lia_rqc_philly::int_formula_intervals_wf_spec(f)
        && crate::lia_rqc_philly::int_formula_moduli_valid_spec(f)
}

spec fn lia_agrees(f: IntFormula, q: LiaExecutableQuery) -> bool {
    forall|t: IntIndexedTrace, i: int, lo: int, hi: int, e: Seq<int>|
        #[trigger] presburger_eval_executable_query(q,t,i,lo,hi,e)
            == #[trigger] presburger_eval_formula(f,t,i,lo,hi,e)
}

spec fn lia_refines_query(f: IntFormula, out: Option<LiaExecutableQuery>) -> bool {
    match out { None => true, Some(q) => lia_agrees(f,q) }
}

proof fn lemma_lia_affine_context(f: IntFormula, v: LiaQueryPlan,
    t: IntIndexedTrace, i: int, lo: int, hi: int, e: Seq<int>)
    requires lia_agrees(f,LiaExecutableQuery::Affine(v)),
    ensures
        forall|j: int| #[trigger] presburger_int_range(j,lo,hi) ==>
            presburger_eval_affine_query(v,t,j,lo,hi,e) == presburger_eval_formula(f,t,j,lo,hi,e),
        forall|a: int| #![trigger Seq::<int>::empty().push(a)]
            presburger_eval_affine_query(v,t,i,lo,hi,seq![a]+e) ==
                presburger_eval_formula(f,t,i,lo,hi,seq![a]+e),
{
    assert forall|j: int| #[trigger] presburger_int_range(j,lo,hi) implies
        presburger_eval_affine_query(v,t,j,lo,hi,e) == presburger_eval_formula(f,t,j,lo,hi,e) by {
        assert(presburger_eval_executable_query(LiaExecutableQuery::Affine(v),t,j,lo,hi,e) ==
            presburger_eval_formula(f,t,j,lo,hi,e));
    }
    assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
        presburger_eval_affine_query(v,t,i,lo,hi,seq![a]+e) ==
            presburger_eval_formula(f,t,i,lo,hi,seq![a]+e) by {
        assert(presburger_eval_executable_query(LiaExecutableQuery::Affine(v),t,i,lo,hi,seq![a]+e) ==
            presburger_eval_formula(f,t,i,lo,hi,seq![a]+e));
    }
}

proof fn lemma_lia_context(f: IntFormula, q: LiaExecutableQuery,
    t: IntIndexedTrace, i: int, lo: int, hi: int, e: Seq<int>)
    requires lia_agrees(f,q),
    ensures
        presburger_eval_executable_query(q,t,i,lo,hi,e) == presburger_eval_formula(f,t,i,lo,hi,e),
        presburger_eval_executable_query(q,t,i-1,lo,hi,e) == presburger_eval_formula(f,t,i-1,lo,hi,e),
        presburger_eval_executable_query(q,t,i+1,lo,hi,e) == presburger_eval_formula(f,t,i+1,lo,hi,e),
        forall|j: int| #[trigger] presburger_int_range(j,lo,hi) ==>
            presburger_eval_executable_query(q,t,j,lo,hi,e) == presburger_eval_formula(f,t,j,lo,hi,e),
        forall|a: int| #![trigger Seq::<int>::empty().push(a)]
            presburger_eval_executable_query(q,t,i,lo,hi,seq![a]+e) ==
                presburger_eval_formula(f,t,i,lo,hi,seq![a]+e),
        q is Affine ==> (forall|j: int| #[trigger] presburger_int_range(j,lo,hi) ==>
            presburger_eval_affine_query(q->Affine_0,t,j,lo,hi,e) == presburger_eval_formula(f,t,j,lo,hi,e)),
        q is Affine ==> (forall|a: int| #![trigger Seq::<int>::empty().push(a)]
            presburger_eval_affine_query(q->Affine_0,t,i,lo,hi,seq![a]+e) ==
                presburger_eval_formula(f,t,i,lo,hi,seq![a]+e)),
{
    assert(presburger_eval_executable_query(q,t,i,lo,hi,e) == presburger_eval_formula(f,t,i,lo,hi,e));
    assert(presburger_eval_executable_query(q,t,i-1,lo,hi,e) == presburger_eval_formula(f,t,i-1,lo,hi,e));
    assert(presburger_eval_executable_query(q,t,i+1,lo,hi,e) == presburger_eval_formula(f,t,i+1,lo,hi,e));
    assert forall|j: int| #[trigger] presburger_int_range(j,lo,hi) implies
        presburger_eval_executable_query(q,t,j,lo,hi,e) == presburger_eval_formula(f,t,j,lo,hi,e) by {}
    assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
        presburger_eval_executable_query(q,t,i,lo,hi,seq![a]+e) == presburger_eval_formula(f,t,i,lo,hi,seq![a]+e) by {}
    if let LiaExecutableQuery::Affine(v) = q {
        lemma_lia_affine_context(f,v,t,i,lo,hi,e);
    }
}

fn take_lia_affine(q: &mut LiaQueryPlan) -> (out: LiaQueryPlan)
    ensures out == *old(q), *final(q) == LiaQueryPlan::Tp(0),
{
    let mut next = LiaQueryPlan::Tp(0);
    std::mem::swap(q,&mut next);
    next
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn compile_lia_node(node: &IntFormula, a: Option<LiaExecutableQuery>, b: Option<LiaExecutableQuery>)
    -> (result: Result<Option<LiaExecutableQuery>,LiaCompileError>)
    requires lia_valid_source(*node), lia_children_ready(*node,a,b),
    ensures match result { Ok(q) => lia_refines_query(*node,q), Err(_) => true },
{
    let ghost inputs = (a,b);
    let out = match node {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
            let Some(q) = crate::lia_rqc_philly::compile_lia_leaf(node)? else {return Ok(None);};
            return Ok(Some(LiaExecutableQuery::Affine(q)));
        },
        IntFormula::ExZ(p) => {
            let mut child = a;
            if let Some(LiaExecutableQuery::Affine(u)) = &mut child {
                LiaExecutableQuery::Affine(LiaQueryPlan::Project(Box::new(take_lia_affine(u))))
            } else {
                let Some(m) = compile_lia_parametric_checked(p)? else {return Ok(None);};
                return Ok(Some(LiaExecutableQuery::Parametric(m)));
            }
        },
        IntFormula::Neg(_) => {
            let Some(mut x) = a else { return Ok(None); };
            if let LiaExecutableQuery::Affine(u) = &mut x {
                let inner = take_lia_affine(u);
                LiaExecutableQuery::Affine(LiaQueryPlan::Neg(Box::new(inner)))
            } else {
                LiaExecutableQuery::Neg(Box::new(x))
            }
        },
        IntFormula::ExAdom(_) => {
            let Some(mut x) = a else { return Ok(None); };
            if let LiaExecutableQuery::Affine(u) = &mut x {
                let inner = take_lia_affine(u);
                LiaExecutableQuery::Affine(LiaQueryPlan::Adom(Box::new(inner)))
            } else {
                LiaExecutableQuery::Adom(Box::new(x))
            }
        },
        IntFormula::Prev(iv,_) => {
            let Some(mut x) = a else { return Ok(None); };
            if let LiaExecutableQuery::Affine(u) = &mut x {
                let inner = take_lia_affine(u);
                LiaExecutableQuery::Affine(LiaQueryPlan::Prev(iv.clone_interval(),Box::new(inner)))
            } else {
                LiaExecutableQuery::Prev(iv.clone_interval(),Box::new(x))
            }
        },
        IntFormula::Once(iv,_) => {
            let Some(mut x) = a else { return Ok(None); };
            if let LiaExecutableQuery::Affine(u) = &mut x {
                let inner = take_lia_affine(u);
                LiaExecutableQuery::Affine(LiaQueryPlan::Once(iv.clone_interval(),Box::new(inner)))
            } else {
                LiaExecutableQuery::Once(iv.clone_interval(),Box::new(x))
            }
        },
        IntFormula::Next(iv,_) => {
            let Some(mut x) = a else { return Ok(None); };
            if let LiaExecutableQuery::Affine(u) = &mut x {
                let inner = take_lia_affine(u);
                LiaExecutableQuery::Affine(LiaQueryPlan::Next(iv.clone_interval(),Box::new(inner)))
            } else {
                LiaExecutableQuery::Next(iv.clone_interval(),Box::new(x))
            }
        },
        IntFormula::Eventually(iv,_) => {
            let Some(mut x) = a else { return Ok(None); };
            if let LiaExecutableQuery::Affine(u) = &mut x {
                let inner = take_lia_affine(u);
                LiaExecutableQuery::Affine(LiaQueryPlan::Eventually(iv.clone_interval(),Box::new(inner)))
            } else {
                LiaExecutableQuery::Eventually(iv.clone_interval(),Box::new(x))
            }
        },
        IntFormula::Conj(_,_) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return Ok(None); };
            if let (LiaExecutableQuery::Affine(u),LiaExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_lia_affine(u);
                let r = take_lia_affine(v);
                LiaExecutableQuery::Affine(compile_lia_conjunction(l,r))
            } else {
                LiaExecutableQuery::Conj(Box::new(x),Box::new(y))
            }
        },
        IntFormula::Disj(_,_) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return Ok(None); };
            if let (LiaExecutableQuery::Affine(u),LiaExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_lia_affine(u);
                let r = take_lia_affine(v);
                LiaExecutableQuery::Affine(LiaQueryPlan::Disj(Box::new(l),Box::new(r)))
            } else {
                LiaExecutableQuery::Disj(Box::new(x),Box::new(y))
            }
        },
        IntFormula::Since(iv,_,_) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return Ok(None); };
            if let (LiaExecutableQuery::Affine(u),LiaExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_lia_affine(u);
                let r = take_lia_affine(v);
                LiaExecutableQuery::Affine(LiaQueryPlan::Since(iv.clone_interval(),Box::new(l),Box::new(r)))
            } else {
                LiaExecutableQuery::Since(iv.clone_interval(),Box::new(x),Box::new(y))
            }
        },
        IntFormula::Until(iv,_,_) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return Ok(None); };
            if let (LiaExecutableQuery::Affine(u),LiaExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_lia_affine(u);
                let r = take_lia_affine(v);
                LiaExecutableQuery::Affine(LiaQueryPlan::Until(iv.clone_interval(),Box::new(l),Box::new(r)))
            } else {
                LiaExecutableQuery::Until(iv.clone_interval(),Box::new(x),Box::new(y))
            }
        },
    };
    proof {
        assert forall|t: IntIndexedTrace, i: int, lo: int, hi: int, e: Seq<int>|
            #[trigger] presburger_eval_executable_query(out,t,i,lo,hi,e)
                == #[trigger] presburger_eval_formula(*node,t,i,lo,hi,e) by {
            reveal_with_fuel(presburger_eval_executable_query,2);
            reveal_with_fuel(presburger_eval_affine_query,2);
            reveal_with_fuel(presburger_eval_formula,2);
            match *node {
                IntFormula::Neg(p) | IntFormula::ExZ(p) | IntFormula::ExAdom(p)
                | IntFormula::Prev(_,p) | IntFormula::Next(_,p)
                | IntFormula::Once(_,p) | IntFormula::Eventually(_,p) =>
                    lemma_lia_context(*p,inputs.0.unwrap(),t,i,lo,hi,e),
                IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                    lemma_lia_context(*p,inputs.0.unwrap(),t,i,lo,hi,e);
                    lemma_lia_context(*q,inputs.1.unwrap(),t,i,lo,hi,e);
                },
                _ => {},
            }
        }
    }
    Ok(Some(out))
}

/// Trace-independent Presburger CTRA compilation (`CRV.compileLIA`, `CRV.compileLIA_sound`).
#[verifier::spinoff_prover]
pub fn compile_lia(f: &IntFormula) -> (res: Result<LiaCTRAPlan, LiaCompileError>)
    ensures
        match res {
            Ok(plan) => plan.wf()
                && lia_query_min_env_spec(plan.body_spec()) == int_formula_min_env_spec(*f)
                && (forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
                    int_trace_wf_spec(t)
                        && (i as nat) < int_trace_len_spec(t)
                        && (env.len() as nat) >= int_formula_min_env_spec(*f)
                    ==> #[trigger] eval_lia_plan_spec(plan, t, i, env) == eval_lia_spec(*f, t, i, env)),
            Err(_) => true,
        },
{
    let (dm, dp, need) = crate::lia_rqc_philly::check_lia_source(f)?;
    let Some(mut body) = lower_lia_program(f)? else {
        return Err(LiaCompileError::NonAffineProduct);
    };
    if !lia_arity_fits(&body,need) {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    if need > 0 && lia_arity_fits(&body,need-1) {
        let guard = LiaExecutableQuery::Affine(LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Var(need - 1),
            rhs: ConstIntAffineExpr::Var(need - 1),
        }));
        let ghost prior = body;
        body = LiaExecutableQuery::Conj(Box::new(guard), Box::new(body));
        proof {
            reveal_with_fuel(presburger_exec_env_len,3);
            assert(lia_query_min_env_spec(guard) == need);
            assert forall|t: IntIndexedTrace, i: int, lo: int, hi: int, e: Seq<int>|
                #[trigger] presburger_eval_executable_query(body,t,i,lo,hi,e)
                    == #[trigger] presburger_eval_formula(*f,t,i,lo,hi,e) by {
                reveal_with_fuel(presburger_eval_executable_query,3);
                assert(presburger_eval_executable_query(prior,t,i,lo,hi,e) ==
                    presburger_eval_formula(*f,t,i,lo,hi,e));
            }
        }
    }
    if !lia_query_is_wf(&body) {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    let plan = build_lia_ctra(body,dm,dp);
    proof {
        assert(plan.wf());
        assert(lia_query_min_env_spec(body) == int_formula_min_env_spec(*f));
        assert forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
            int_trace_wf_spec(t) && (i as nat) < int_trace_len_spec(t)
            && (env.len() as nat) >= int_formula_min_env_spec(*f)
            implies #[trigger] eval_lia_plan_spec(plan,t,i,env) == eval_lia_spec(*f,t,i,env) by {
            let ts = t.ts_spec();
            let a = i as int;
            let e = env.map_values(|v: ExactInt| v.view_int());
            crate::locality::lemma_window_exists(ts,a,dm,dp);
            assert forall|lo: int, hi: int| #[trigger] window_bounds(ts,a,dm,dp,lo,hi)
                implies presburger_eval_executable_query(body,t,a,lo,hi,e) == eval_lia_spec(*f,t,i,env) by {
                crate::locality::lemma_int_formula_window_local(*f,t,i,env,dm,dp,lo,hi);
                assert(presburger_eval_executable_query(body,t,a,lo,hi,e) ==
                    presburger_eval_formula(*f,t,a,lo,hi,e));
            }
            let (lo,hi) = choose|lo: int, hi: int| #[trigger] window_bounds(ts,a,dm,dp,lo,hi);
            assert(presburger_eval_executable_query(body,t,a,lo,hi,e) == eval_lia_spec(*f,t,i,env));
        }
    }
    Ok(plan)
}

spec fn lia_mixed_int_env(values:Seq<ExactInt>) -> Seq<int> {
    values.map_values(|value:ExactInt| value.view_int())
}

proof fn lemma_lia_mixed_poly_width(p:IntPoly,d:nat)
    ensures presburger_poly_env_len(d,p)<=presburger_poly_env_len(d+1,p)+1,
    decreases p,
{
    match p {
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
            lemma_lia_mixed_poly_width(*l,d);
            lemma_lia_mixed_poly_width(*r,d);
        },
        _=>{},
    }
}

proof fn lemma_lia_mixed_expr_width(p:ConstIntAffineExpr,d:nat)
    ensures presburger_affine_env_len(d,p)<=presburger_affine_env_len(d+1,p)+1,
    decreases p,
{
    match p {
        ConstIntAffineExpr::Add(l,r) | ConstIntAffineExpr::Sub(l,r) => {
            lemma_lia_mixed_expr_width(*l,d);
            lemma_lia_mixed_expr_width(*r,d);
        },
        ConstIntAffineExpr::Smul(_,p)=>lemma_lia_mixed_expr_width(*p,d),
        _=>{},
    }
}

proof fn lemma_lia_mixed_args_width(args:Seq<ConstIntAffineExpr>,d:nat)
    ensures
        args.fold_left(0nat,|a:nat,v:ConstIntAffineExpr| presburger_env_max(a,presburger_affine_env_len(d,v)))
        <=args.fold_left(0nat,|a:nat,v:ConstIntAffineExpr| presburger_env_max(a,presburger_affine_env_len(d+1,v)))+1,
    decreases args.len(),
{
    if args.len()>0 {
        lemma_lia_mixed_args_width(args.drop_last(),d);
        lemma_lia_mixed_expr_width(args.last(),d);
    }
}

proof fn lemma_lia_mixed_matrix_width(m:ParametricLiaMatrix,d:nat)
    ensures presburger_parametric_env_len(d,m)<=presburger_parametric_env_len(d+1,m)+1,
    decreases m,
{
    match m {
        ParametricLiaMatrix::Atom(a)=>{
            match a {
                ParametricLiaAtom::Cmp{slope,bound,..}|ParametricLiaAtom::Congr{slope,intercept:bound,..}=>{
                    lemma_lia_mixed_poly_width(bound,d);
                    if let Some(s)=slope { lemma_lia_mixed_poly_width(s,d); }
                },
            }
        },
        ParametricLiaMatrix::Neg(p)=>lemma_lia_mixed_matrix_width(*p,d),
        ParametricLiaMatrix::Conj(p,q)|ParametricLiaMatrix::Disj(p,q)=>{
            lemma_lia_mixed_matrix_width(*p,d);
            lemma_lia_mixed_matrix_width(*q,d);
        },
    }
}

proof fn lemma_lia_mixed_affine_width(p:LiaQueryPlan,d:nat)
    ensures presburger_query_env_len(d,p)<=presburger_query_env_len(d+1,p)+1,
    decreases p,
{
    match p {
        LiaQueryPlan::Atom(a)=>match a {
            ConstIntAtom::Cmp {lhs,rhs,..}=>{
                lemma_lia_mixed_expr_width(lhs,d);
                lemma_lia_mixed_expr_width(rhs,d);
            },
            ConstIntAtom::Congr {expr,..}=>lemma_lia_mixed_expr_width(expr,d),
        },
        LiaQueryPlan::Rel{args,..}=>lemma_lia_mixed_args_width(args@,d),
        LiaQueryPlan::Adom(q)|LiaQueryPlan::Project(q)=>lemma_lia_mixed_affine_width(*q,d+1),
        LiaQueryPlan::Neg(q)|LiaQueryPlan::Prev(_,q)|LiaQueryPlan::Next(_,q)
            |LiaQueryPlan::Once(_,q)|LiaQueryPlan::Eventually(_,q)=>lemma_lia_mixed_affine_width(*q,d),
        LiaQueryPlan::Conj(l,r)|LiaQueryPlan::Disj(l,r)|LiaQueryPlan::Since(_,l,r)|LiaQueryPlan::Until(_,l,r)=>{
            lemma_lia_mixed_affine_width(*l,d);
            lemma_lia_mixed_affine_width(*r,d);
        },
        _=>{},
    }
}

proof fn lemma_lia_mixed_exec_width(p:LiaExecutableQuery,d:nat)
    ensures presburger_exec_env_len(d,p)<=presburger_exec_env_len(d+1,p)+1,
    decreases p,
{
    match p {
        LiaExecutableQuery::Affine(q)=>lemma_lia_mixed_affine_width(q,d),
        LiaExecutableQuery::Parametric(q)=>lemma_lia_mixed_matrix_width(q,d),
        LiaExecutableQuery::Adom(q)=>lemma_lia_mixed_exec_width(*q,d+1),
        LiaExecutableQuery::Neg(q)|LiaExecutableQuery::Prev(_,q)|LiaExecutableQuery::Next(_,q)
            |LiaExecutableQuery::Once(_,q)|LiaExecutableQuery::Eventually(_,q)=>lemma_lia_mixed_exec_width(*q,d),
        LiaExecutableQuery::Conj(l,r)|LiaExecutableQuery::Disj(l,r)|LiaExecutableQuery::Since(_,l,r)|LiaExecutableQuery::Until(_,l,r)=>{
            lemma_lia_mixed_exec_width(*l,d);
            lemma_lia_mixed_exec_width(*r,d);
        },
    }
}


spec fn lia_mixed_truth(p:LiaExecutableQuery,t:IntIndexedTrace,i:int,e:Seq<int>) -> bool {
    presburger_eval_executable_query(p,t,i,0,t.ts_spec().len() as int,e)
}

// The cursor moves away from the anchor. Once a guard fails, no later
// witness can satisfy Since or Until. Unary windows have no guard.
#[derive(Clone,Copy)]
struct LiaMixedScan<'a> {
    guard: Option<&'a LiaExecutableQuery>,
    witness: &'a LiaExecutableQuery,
    past: bool,
    lo: usize,
    hi: usize,
    cursor: usize,
}

spec fn lia_mixed_scan_wf(s:LiaMixedScan,t:IntIndexedTrace) -> bool {
    &&& s.lo<=s.hi<=t.ts_spec().len()
    &&& s.cursor<t.ts_spec().len()
    &&& lia_query_wf_spec(*s.witness)
    &&& s.guard.is_some() ==> lia_query_wf_spec(*s.guard.unwrap())
}

spec fn lia_mixed_eligible(s:LiaMixedScan,j:int) -> bool {
    s.lo<=j<s.hi && (if s.past {j<=s.cursor} else {s.cursor<=j})
}

spec fn lia_mixed_guard(s:LiaMixedScan,t:IntIndexedTrace,k:int,e:Seq<int>) -> bool {
    match s.guard {Some(p)=>lia_mixed_truth(*p,t,k,e),None=>true}
}

spec fn lia_mixed_between(s:LiaMixedScan,j:int,k:int) -> bool {
    if s.past {j<k<=s.cursor} else {s.cursor<=k<j}
}

spec fn lia_mixed_path(s:LiaMixedScan,t:IntIndexedTrace,j:int,e:Seq<int>) -> bool {
    lia_mixed_eligible(s,j) && lia_mixed_truth(*s.witness,t,j,e)
        && forall|k:int| #[trigger] presburger_int_range(k,0,t.ts_spec().len() as int)
            && lia_mixed_between(s,j,k) ==> lia_mixed_guard(s,t,k,e)
}

spec fn lia_mixed_scan(s:LiaMixedScan,t:IntIndexedTrace,e:Seq<int>) -> bool {
    exists|j:int| #[trigger] lia_mixed_path(s,t,j,e)
}

spec fn lia_mixed_shift(s:LiaMixedScan) -> LiaMixedScan {
    LiaMixedScan{cursor:if s.past {(s.cursor-1) as usize} else {(s.cursor+1) as usize},..s}
}

spec fn lia_mixed_more(s:LiaMixedScan) -> bool {
    if s.past {s.lo<s.cursor} else {s.cursor+1<s.hi}
}

spec fn lia_mixed_tail(s:LiaMixedScan,t:IntIndexedTrace,e:Seq<int>) -> bool {
    lia_mixed_more(s) && lia_mixed_guard(s,t,s.cursor as int,e) && lia_mixed_scan(lia_mixed_shift(s),t,e)
}

proof fn lemma_lia_mixed_step(s:LiaMixedScan,t:IntIndexedTrace,e:Seq<int>)
    requires lia_mixed_scan_wf(s,t),
    ensures lia_mixed_scan(s,t,e)==
        ((s.lo<=s.cursor<s.hi && lia_mixed_truth(*s.witness,t,s.cursor as int,e)) || lia_mixed_tail(s,t,e)),
{
    let i=s.cursor as int;
    let n=lia_mixed_shift(s);
    let hi=t.ts_spec().len() as int;
    if lia_mixed_scan(s,t,e) {
        let j=choose|j:int| #[trigger] lia_mixed_path(s,t,j,e);
        if i!=j {
            assert(lia_mixed_more(s));
            assert(presburger_int_range(i,0,hi));
            assert(lia_mixed_guard(s,t,i,e));
            assert forall|k:int| #[trigger] presburger_int_range(k,0,hi) && lia_mixed_between(n,j,k)
                implies lia_mixed_guard(n,t,k,e) by {
                assert(lia_mixed_between(s,j,k));
            }
            assert(lia_mixed_path(n,t,j,e));
        }
    }
    if s.lo<=i<s.hi && lia_mixed_truth(*s.witness,t,i,e) { assert(lia_mixed_path(s,t,i,e)); }
    if lia_mixed_tail(s,t,e) {
        let j=choose|j:int| #[trigger] lia_mixed_path(n,t,j,e);
        assert forall|k:int| #[trigger] presburger_int_range(k,0,hi) && lia_mixed_between(s,j,k)
            implies lia_mixed_guard(s,t,k,e) by {
            if k!=i { assert(lia_mixed_between(n,j,k)); }
        }
        assert(lia_mixed_path(s,t,j,e));
    }
}

spec fn lia_mixed_window_source(f:LiaExecutableQuery,s:LiaMixedScan,iv:Interval) -> bool {
    match f {
        LiaExecutableQuery::Since(w,p,q) => s.past && w==iv && s.guard==Some(&*p) && *s.witness==*q,
        LiaExecutableQuery::Until(w,p,q) => !s.past && w==iv && s.guard==Some(&*p) && *s.witness==*q,
        LiaExecutableQuery::Once(w,q) => s.past && w==iv && s.guard.is_none() && *s.witness==*q,
        LiaExecutableQuery::Eventually(w,q) => !s.past && w==iv && s.guard.is_none() && *s.witness==*q,
        _=>false,
    }
}

spec fn lia_mixed_exact_window(s:LiaMixedScan,t:IntIndexedTrace,iv:Interval) -> bool {
    forall|j:int| 0<=j<t.ts_spec().len() ==> (s.lo<=j<s.hi)==
        #[trigger] crate::ast_macros::time_window_member(t.ts_spec(),iv,s.cursor as int,j,s.past)
}

#[verifier::spinoff_prover]
proof fn lemma_lia_mixed_window(f:LiaExecutableQuery,s:LiaMixedScan,t:IntIndexedTrace,iv:Interval,e:Seq<int>)
    requires t.wf_spec(),iv.wf(),lia_mixed_scan_wf(s,t),lia_mixed_window_source(f,s,iv),lia_mixed_exact_window(s,t,iv),
    ensures lia_mixed_truth(f,t,s.cursor as int,e)==lia_mixed_scan(s,t,e),
{
    let i=s.cursor as int;
    let ts=t.ts_spec();
    let h=ts.len() as int;
    let p=*s.witness;
    let guard=|k:int| lia_mixed_guard(s,t,k,e);
    let valid=|j:int| if s.past {j<=i && iv.contains_rat_spec(rat_sub(ts[i].view_rat(),ts[j].view_rat()))}
        else {i<=j && iv.contains_rat_spec(rat_sub(ts[j].view_rat(),ts[i].view_rat()))};
    assert forall|j:int| 0<=j<h implies (s.lo<=j<s.hi)==#[trigger] valid(j) by {
        crate::ast_macros::lemma_time_window_member_rat(ts,iv,i,j,s.past);
        assert(crate::ast_macros::time_window_member(ts,iv,i,j,s.past)==valid(j));
    }
    if lia_mixed_truth(f,t,i,e) {
        assert(exists|j:int| #![trigger ts[j]] 0<=j<h && valid(j) && presburger_eval_executable_query(p,t,j,0,h,e)
            && (forall|k:int| #[trigger] presburger_int_range(k,0,h) && lia_mixed_between(s,j,k) ==> guard(k))) by {
            match f {
                LiaExecutableQuery::Since(_,_,_)|LiaExecutableQuery::Until(_,_,_)=>{},
                LiaExecutableQuery::Once(_,_)|LiaExecutableQuery::Eventually(_,_)=>{},
                _=>assert(false),
            }
        }
        let j=choose|j:int| #![trigger ts[j]] 0<=j<h && valid(j) && presburger_eval_executable_query(p,t,j,0,h,e)
            && (forall|k:int| #[trigger] presburger_int_range(k,0,h) && lia_mixed_between(s,j,k) ==> guard(k));
        assert(lia_mixed_path(s,t,j,e));
    }
    if lia_mixed_scan(s,t,e) {
        let j=choose|j:int| #[trigger] lia_mixed_path(s,t,j,e);
        assert(valid(j));
        assert(presburger_int_range(j,0,h));
        assert(presburger_eval_executable_query(p,t,j,0,h,e));
        match f {
            LiaExecutableQuery::Since(w,l,r)=>{
                assert(*l==*s.guard.unwrap() && *r==p && s.past && w==iv);
                assert forall|k:int| #[trigger] presburger_int_range(k,0,h) && j<k<=i
                    implies presburger_eval_executable_query(*l,t,k,0,h,e) by {
                    assert(lia_mixed_between(s,j,k));
                    assert(lia_mixed_guard(s,t,k,e));
                }
                assert(presburger_eval_executable_query(f,t,i,0,h,e));
            },
            LiaExecutableQuery::Until(w,l,r)=>{
                assert(*l==*s.guard.unwrap() && *r==p && !s.past && w==iv);
                assert forall|k:int| #[trigger] presburger_int_range(k,0,h) && i<=k<j
                    implies presburger_eval_executable_query(*l,t,k,0,h,e) by {
                    assert(lia_mixed_between(s,j,k));
                    assert(lia_mixed_guard(s,t,k,e));
                }
                assert(presburger_eval_executable_query(f,t,i,0,h,e));
            },
            LiaExecutableQuery::Once(_,_)|LiaExecutableQuery::Eventually(_,_)=>{
                assert(presburger_eval_executable_query(f,t,i,0,h,e));
            },
            _=>assert(false),
        }
    }
}

spec fn lia_mixed_adom(p:LiaExecutableQuery,t:IntIndexedTrace,i:int,e:Seq<int>,values:Seq<ExactInt>,k:int) -> bool {
    exists|j:int| k<=j<values.len() && lia_mixed_truth(p,t,i,
        seq![(#[trigger] values[j]).view_int()]+e)
}

spec fn lia_mixed_domain(t:IntIndexedTrace,values:Seq<ExactInt>) -> bool {
    &&& forall|a:int| #[trigger] presburger_value_in_window(t,0,t.ts_spec().len() as int,a)==
        (exists|k:int| 0<=k<values.len() && (#[trigger] values[k]).view_int()==a)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn lia_mixed_values(t:&IntIndexedTrace) -> (values:Vec<ExactInt>)
    requires t.wf_spec(),
    ensures lia_mixed_domain(*t,values@),
{
    let values=lia_eval_trace_domain(t);
    proof {
        assert forall|a:int| #[trigger] presburger_value_in_window(*t,0,t.ts_spec().len() as int,a)==
            (exists|k:int| 0<=k<values@.len() && (#[trigger] values@[k]).view_int()==a) by {
            assert(lia_domain_has(values@,a)==presburger_value_in_window(*t,0,t.ts_spec().len() as int,a));
        }
    }
    values
}

proof fn lemma_lia_mixed_adom(p:LiaExecutableQuery,t:IntIndexedTrace,i:int,e:Seq<int>,v:Seq<ExactInt>)
    requires lia_mixed_domain(t,v),
    ensures lia_mixed_adom(p,t,i,e,v,0)==lia_mixed_truth(LiaExecutableQuery::Adom(Box::new(p)),t,i,e),
{
    let n=t.ts_spec().len() as int;
    if lia_mixed_adom(p,t,i,e,v,0) {
        let k=choose|k:int| 0<=k<v.len() && lia_mixed_truth(p,t,i,seq![(#[trigger] v[k]).view_int()]+e);
        let x=v[k].view_int();
        assert(presburger_value_in_window(t,0,n,x));
        assert(lia_mixed_truth(p,t,i,seq![x]+e));
    }
    if lia_mixed_truth(LiaExecutableQuery::Adom(Box::new(p)),t,i,e) {
        let x=choose|x:int| #![trigger Seq::<int>::empty().push(x)]
            presburger_value_in_window(t,0,n,x) && lia_mixed_truth(p,t,i,seq![x]+e);
        let k=choose|k:int| 0<=k<v.len() && (#[trigger] v[k]).view_int()==x;
        assert(lia_mixed_truth(p,t,i,seq![v[k].view_int()]+e));
    }
}

proof fn lemma_lia_mixed_adom_step(p:LiaExecutableQuery,t:IntIndexedTrace,i:int,e:Seq<int>,v:Seq<ExactInt>,k:int)
    requires 0<=k<v.len(),
    ensures lia_mixed_adom(p,t,i,e,v,k)==(lia_mixed_truth(p,t,i,seq![v[k].view_int()]+e)
        || lia_mixed_adom(p,t,i,e,v,k+1)),
{
    if lia_mixed_adom(p,t,i,e,v,k) {
        let j=choose|j:int| k<=j<v.len() && lia_mixed_truth(p,t,i,seq![(#[trigger] v[j]).view_int()]+e);
    }
    if lia_mixed_adom(p,t,i,e,v,k+1) {
        let j=choose|j:int| k+1<=j<v.len() && lia_mixed_truth(p,t,i,seq![(#[trigger] v[j]).view_int()]+e);
    }
}

enum LiaMixedGoal<'a> {
    At(&'a LiaExecutableQuery,usize),
    Domain(&'a LiaExecutableQuery,usize,Vec<ExactInt>,usize),
    Scan(LiaMixedScan<'a>),
    Tail(LiaMixedScan<'a>),
}

enum LiaMixedFrame<'a> {
    Not,
    Then(bool,LiaMixedGoal<'a>),
    Leave(LiaMixedGoal<'a>),
}

enum LiaMixedStep<'a> {
    Answer(bool),
    Next(LiaMixedGoal<'a>),
    Push(LiaMixedGoal<'a>,LiaMixedFrame<'a>),
    Bind(LiaMixedGoal<'a>,ExactInt,LiaMixedGoal<'a>),
}

spec fn lia_mixed_wf(g:LiaMixedGoal,t:IntIndexedTrace) -> bool {
    match g {
        LiaMixedGoal::At(p,i)=>i<t.ts_spec().len() && lia_query_wf_spec(*p),
        LiaMixedGoal::Domain(p,i,v,k)=>i<t.ts_spec().len() && lia_query_wf_spec(*p)
            && k<=v.len(),
        LiaMixedGoal::Scan(s)|LiaMixedGoal::Tail(s)=>lia_mixed_scan_wf(s,t),
    }
}

spec fn lia_mixed_goal_fits(g:LiaMixedGoal,width:nat) -> bool {
    match g {
        LiaMixedGoal::At(p,_)=>lia_query_min_env_spec(*p)<=width,
        LiaMixedGoal::Domain(p,_,_,_)=>presburger_exec_env_len(1,*p)<=width,
        LiaMixedGoal::Scan(s)|LiaMixedGoal::Tail(s)=>lia_query_min_env_spec(*s.witness)<=width
            && (s.guard.is_some() ==> lia_query_min_env_spec(*s.guard.unwrap())<=width),
    }
}

spec fn lia_mixed_frame_fits(f:LiaMixedFrame,width:nat) -> bool {
    match f {
        LiaMixedFrame::Not=>true,
        LiaMixedFrame::Then(_,g)=>lia_mixed_goal_fits(g,width),
        LiaMixedFrame::Leave(g)=>width>0 && lia_mixed_goal_fits(g,(width-1) as nat),
    }
}

spec fn lia_mixed_step_fits(step:LiaMixedStep,width:nat) -> bool {
    match step {
        LiaMixedStep::Answer(_)=>true,
        LiaMixedStep::Next(q)=>lia_mixed_goal_fits(q,width),
        LiaMixedStep::Push(q,f)=>lia_mixed_goal_fits(q,width) && lia_mixed_frame_fits(f,width),
        LiaMixedStep::Bind(q,_,rest)=>lia_mixed_goal_fits(q,width+1) && lia_mixed_goal_fits(rest,width),
    }
}

spec fn lia_mixed_eval(g:LiaMixedGoal,t:IntIndexedTrace,e:Seq<int>) -> bool {
    match g {
        LiaMixedGoal::At(p,i)=>lia_mixed_truth(*p,t,i as int,e),
        LiaMixedGoal::Domain(p,i,v,k)=>lia_mixed_adom(*p,t,i as int,e,v@,k as int),
        LiaMixedGoal::Scan(s)=>lia_mixed_scan(s,t,e),
        LiaMixedGoal::Tail(s)=>lia_mixed_tail(s,t,e),
    }
}

// This is a termination measure, not a running-time estimate. Each
// child can be visited at most once per index or active-domain value.
spec fn lia_mixed_mass(p:LiaExecutableQuery) -> nat
    decreases p,
{
    match p {
        LiaExecutableQuery::Neg(q)|LiaExecutableQuery::Prev(_,q)|LiaExecutableQuery::Next(_,q)=>lia_mixed_mass(*q)+3,
        LiaExecutableQuery::Conj(q,r)|LiaExecutableQuery::Disj(q,r)=>lia_mixed_mass(*q)+lia_mixed_mass(*r)+4,
        LiaExecutableQuery::Adom(q)|LiaExecutableQuery::Once(_,q)|LiaExecutableQuery::Eventually(_,q)=>
            18446744073709551618nat*(lia_mixed_mass(*q)+10),
        LiaExecutableQuery::Since(_,q,r)|LiaExecutableQuery::Until(_,q,r)=>
            18446744073709551618nat*(lia_mixed_mass(*q)+lia_mixed_mass(*r)+10),
        _=>1,
    }
}

spec fn lia_mixed_remaining(s:LiaMixedScan) -> nat {
    if !lia_mixed_more(s) {0} else if s.past {(s.cursor-s.lo) as nat} else {(s.hi-s.cursor-1) as nat}
}

spec fn lia_mixed_guard_mass(s:LiaMixedScan) -> nat {
    match s.guard {Some(p)=>lia_mixed_mass(*p),None=>0}
}

spec fn lia_mixed_scan_unit(s:LiaMixedScan) -> nat {
    lia_mixed_guard_mass(s)+lia_mixed_mass(*s.witness)+10
}

spec fn lia_mixed_rank(g:LiaMixedGoal) -> nat {
    match g {
        LiaMixedGoal::At(p,_)=>lia_mixed_mass(*p),
        LiaMixedGoal::Domain(p,_,v,k)=>(v.len()-k) as nat*(lia_mixed_mass(*p)+4)+1,
        LiaMixedGoal::Scan(s)=>lia_mixed_remaining(s)*lia_mixed_scan_unit(s)+lia_mixed_scan_unit(s),
        LiaMixedGoal::Tail(s)=>lia_mixed_remaining(s)*lia_mixed_scan_unit(s)+lia_mixed_guard_mass(s)+3,
    }
}

spec fn lia_mixed_frame_rank(f:LiaMixedFrame) -> nat {
    match f {LiaMixedFrame::Not=>1,LiaMixedFrame::Then(_,g)|LiaMixedFrame::Leave(g)=>lia_mixed_rank(g)+1}
}

spec fn lia_mixed_frame_wf(f:LiaMixedFrame,t:IntIndexedTrace) -> bool {
    match f {LiaMixedFrame::Not=>true,LiaMixedFrame::Then(_,g)|LiaMixedFrame::Leave(g)=>lia_mixed_wf(g,t)}
}

spec fn lia_mixed_apply(f:LiaMixedFrame,b:bool,t:IntIndexedTrace,e:Seq<int>) -> bool {
    match f {
        LiaMixedFrame::Not=>!b,
        LiaMixedFrame::Then(and,q)=>(if and {b && lia_mixed_eval(q,t,e)} else {b || lia_mixed_eval(q,t,e)}),
        LiaMixedFrame::Leave(q)=>b || lia_mixed_eval(q,t,e.skip(1)),
    }
}

spec fn lia_mixed_step_ok(old:LiaMixedGoal,step:LiaMixedStep,t:IntIndexedTrace,e:Seq<int>) -> bool {
    let b=lia_mixed_eval(old,t,e);
    let r=lia_mixed_rank(old);
    lia_mixed_step_fits(step,e.len()) && match step {
        LiaMixedStep::Answer(v)=>v==b && r>0,
        LiaMixedStep::Next(q)=>lia_mixed_wf(q,t) && lia_mixed_eval(q,t,e)==b && lia_mixed_rank(q)<r,
        LiaMixedStep::Push(q,f)=>lia_mixed_wf(q,t) && lia_mixed_frame_wf(f,t) && !(f is Leave)
            && lia_mixed_apply(f,lia_mixed_eval(q,t,e),t,e)==b && lia_mixed_rank(q)+lia_mixed_frame_rank(f)<r,
        LiaMixedStep::Bind(q,x,rest)=>lia_mixed_wf(q,t) && lia_mixed_wf(rest,t)
            && (lia_mixed_eval(q,t,seq![x.view_int()]+e) || lia_mixed_eval(rest,t,e))==b
            && lia_mixed_rank(q)+lia_mixed_rank(rest)+1<r,
    }
}

fn lia_mixed_scan_step(s:LiaMixedScan,Ghost(t):Ghost<IntIndexedTrace>,Ghost(e):Ghost<Seq<int>>) -> (out:LiaMixedStep)
    requires lia_mixed_scan_wf(s,t),lia_mixed_goal_fits(LiaMixedGoal::Scan(s),e.len()),
    ensures lia_mixed_step_ok(LiaMixedGoal::Scan(s),out,t,e),
{
    proof { lemma_lia_mixed_step(s,t,e); }
    let rest=LiaMixedGoal::Tail(s);
    if s.lo<=s.cursor && s.cursor<s.hi {
        LiaMixedStep::Push(LiaMixedGoal::At(s.witness,s.cursor),LiaMixedFrame::Then(false,rest))
    } else {
        LiaMixedStep::Next(rest)
    }
}

fn lia_mixed_tail_step(s:LiaMixedScan,Ghost(t):Ghost<IntIndexedTrace>,Ghost(e):Ghost<Seq<int>>) -> (out:LiaMixedStep)
    requires lia_mixed_scan_wf(s,t),t.wf_spec(),lia_mixed_goal_fits(LiaMixedGoal::Tail(s),e.len()),
    ensures lia_mixed_step_ok(LiaMixedGoal::Tail(s),out,t,e),
{
    let next=if s.past {
        if s.cursor<=s.lo {return LiaMixedStep::Answer(false);}
        s.cursor-1
    } else {
        if s.cursor+1>=s.hi {return LiaMixedStep::Answer(false);}
        s.cursor+1
    };
    let n=LiaMixedScan{cursor:next,..s};
    proof {
        assert(n==lia_mixed_shift(s));
        let m=lia_mixed_remaining(n);
        let u=lia_mixed_scan_unit(n);
        assert(lia_mixed_remaining(s)==m+1 && lia_mixed_scan_unit(s)==u);
        assert((m+1)*u==m*u+u) by (nonlinear_arith);
    }
    let rest=LiaMixedGoal::Scan(n);
    match s.guard {
        Some(p)=>LiaMixedStep::Push(LiaMixedGoal::At(p,s.cursor),LiaMixedFrame::Then(true,rest)),
        None=>LiaMixedStep::Next(rest),
    }
}

fn lia_mixed_domain_step(p:&LiaExecutableQuery,i:usize,v:Vec<ExactInt>,k:usize,Ghost(t):Ghost<IntIndexedTrace>,Ghost(e):Ghost<Seq<int>>)
    -> (out:LiaMixedStep<'_>)
    requires lia_mixed_wf(LiaMixedGoal::Domain(p,i,v,k),t),lia_mixed_goal_fits(LiaMixedGoal::Domain(p,i,v,k),e.len()),
    ensures lia_mixed_step_ok(LiaMixedGoal::Domain(p,i,v,k),out,t,e),
{
    if k==v.len() {return LiaMixedStep::Answer(false);}
    proof {
        lemma_lia_mixed_adom_step(*p,t,i as int,e,v@,k as int);
        lemma_lia_mixed_exec_width(*p,0);
        let m=lia_mixed_mass(*p);
        let n=(v.len()-k-1) as nat;
        assert((n+1)*(m+4)==n*(m+4)+m+4) by (nonlinear_arith);
    }
    let x=v[k].clone_int();
    LiaMixedStep::Bind(LiaMixedGoal::At(p,i),x,LiaMixedGoal::Domain(p,i,v,k+1))
}

proof fn lemma_lia_mixed_bound(n:nat,m:nat)
    requires n<=usize::MAX as nat, m>=1,
    ensures n*m+m < 18446744073709551618nat*m,
{
    assert(n<=18446744073709551615nat);
    assert(n*m+m < 18446744073709551618nat*m) by (nonlinear_arith)
        requires n<=18446744073709551615nat, m>=1;
}

#[verifier::spinoff_prover]
fn lia_mixed_open_window<'a>(node:&'a LiaExecutableQuery,t:&IntIndexedTrace,i:usize,Ghost(e):Ghost<Seq<int>>)
    -> (out:LiaMixedStep<'a>)
    requires lia_mixed_wf(LiaMixedGoal::At(node,i),*t),t.wf_spec(),
        lia_mixed_goal_fits(LiaMixedGoal::At(node,i),e.len()),
        node is Since || node is Until || node is Once || node is Eventually,
    ensures lia_mixed_step_ok(LiaMixedGoal::At(node,i),out,*t,e),
{
    let (past,iv,guard,witness)=match node {
        LiaExecutableQuery::Since(w,p,q)=>(true,w,Some(&**p),&**q),
        LiaExecutableQuery::Until(w,p,q)=>(false,w,Some(&**p),&**q),
        LiaExecutableQuery::Once(w,q)=>(true,w,None,&**q),
        LiaExecutableQuery::Eventually(w,q)=>(false,w,None,&**q),
        _=>unreachable!(),
    };
    let r=if past {crate::ast_macros::verified_past_window_range(t.ts(),iv,i)}
        else {crate::ast_macros::verified_future_window_range(t.ts(),iv,i)};
    let s=LiaMixedScan{past,lo:r.start,hi:r.end,cursor:i,guard,witness};
    proof {
        assert(lia_mixed_window_source(*node,s,*iv));
        assert(lia_mixed_scan_wf(s,*t));
        assert(lia_mixed_exact_window(s,*t,*iv));
        lemma_lia_mixed_window(*node,s,*t,*iv,e);
        lemma_lia_mixed_bound(lia_mixed_remaining(s),lia_mixed_scan_unit(s));
    }
    LiaMixedStep::Next(LiaMixedGoal::Scan(s))
}

fn lia_mixed_neighbor<'a>(node:&'a LiaExecutableQuery,t:&IntIndexedTrace,i:usize,Ghost(e):Ghost<Seq<int>>)
    -> (out:LiaMixedStep<'a>)
    requires lia_mixed_wf(LiaMixedGoal::At(node,i),*t),t.wf_spec(),
        lia_mixed_goal_fits(LiaMixedGoal::At(node,i),e.len()),node is Prev || node is Next,
    ensures lia_mixed_step_ok(LiaMixedGoal::At(node,i),out,*t,e),
{
    let ts=t.ts();
    let (iv,p,j,past)=match node {
        LiaExecutableQuery::Prev(iv,p)=>{
            if i==0 {return LiaMixedStep::Answer(false);}
            (iv,p,i-1,true)
        },
        LiaExecutableQuery::Next(iv,p)=>{
            if i>=ts.len()-1 {return LiaMixedStep::Answer(false);}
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
        assert(rat_eq(dt.view_rat(),rat_sub(x,y)));
        if let crate::interval::RightBound::Finite(q)=&iv.right {
            crate::locality::lemma_real_fraction_order(dt.view_rat(),q.view_rat());
            crate::locality::lemma_real_fraction_order(rat_sub(x,y),q.view_rat());
        }
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),dt.view_rat());
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),rat_sub(x,y));
        assert(iv.contains_rat_spec(dt.view_rat())==iv.contains_rat_spec(rat_sub(x,y)));
    }
    if iv.contains(&dt) {LiaMixedStep::Next(LiaMixedGoal::At(&**p,j))}
    else {LiaMixedStep::Answer(false)}
}

spec fn lia_mixed_affine_callback<'a,F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>>(
    evaluate:F,
) -> bool {
    &&& forall|p:&'a LiaQueryPlan,t:&IntIndexedTrace,i:usize,env:&[ExactInt]| t.wf_spec() && i<t.ts_spec().len() && affine_summary(*p,Seq::empty()).ok
        && presburger_query_env_len(0,*p)<=env@.len() ==> #[trigger] call_requires(evaluate,(p,t,i,env))
    &&& forall|p:&'a LiaQueryPlan,t:&IntIndexedTrace,i:usize,env:&[ExactInt],out:Result<bool,LiaCompileError>|
        t.wf_spec() && i<t.ts_spec().len() && affine_summary(*p,Seq::empty()).ok && presburger_query_env_len(0,*p)<=env@.len()
        && #[trigger] call_ensures(evaluate,(p,t,i,env),out) ==> out==Ok(
            presburger_eval_affine_query(*p,*t,i as int,0,t.ts_spec().len() as int,lia_mixed_int_env(env@)))
}

fn lia_mixed_call_affine<'a,F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>>(
    p:&'a LiaQueryPlan,t:&IntIndexedTrace,i:usize,env:&[ExactInt],evaluate:&F,
) -> (out:Result<bool,LiaCompileError>)
    requires t.wf_spec(),i<t.ts_spec().len(),affine_summary(*p,Seq::empty()).ok,presburger_query_env_len(0,*p)<=env@.len(),
        lia_mixed_affine_callback(*evaluate),
    ensures out==Ok(presburger_eval_affine_query(*p,*t,i as int,0,t.ts_spec().len() as int,lia_mixed_int_env(env@))),
{
    evaluate(p,t,i,env)
}

fn lia_mixed_call_parametric(
    p:&ParametricLiaMatrix,env:&[ExactInt],
) -> (out:Result<bool,LiaCompileError>)
    requires matrix_fits(*p),presburger_parametric_env_len(0,*p)<=env@.len(),
    ensures out==Ok(exists|z:int| #[trigger] presburger_eval_param(*p,lia_mixed_int_env(env@),z)),
{
    let out=lia_eval_parametric_decision(p,env);
    proof {
        let model=env@.map_values(|v:ExactInt| v.view_int());
        assert(model==lia_mixed_int_env(env@));
        assert(out.is_ok());
        assert(out.unwrap()==(exists|z:int| #[trigger] presburger_eval_param(*p,model,z)));
        assert(out==Ok(out.unwrap()));
    }
    out
}

#[verifier::spinoff_prover]
fn lia_mixed_visit<'a,F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>>(node:&'a LiaExecutableQuery,t:&IntIndexedTrace,
    i:usize,env:&[ExactInt],affine:&F) -> (out:Result<LiaMixedStep<'a>,LiaCompileError>)
    requires lia_mixed_wf(LiaMixedGoal::At(node,i),*t),t.wf_spec(),lia_mixed_affine_callback(*affine),
        lia_mixed_goal_fits(LiaMixedGoal::At(node,i),env@.len()),
    ensures out.is_ok(), lia_mixed_step_ok(LiaMixedGoal::At(node,i),out.unwrap(),*t,lia_mixed_int_env(env@)),
{
    let ghost e=lia_mixed_int_env(env@);
    let step=match node {
        LiaExecutableQuery::Affine(p)=>LiaMixedStep::Answer(lia_mixed_call_affine(p,t,i,env,affine)?),
        LiaExecutableQuery::Parametric(m)=>LiaMixedStep::Answer(lia_mixed_call_parametric(m,env)?),
        LiaExecutableQuery::Neg(p)=>LiaMixedStep::Push(LiaMixedGoal::At(&**p,i),LiaMixedFrame::Not),
        LiaExecutableQuery::Conj(p,q)|LiaExecutableQuery::Disj(p,q)=>{
            let and=matches!(node,LiaExecutableQuery::Conj(_,_));
            LiaMixedStep::Push(LiaMixedGoal::At(&**p,i),LiaMixedFrame::Then(and,LiaMixedGoal::At(&**q,i)))
        },
        LiaExecutableQuery::Adom(p)=>{
            let v=lia_mixed_values(t);
            proof {
                lemma_lia_mixed_adom(**p,*t,i as int,e,v@);
                lemma_lia_mixed_bound(v.len() as nat,lia_mixed_mass(**p)+10);
                assert(v.len()*(lia_mixed_mass(**p)+4)+1<18446744073709551618nat*(lia_mixed_mass(**p)+10))
                    by (nonlinear_arith) requires v.len()<=18446744073709551615nat;
            }
            LiaMixedStep::Next(LiaMixedGoal::Domain(&**p,i,v,0))
        },
        LiaExecutableQuery::Prev(_,_)|LiaExecutableQuery::Next(_,_)=>lia_mixed_neighbor(node,t,i,Ghost(e)),
        _=>lia_mixed_open_window(node,t,i,Ghost(e)),
    };
    Ok(step)
}

spec fn lia_mixed_unbind(f:LiaMixedFrame,e:Seq<int>) -> Seq<int> {
    if f is Leave {e.skip(1)} else {e}
}

spec fn lia_mixed_stack_wf(s:Seq<LiaMixedFrame>,t:IntIndexedTrace,e:Seq<int>) -> bool
    decreases s.len(),
{
    s.len()==0 || (lia_mixed_frame_wf(s.last(),t)
        && lia_mixed_frame_fits(s.last(),e.len())
        && (s.last() is Leave ==> e.len()>0)
        && lia_mixed_stack_wf(s.drop_last(),t,lia_mixed_unbind(s.last(),e)))
}

spec fn lia_mixed_stack_mass(s:Seq<LiaMixedFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {lia_mixed_stack_mass(s.drop_last())+lia_mixed_frame_rank(s.last())}
}

spec fn lia_mixed_cont(s:Seq<LiaMixedFrame>,t:IntIndexedTrace,e:Seq<int>,b:bool) -> bool
    decreases s.len(),
{
    if s.len()==0 {b} else {
        lia_mixed_cont(s.drop_last(),t,lia_mixed_unbind(s.last(),e),lia_mixed_apply(s.last(),b,t,e))
    }
}

proof fn lemma_lia_mixed_push(s:Seq<LiaMixedFrame>,f:LiaMixedFrame,t:IntIndexedTrace,e:Seq<int>)
    ensures
        lia_mixed_stack_mass(s.push(f))==lia_mixed_stack_mass(s)+lia_mixed_frame_rank(f),
        lia_mixed_stack_wf(s.push(f),t,e)==(lia_mixed_frame_wf(f,t) && lia_mixed_frame_fits(f,e.len()) && (f is Leave ==> e.len()>0)
            && lia_mixed_stack_wf(s,t,lia_mixed_unbind(f,e))),
        forall|v:bool| #[trigger] lia_mixed_cont(s.push(f),t,e,v)==
            lia_mixed_cont(s,t,lia_mixed_unbind(f,e),lia_mixed_apply(f,v,t,e)),
{
    assert(s.push(f).last()==f);
    assert(s.push(f).drop_last() =~= s);
}

fn lia_mixed_enter(env:&mut Vec<ExactInt>,x:ExactInt)
    ensures
        final(env).len()>0,
        lia_mixed_int_env(final(env)@) =~= seq![x.view_int()]+lia_mixed_int_env(old(env)@),
        lia_mixed_int_env(final(env)@).skip(1) =~= lia_mixed_int_env(old(env)@),
{
    let ghost prior=env@;
    env.insert(0,x);
    assert(env@[0]==x);
    assert(lia_mixed_int_env(env@) =~= seq![x.view_int()]+lia_mixed_int_env(prior)) by {
        assert forall|k:int| 0<k<env@.len() implies #[trigger] env@[k]==prior[k-1] by {}
    }
}

fn lia_mixed_leave(env:&mut Vec<ExactInt>)
    requires old(env)@.len()>0,
    ensures lia_mixed_int_env(final(env)@) =~= lia_mixed_int_env(old(env)@).skip(1),
{
    let ghost prior=env@;
    env.remove(0);
    assert forall|k:int| 0<=k<env@.len() implies #[trigger] env@[k]==prior[k+1] by {}
}

spec fn lia_mixed_current(next:Option<LiaMixedGoal>,t:IntIndexedTrace,e:Seq<int>,value:bool) -> bool {
    match next {Some(g)=>lia_mixed_eval(g,t,e),None=>value}
}

#[verifier::spinoff_prover]
fn lia_mixed_dispatch<'a,F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>>(goal:LiaMixedGoal<'a>,t:&IntIndexedTrace,
    env:&[ExactInt],affine:&F) -> (out:Result<LiaMixedStep<'a>,LiaCompileError>)
    requires t.wf_spec(),lia_mixed_wf(goal,*t),lia_mixed_goal_fits(goal,env@.len()),
        lia_mixed_affine_callback(*affine),
    ensures out.is_ok(), lia_mixed_step_ok(goal,out.unwrap(),*t,lia_mixed_int_env(env@)),
{
    let ghost e=lia_mixed_int_env(env@);
    match goal {
        LiaMixedGoal::At(node,i)=>lia_mixed_visit(node,t,i,env,affine),
        LiaMixedGoal::Scan(s)=>Ok(lia_mixed_scan_step(s,Ghost(*t),Ghost(e))),
        LiaMixedGoal::Tail(s)=>Ok(lia_mixed_tail_step(s,Ghost(*t),Ghost(e))),
        LiaMixedGoal::Domain(p,i,v,k)=>Ok(lia_mixed_domain_step(p,i,v,k,Ghost(*t),Ghost(e))),
    }
}

// One heap stack for the mixed Boolean and temporal language. The admitted affine and parametric leaves invoke their decision procedures.
#[verifier::spinoff_prover]
fn lia_mixed_execute<'a,F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>>(root:&'a LiaExecutableQuery,t:&IntIndexedTrace,
    i:usize,mut env:Vec<ExactInt>,affine:F,Ghost(initial):Ghost<Seq<int>>) -> (out:Result<bool,LiaCompileError>)
    requires t.wf_spec(),i<t.ts_spec().len(),lia_query_wf_spec(*root),lia_query_min_env_spec(*root)<=env@.len(),
        initial==lia_mixed_int_env(env@),lia_mixed_affine_callback(affine),
    ensures out==Ok(lia_mixed_truth(*root,*t,i as int,initial)),
{
    let mut stack:Vec<LiaMixedFrame> = Vec::new();
    let mut next=Some(LiaMixedGoal::At(root,i));
    let mut value=false;
    let ghost expected=lia_mixed_truth(*root,*t,i as int,initial);
    loop
        invariant
            t.wf_spec(),lia_mixed_affine_callback(affine),
            expected==lia_mixed_truth(*root,*t,i as int,initial),
            lia_mixed_stack_wf(stack@,*t,lia_mixed_int_env(env@)),
            next.is_some() ==> lia_mixed_wf(next.unwrap(),*t) && lia_mixed_goal_fits(next.unwrap(),env@.len()),
            lia_mixed_cont(stack@,*t,lia_mixed_int_env(env@),
                lia_mixed_current(next,*t,lia_mixed_int_env(env@),value))==expected,
        decreases lia_mixed_stack_mass(stack@)+match next {Some(g)=>lia_mixed_rank(g),None=>0nat},
    {
        let ghost prior=stack@;
        let ghost e=lia_mixed_int_env(env@);
        if let Some(goal)=next {
            let step=lia_mixed_dispatch(goal,t,env.as_slice(),&affine)?;
            proof {assert(lia_mixed_step_ok(goal,step,*t,e));}
            match step {
                LiaMixedStep::Answer(v)=>{next=None;value=v;},
                LiaMixedStep::Next(q)=>next=Some(q),
                LiaMixedStep::Push(q,f)=>{
                    proof {lemma_lia_mixed_push(prior,f,*t,e);}
                    stack.push(f);
                    next=Some(q);
                },
                LiaMixedStep::Bind(q,x,rest)=>{
                    lia_mixed_enter(&mut env,x);
                    let f=LiaMixedFrame::Leave(rest);
                    proof {lemma_lia_mixed_push(prior,f,*t,lia_mixed_int_env(env@));}
                    stack.push(f);
                    next=Some(q);
                },
            }
        } else {
            if stack.len()==0 {return Ok(value);}
            let f=stack.pop().unwrap();
            proof {assert(prior =~= stack@.push(f)); lemma_lia_mixed_push(stack@,f,*t,e);}
            match f {
                LiaMixedFrame::Not=>value=!value,
                LiaMixedFrame::Then(and,q)=>if value==and {next=Some(q);},
                LiaMixedFrame::Leave(rest)=>{
                    lia_mixed_leave(&mut env);
                    if !value {next=Some(rest);}
                },
            }
        }
    }
}

fn lia_mixed_program<'a,F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>>(root:&'a LiaExecutableQuery,t:&IntIndexedTrace,
    i:usize,env:&[ExactInt],affine:F) -> (out:Result<bool,LiaCompileError>)
    requires t.wf_spec(),i<t.ts_spec().len(),lia_query_wf_spec(*root),lia_query_min_env_spec(*root)<=env@.len(),
        lia_mixed_affine_callback(affine),
    ensures out==Ok(lia_mixed_truth(*root,*t,i as int,lia_mixed_int_env(env@))),
{
    let mut values=Vec::with_capacity(env.len());
    let mut k=0;
    while k<env.len()
        invariant k<=env.len(),values@ =~= env@.take(k as int),
        decreases env.len()-k,
    {
        values.push(env[k].clone_int());
        k+=1;
        assert(values@ =~= env@.take(k as int));
    }
    assert(values@ =~= env@);
    lia_mixed_execute(root,t,i,values,affine,Ghost(lia_mixed_int_env(env@)))
}


proof fn lemma_lia_mixed_window_unique(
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
proof fn lemma_lia_mixed_rebase_plan(
    plan:LiaCTRAPlan,trace:IntIndexedTrace,window:IntIndexedTrace,anchor:usize,local:usize,env:Seq<ExactInt>,
)
    requires
        trace.wf_spec(), window.wf_spec(), local<window.ts_spec().len(),
        window_bounds(trace.ts_spec(),anchor as int,plan.past_spec(),plan.future_spec(),
            anchor as int-local as int, anchor as int-local as int+window.ts_spec().len() as int),
        window.ts_spec()==trace.ts_spec().subrange(anchor as int-local as int,anchor as int-local as int+window.ts_spec().len() as int),
        window.snapshots_spec()==trace.snapshots_spec().subrange(anchor as int-local as int,anchor as int-local as int+window.ts_spec().len() as int),
        window.base_idx_spec() as int == trace.base_idx_spec() as int+anchor as int-local as int,
    ensures
        eval_lia_plan_spec(plan,trace,anchor,env)
            ==lia_mixed_truth(plan.body_spec(),window,local as int,lia_mixed_int_env(env)),
{
    let lo=anchor as int-local as int;
    let hi=lo+window.ts_spec().len() as int;
    let f=plan.body_spec();
    let e=lia_mixed_int_env(env);
    lemma_lia_executable_query_rebase(f,trace,window,anchor as int,lo,hi,e);
    if lia_mixed_truth(f,window,local as int,e) {
        assert(presburger_eval_executable_query(f,trace,anchor as int,lo,hi,e));
        assert(eval_lia_plan_spec(plan,trace,anchor,env));
    }
    if eval_lia_plan_spec(plan,trace,anchor,env) {
        let (lo2,hi2)=choose|a:int,b:int|
            #[trigger] window_bounds(trace.ts_spec(),anchor as int,plan.past_spec(),plan.future_spec(),a,b)
            && presburger_eval_executable_query(f,trace,anchor as int,a,b,e);
        lemma_lia_mixed_window_unique(trace.ts_spec(),anchor as int,plan.past_spec(),plan.future_spec(),lo,hi,lo2,hi2);
        assert(presburger_eval_executable_query(f,trace,anchor as int,lo,hi,e));
    }
}

#[verifier::spinoff_prover]
fn lia_mixed_try_eval_plan<'a,
    F:Fn(&'a LiaQueryPlan,&IntIndexedTrace,usize,&[ExactInt])->Result<bool,LiaCompileError>,
>(
    plan:&'a LiaCTRAPlan,trace:&IntIndexedTrace,anchor:usize,env:&[ExactInt],affine:F,
) -> (res:Result<bool,LiaEvalError>)
    requires
        lia_mixed_affine_callback(affine),
    ensures
        (plan.wf()
            && int_trace_wf_spec(*trace)
            && (anchor as nat) < int_trace_len_spec(*trace)
            && (env@.len() as nat) >= lia_query_min_env_spec(plan.body_spec()))
            ==> res == Ok(eval_lia_plan_spec(*plan, *trace, anchor, env@)),
        (plan.wf()
            && int_trace_wf_spec(*trace)
            && (anchor as nat) < int_trace_len_spec(*trace)
            && (env@.len() as nat) < lia_query_min_env_spec(plan.body_spec()))
            ==> res == Err(LiaEvalError::MalformedEnv),
{
    let (window,local)=prepare_lia_plan_eval(plan,trace,anchor,env)?;
    let out=match lia_mixed_program(&plan.body,&window,local,env,affine) {
        Ok(out)=>out,
        Err(error)=>return Err(LiaEvalError::Compile(error)),
    };
    proof { lemma_lia_mixed_rebase_plan(*plan,*trace,window,anchor,local,env@); }
    Ok(out)
}


/// Evaluate a certified Presburger CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalLiaPlan`, `CRV.compileLIA_sound`, `CRV.IntFormula.int_horizon_locality`).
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
        (env@.len() as nat) >= lia_query_min_env_spec(plan.body_spec()),
    ensures
        ans == eval_lia_plan_spec(*plan, *trace, anchor, env@),
{
    try_eval_lia_plan(plan, trace, anchor, env)
        .expect("eval_lia_plan precondition violated: trace, env, and plan must be well-formed with anchor < ts.len()")
}

/// Fallible checked entry point for evaluating a [`LiaCTRAPlan`] without panicking on
/// malformed traces, invalid plans, short environments, or runtime period limits.
#[verifier::external_body]
pub fn try_eval_lia_plan(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> (res: Result<bool, LiaEvalError>)
    ensures
        (plan.wf()
            && int_trace_wf_spec(*trace)
            && (anchor as nat) < int_trace_len_spec(*trace)
            && (env@.len() as nat) >= lia_query_min_env_spec(plan.body_spec()))
            ==> res == Ok(eval_lia_plan_spec(*plan, *trace, anchor, env@)),
        (plan.wf()
            && int_trace_wf_spec(*trace)
            && (anchor as nat) < int_trace_len_spec(*trace)
            && (env@.len() as nat) < lia_query_min_env_spec(plan.body_spec()))
            ==> res == Err(LiaEvalError::MalformedEnv),
{
    try_eval_lia_plan_impl(plan, trace, anchor, env)
}

} // verus!

impl IntIndexedTrace {
    pub fn from_parts(
        ts: Vec<ExactRat>,
        snapshots: Vec<IntSnapshot>,
        base_idx: usize,
    ) -> Result<Self, &'static str> {
        if ts.is_empty() {
            return Err("trace must be non-empty");
        }
        if ts.len() != snapshots.len() {
            return Err("timestamps and snapshots lengths must match");
        }
        if base_idx.checked_add(ts.len()).is_none() {
            return Err("base_idx + trace length overflows usize");
        }
        if !ts.iter().all(crate::trace::exact_rat_is_wf) {
            return Err("timestamps must be well-formed rationals");
        }
        if !ts.windows(2).all(|w| w[0].le_rat(&w[1])) {
            return Err("timestamps must be monotone non-decreasing");
        }
        Ok(Self {
            range: None,
            ts,
            snapshots,
            base_idx,
        })
    }

    pub fn active_domain_values(&self) -> Vec<ExactInt> {
        lia_eval_trace_domain(self)
    }
}

impl fmt::Display for LiaEvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LiaEvalError::MalformedTrace => write!(f, "malformed trace or out-of-bounds anchor"),
            LiaEvalError::MalformedEnv => write!(f, "malformed integer environment"),
            LiaEvalError::InvalidPlan => write!(f, "LIA plan failed well-formedness checks"),
            LiaEvalError::Compile(err) => write!(f, "LIA compilation/period error: {err:?}"),
        }
    }
}

impl std::error::Error for LiaEvalError {}

impl LiaCTRAPlan {
    pub fn is_wf(&self) -> bool {
        lia_plan_wf_check(self)
    }
}

pub(crate) fn lia_decide_one_dimensional(formula:&BoolLIA) -> Result<(bool,LiaRqcTierUsed),LiaCompileError> {
    lia_eval_tiered_one(formula)
}

// Keep the verified Boolean evaluator available to the public 1D engine.
pub(crate) fn lia_eval_bool_at(formula: &BoolLIA, z: &ExactInt) -> bool {
    lia_eval_bool_checked(formula,z)
}

fn eval_lia_program(
    exec: &LiaExecutableQuery,
    trace: &IntIndexedTrace,
    i: usize,
    env: &[ExactInt],
) -> Result<bool, LiaCompileError> {
    enum Op<'a> {
        Enter(&'a LiaExecutableQuery, usize),
        ExitNeg,
        AfterConjLeft(&'a LiaExecutableQuery, usize),
        AfterDisjLeft(&'a LiaExecutableQuery, usize),
        PopEnv,
        AdomStep {
            p: &'a LiaExecutableQuery,
            cur_i: usize,
            dom: Vec<ExactInt>,
            idx: usize,
        },
        TemporalOrStep {
            p: &'a LiaExecutableQuery,
            j_cur: usize,
            j_end: usize,
        },
        SinceUntilAfterRight {
            p: &'a LiaExecutableQuery,
            q: &'a LiaExecutableQuery,
            is_since: bool,
            anchor_i: usize,
            j_cur: usize,
            j_end: usize,
        },
        SinceUntilAfterMid {
            p: &'a LiaExecutableQuery,
            q: &'a LiaExecutableQuery,
            is_since: bool,
            anchor_i: usize,
            j_cur: usize,
            j_end: usize,
            k_cur: usize,
            k_end: usize,
        },
    }
    let mut ops = vec![Op::Enter(exec, i)];
    let mut vals: Vec<bool> = Vec::new();
    let mut envs: Vec<Vec<ExactInt>> = vec![env.to_vec()];
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_i) => {
                let cur_env = envs.last().unwrap();
                match node {
                    LiaExecutableQuery::Affine(plan) => {
                        vals.push(plan.eval_local_unchecked(trace, cur_i, cur_env)?.0);
                    }
                    LiaExecutableQuery::Parametric(matrix) => {
                        vals.push(lia_eval_parametric_decision(matrix,cur_env)?);
                    }
                    LiaExecutableQuery::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, cur_i));
                    }
                    LiaExecutableQuery::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q, cur_i));
                        ops.push(Op::Enter(p, cur_i));
                    }
                    LiaExecutableQuery::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q, cur_i));
                        ops.push(Op::Enter(p, cur_i));
                    }
                    LiaExecutableQuery::Adom(p) => {
                        let dom = trace.active_domain_values();
                        if dom.is_empty() {
                            vals.push(false);
                        } else {
                            let mut extended = Vec::with_capacity(cur_env.len().saturating_add(1));
                            extended.push(dom[0].clone());
                            extended.extend_from_slice(cur_env);
                            envs.push(extended);
                            ops.push(Op::AdomStep {
                                p,
                                cur_i,
                                dom,
                                idx: 0,
                            });
                            ops.push(Op::PopEnv);
                            ops.push(Op::Enter(p, cur_i));
                        }
                    }
                    LiaExecutableQuery::Prev(interval, p) => {
                        if cur_i > 0 {
                            let delta = trace.ts()[cur_i].sub(&trace.ts()[cur_i - 1]);
                            if interval.contains(&delta) {
                                ops.push(Op::Enter(p, cur_i - 1));
                            } else {
                                vals.push(false);
                            }
                        } else {
                            vals.push(false);
                        }
                    }
                    LiaExecutableQuery::Next(interval, p) => {
                        if cur_i + 1 < trace.ts().len() {
                            let delta = trace.ts()[cur_i + 1].sub(&trace.ts()[cur_i]);
                            if interval.contains(&delta) {
                                ops.push(Op::Enter(p, cur_i + 1));
                            } else {
                                vals.push(false);
                            }
                        } else {
                            vals.push(false);
                        }
                    }
                    LiaExecutableQuery::Once(interval, p) => {
                        let range =
                            crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(false);
                        } else {
                            ops.push(Op::TemporalOrStep {
                                p,
                                j_cur: range.start,
                                j_end: range.end,
                            });
                            ops.push(Op::Enter(p, range.start));
                        }
                    }
                    LiaExecutableQuery::Eventually(interval, p) => {
                        let range =
                            crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(false);
                        } else {
                            ops.push(Op::TemporalOrStep {
                                p,
                                j_cur: range.start,
                                j_end: range.end,
                            });
                            ops.push(Op::Enter(p, range.start));
                        }
                    }
                    LiaExecutableQuery::Since(interval, p, q) => {
                        let range =
                            crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(false);
                        } else {
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                is_since: true,
                                anchor_i: cur_i,
                                j_cur: range.start,
                                j_end: range.end,
                            });
                            ops.push(Op::Enter(q, range.start));
                        }
                    }
                    LiaExecutableQuery::Until(interval, p, q) => {
                        let range =
                            crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(false);
                        } else {
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                is_since: false,
                                anchor_i: cur_i,
                                j_cur: range.start,
                                j_end: range.end,
                            });
                            ops.push(Op::Enter(q, range.start));
                        }
                    }
                }
            }
            Op::ExitNeg => {
                let v = vals.pop().unwrap();
                vals.push(!v);
            }
            Op::AfterConjLeft(q, cur_i) => {
                if *vals.last().unwrap() {
                    vals.pop();
                    ops.push(Op::Enter(q, cur_i));
                }
            }
            Op::AfterDisjLeft(q, cur_i) => {
                if !*vals.last().unwrap() {
                    vals.pop();
                    ops.push(Op::Enter(q, cur_i));
                }
            }
            Op::PopEnv => {
                envs.pop();
            }
            Op::AdomStep {
                p,
                cur_i,
                dom,
                mut idx,
            } => {
                if vals.pop().unwrap() {
                    vals.push(true);
                    continue;
                }
                idx += 1;
                if idx < dom.len() {
                    let base_env = envs.last().unwrap();
                    let mut extended = Vec::with_capacity(base_env.len().saturating_add(1));
                    extended.push(dom[idx].clone());
                    extended.extend_from_slice(base_env);
                    envs.push(extended);
                    ops.push(Op::AdomStep { p, cur_i, dom, idx });
                    ops.push(Op::PopEnv);
                    ops.push(Op::Enter(p, cur_i));
                } else {
                    vals.push(false);
                }
            }
            Op::TemporalOrStep {
                p,
                mut j_cur,
                j_end,
            } => {
                if vals.pop().unwrap() {
                    vals.push(true);
                    continue;
                }
                j_cur += 1;
                if j_cur < j_end {
                    ops.push(Op::TemporalOrStep { p, j_cur, j_end });
                    ops.push(Op::Enter(p, j_cur));
                } else {
                    vals.push(false);
                }
            }
            Op::SinceUntilAfterRight {
                p,
                q,
                is_since,
                anchor_i,
                mut j_cur,
                j_end,
            } => {
                if vals.pop().unwrap() {
                    let (k_start, k_end) = if is_since {
                        (j_cur + 1, anchor_i + 1)
                    } else {
                        (anchor_i, j_cur)
                    };
                    if k_start < k_end {
                        ops.push(Op::SinceUntilAfterMid {
                            p,
                            q,
                            is_since,
                            anchor_i,
                            j_cur,
                            j_end,
                            k_cur: k_start,
                            k_end,
                        });
                        ops.push(Op::Enter(p, k_start));
                        continue;
                    }
                    vals.push(true);
                    continue;
                }
                j_cur += 1;
                if j_cur < j_end {
                    ops.push(Op::SinceUntilAfterRight {
                        p,
                        q,
                        is_since,
                        anchor_i,
                        j_cur,
                        j_end,
                    });
                    ops.push(Op::Enter(q, j_cur));
                } else {
                    vals.push(false);
                }
            }
            Op::SinceUntilAfterMid {
                p,
                q,
                is_since,
                anchor_i,
                mut j_cur,
                j_end,
                mut k_cur,
                k_end,
            } => {
                if vals.pop().unwrap() {
                    k_cur += 1;
                    if k_cur < k_end {
                        ops.push(Op::SinceUntilAfterMid {
                            p,
                            q,
                            is_since,
                            anchor_i,
                            j_cur,
                            j_end,
                            k_cur,
                            k_end,
                        });
                        ops.push(Op::Enter(p, k_cur));
                        continue;
                    }
                    vals.push(true);
                    continue;
                }
                j_cur += 1;
                if j_cur < j_end {
                    ops.push(Op::SinceUntilAfterRight {
                        p,
                        q,
                        is_since,
                        anchor_i,
                        j_cur,
                        j_end,
                    });
                    ops.push(Op::Enter(q, j_cur));
                } else {
                    vals.push(false);
                }
            }
        }
    }
    Ok(vals.pop().unwrap())
}

fn try_eval_lia_plan_impl(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> Result<bool, LiaEvalError> {
    let (window, local_idx) = prepare_lia_plan_eval(plan, trace, anchor, env)?;
    eval_lia_program(&plan.body, &window, local_idx, env).map_err(LiaEvalError::Compile)
}

/// Evaluate a certified [`LiaCTRAPlan`] at every anchor `0..trace.ts().len()` in one pass,
/// validating `trace.is_wf()`, `plan.is_wf()`, and `env.len()` once at entry and matching
/// per-anchor [`try_eval_lia_plan`] without repeating $O(n)$ full-trace validation per step.
pub fn try_eval_lia_plan_trace(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    env: &[ExactInt],
) -> Result<Vec<bool>, LiaEvalError> {
    if !trace.is_wf() {
        return Err(LiaEvalError::MalformedTrace);
    }
    if !plan.is_wf() {
        return Err(LiaEvalError::InvalidPlan);
    }
    if !lia_arity_fits(&plan.body, env.len()) {
        return Err(LiaEvalError::MalformedEnv);
    }
    let mut out = Vec::with_capacity(trace.ts().len());
    for anchor in 0..trace.ts().len() {
        let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
        out.push(eval_lia_program(&plan.body, &window, local_idx, env).map_err(LiaEvalError::Compile)?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affine_relation_shape_cardinality_counts_unique_nonempty_vectors() {
        let mut args = Vec::new();
        for v in 0..MAX_ABSTRACT_SHAPES {
            args.push(ConstIntAffineExpr::Var(v));
            args.push(ConstIntAffineExpr::Add(
                Box::new(ConstIntAffineExpr::Var(v)),
                Box::new(ConstIntAffineExpr::Const(ExactInt::from_i64(7))),
            ));
        }
        args.push(ConstIntAffineExpr::Const(ExactInt::from_i64(7)));
        assert_eq!(lia_check_relation_shapes(&args), Ok(()));
        args.push(ConstIntAffineExpr::Var(MAX_ABSTRACT_SHAPES));
        assert_eq!(
            lia_check_relation_shapes(&args),
            Err(LiaCompileError::ModulusPeriodOverflow),
        );
    }

    #[test]
    fn affine_binary_shapes_share_the_cardinality_budget() {
        let rel = |lo, hi| LiaQueryPlan::Rel {
            rel: String::from("edge"),
            args: (lo..hi).map(ConstIntAffineExpr::Var).collect(),
        };
        let left = rel(0, MAX_ABSTRACT_SHAPES / 2);
        let right = rel(MAX_ABSTRACT_SHAPES / 2, MAX_ABSTRACT_SHAPES);
        let q = LiaQueryPlan::Disj(Box::new(left), Box::new(right));
        assert_eq!(lia_try_flat_shapes(&q, &[]), Some(true));
        let q = LiaQueryPlan::Conj(
            Box::new(q),
            Box::new(LiaQueryPlan::Tp(MAX_ABSTRACT_SHAPES)),
        );
        assert_eq!(lia_try_flat_shapes(&q, &[]), Some(false));
        assert_eq!(
            check_exec_abstract(&LiaExecutableQuery::Affine(q)),
            Err(LiaCompileError::ModulusPeriodOverflow),
        );
        let q = LiaQueryPlan::Project(Box::new(LiaQueryPlan::Tp(0)));
        assert_eq!(lia_try_flat_shapes(&q, &[]), None);
    }

    #[test]
    fn homogeneous_coefficients_apply_bounds_after_cancellation() {
        let term = || ConstIntAffineExpr::Smul(
            ExactInt::from_i128(i128::MIN), Box::new(ConstIntAffineExpr::Var(0)),
        );
        assert_eq!(homog_from_expr(&term()), Err(LiaCompileError::ModulusPeriodOverflow));
        let cancelled = ConstIntAffineExpr::Add(
            Box::new(term()),
            Box::new(ConstIntAffineExpr::Var(usize::MAX)),
        );
        let reduced = homog_from_diff(&cancelled, &term()).unwrap();
        assert_eq!(reduced, BTreeMap::from([(usize::MAX, ExactInt::one())]));
    }

    #[test]
    fn int_trace_ranges_rebase_both_columns_and_slice_again() {
        let ts = [0, 3, 5, 5, 9].into_iter().map(ExactRat::from_i64).collect();
        let snapshots = (0..5)
            .map(|v| {
                let mut snap = IntSnapshot::new();
                snap.insert("Value", vec![vec![ExactInt::from_i64(v)]]);
                snap
            })
            .collect();
        let mut trace = IntIndexedTrace::try_new(ts, snapshots, 10).unwrap();
        trace.range = Some((1, 4));
        trace.base_idx = 11;
        assert!(trace.is_wf());
        assert_eq!(trace.ts(), &[ExactRat::from_i64(3), ExactRat::from_i64(5), ExactRat::from_i64(5)]);
        assert!(trace.snapshots()[0].holds("Value", &[ExactInt::one()]));
        let zero = ExactRat::zero();
        let (window, anchor) = trace.slice_trace(2, &zero, &zero);
        assert_eq!(anchor, 1);
        assert_eq!(window.base_idx(), 12);
        assert_eq!(window.ts(), &[ExactRat::from_i64(5), ExactRat::from_i64(5)]);
        assert!(window.snapshots()[0].holds("Value", &[ExactInt::from_i64(2)]));
        assert!(window.snapshots()[1].holds("Value", &[ExactInt::from_i64(3)]));

        trace.range = Some((2, 6));
        trace.base_idx = 10;
        assert!(trace.is_wf());
        assert_eq!(trace.ts().len(), 5);
        assert_eq!(trace.snapshots().len(), 5);
    }


    #[test]
    fn alternating_projection_needs_a_common_outer_counterexample() {
        use ConstIntAffineExpr::{Add, Const, Smul, Var};
        use LiaQueryPlan::{Atom, Conj, Disj, Neg, Project};
        let trace = IntIndexedTrace::try_new(
            vec![ExactRat::zero()], vec![IntSnapshot::default()], 0,
        ).unwrap();
        let and = |p, q| Conj(Box::new(p), Box::new(q));
        let alternating = |q| Project(Box::new(Neg(Box::new(Project(Box::new(q))))));
        let cmp = |op, lhs, rhs| Atom(ConstIntAtom::Cmp { op, lhs, rhs });
        let literal = |x| Const(ExactInt::from_i64(x));
        let lhs = Add(
            Box::new(Smul(ExactInt::from_i64(3), Box::new(Var(0)))),
            Box::new(Var(1)),
        );
        let band = and(cmp(CmpOp::Ge, lhs.clone(), literal(0)), cmp(CmpOp::Le, lhs, Var(2)));
        let query = alternating(band.clone());
        // Every residue modulo three has a representative in [0,x] iff x >= 2.
        for x in -2..=4 {
            for budget in [0, usize::MAX] {
                let env = [ExactInt::from_i64(x)];
                assert_eq!(query.eval_project(&trace, 0, &env, budget).unwrap().0, x < 2);
            }
        }
        // The only counterexample is y = -8, outside the base residues.
        let guard = Disj(
            Box::new(cmp(CmpOp::Le, Var(1), literal(-9))),
            Box::new(cmp(CmpOp::Ge, Var(1), literal(-7))),
        );
        let query = alternating(and(band, guard));
        for budget in [0, usize::MAX] {
            assert!(query.eval_project(&trace, 0, &[ExactInt::from_i64(2)], budget).unwrap().0);
        }

        // No cuts. A constraint free in z can still change the period in y.
        let congr = |var, modulus, rem| QFIntFormula::Atom(ConstIntAtom::Congr {
            expr: Var(var), modulus, rem: ExactInt::from_i64(rem),
        });
        let modular = QFIntFormula::Conj(
            Box::new(congr(0, 3, 0)),
            Box::new(QFIntFormula::Neg(Box::new(congr(1, 7, 6)))),
        );
        assert!(modular.decide_streamed_pair(true).unwrap().0);
    }

    #[test]
    fn streamed_projection_preserves_outer_guards_residues_and_free_inputs() {
        use ConstIntAffineExpr::{Add, Const, Smul, Var};
        use LiaQueryPlan::{Atom, Conj, Disj, Project};
        let trace = IntIndexedTrace::try_new(
            vec![ExactRat::zero()], vec![IntSnapshot::default()], 0,
        ).unwrap();
        let and = |p, q| Conj(Box::new(p), Box::new(q));
        let or = |p, q| Disj(Box::new(p), Box::new(q));
        let pair = |q| Project(Box::new(Project(Box::new(q))));
        let cmp = |op, lhs, rhs| Atom(ConstIntAtom::Cmp { op, lhs, rhs });
        let literal = |x| Const(ExactInt::from_i64(x));
        let lhs = Add(
            Box::new(Smul(ExactInt::from_i64(-3), Box::new(Var(0)))),
            Box::new(Var(1)),
        );
        // x <= -3*z + y <= x+1, with x supplied in the enclosing environment.
        let band = and(
            cmp(CmpOp::Ge, lhs.clone(), Var(2)),
            cmp(CmpOp::Le, lhs, Add(Box::new(Var(2)), Box::new(literal(1)))),
        );
        let odd = Atom(ConstIntAtom::Congr {
            expr: Var(0), modulus: 2, rem: ExactInt::one(),
        });
        let choice = or(odd, cmp(CmpOp::Eq, Var(0), literal(2)));
        let query = pair(and(
            cmp(CmpOp::Eq, Var(1), literal(-2)),
            and(band, choice),
        ));
        let mut saw_true = false;
        let mut saw_false = false;
        for x in -12i64..=12 {
            let env = [ExactInt::from_i64(x)];
            // With y fixed to -2 and |x| <= 12, |z| > 5 cannot meet the band.
            let expected = (-5i64..=5).any(|z| {
                (x..=x + 1).contains(&(-3 * z - 2)) && (z.rem_euclid(2) == 1 || z == 2)
            });
            assert!(project_on_zero_slice(&query, &env).is_none());
            for budget in [0, usize::MAX] {
                assert_eq!(query.eval_project(&trace, 0, &env, budget).unwrap().0, expected,
                    "x = {x}, budget = {budget}");
            }
            saw_true |= expected;
            saw_false |= !expected;
        }
        assert!(saw_true && saw_false);

        // A genuine period error must not be reinterpreted as storage pressure.
        let huge = Smul(ExactInt::from_usize(MAX_LIA_ENUM_PERIOD + 1), Box::new(Var(0)));
        let left = Add(Box::new(huge), Box::new(Var(1)));
        let invalid = pair(and(
            cmp(CmpOp::Ge, left.clone(), literal(-1)),
            cmp(CmpOp::Le, left, literal(1)),
        ));
        assert!(project_on_zero_slice(&invalid, &[]).is_some());
        assert_eq!(invalid.eval_project(&trace, 0, &[], 0),
            Err(LiaCompileError::ModulusPeriodOverflow));
    }

    #[test]
    fn zero_slice_certifies_witnesses_but_never_refutes_the_projection() {
        let cmp = |op, rhs| LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op,
            lhs: ConstIntAffineExpr::Add(
                Box::new(ConstIntAffineExpr::Smul(
                    ExactInt::from_i64(-2),
                    Box::new(ConstIntAffineExpr::Var(0)),
                )),
                Box::new(ConstIntAffineExpr::Var(2)),
            ),
            rhs: ConstIntAffineExpr::Const(ExactInt::from_i64(rhs)),
        });
        let both = |x,y| LiaQueryPlan::Conj(Box::new(x), Box::new(y));
        let pair = |q| LiaQueryPlan::Project(Box::new(LiaQueryPlan::Project(Box::new(q))));
        let run = |q| project_on_zero_slice(&pair(q), &[ExactInt::from_i64(3)]);
        assert!(run(both(cmp(CmpOp::Ge, 1), cmp(CmpOp::Le, 2))).is_some());
        assert!(run(cmp(CmpOp::Eq, 1)).is_some());
        assert!(run(cmp(CmpOp::Eq, 2)).is_none());
        assert!(run(both(cmp(CmpOp::Eq, 1), cmp(CmpOp::Ne, 1))).is_none());
        assert!(run(both(cmp(CmpOp::Gt, 3), cmp(CmpOp::Le, 3))).is_none());
        // The entire projection is satisfiable at y = 1. Its slice at y = 0 is empty.
        let outside = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Var(1),
            rhs: ConstIntAffineExpr::Const(ExactInt::one()),
        });
        assert!(run(outside).is_none());
        assert!(run(LiaQueryPlan::Tp(1)).is_none());
    }

    #[test]
    fn unit_inequality_projection_requires_a_common_unbounded_direction() {
        let cmp = |op| UnitIntFormula::Atom(UnitIntAtom::UnitCmp {
            op,
            g: ConstIntAffineExpr::Var(0),
        });
        let both = |x, y| UnitIntFormula::Conj(Box::new(cmp(x)), Box::new(cmp(y)));
        let lower = both(CmpOp::Gt, CmpOp::Ge);
        let upper = both(CmpOp::Le, CmpOp::Lt);
        assert!(unit_has_unbounded_solution(&lower, MAX_LIA_ENUM_PERIOD));
        assert!(unit_has_unbounded_solution(&upper, 7));
        assert!(!unit_has_unbounded_solution(&lower, MAX_LIA_ENUM_PERIOD + 1));
        assert!(!unit_has_unbounded_solution(&upper, 0));
        assert!(!unit_has_unbounded_solution(&both(CmpOp::Ge, CmpOp::Lt), 7));
        assert!(!unit_has_unbounded_solution(&cmp(CmpOp::Eq), 7));
        let either = UnitIntFormula::Disj(Box::new(upper), Box::new(cmp(CmpOp::Ne)));
        assert!(unit_has_unbounded_solution(&either, 3));
        assert!(!unit_has_unbounded_solution(&UnitIntFormula::Neg(Box::new(either)), 3));
        let congr = UnitIntFormula::Atom(UnitIntAtom::UnitCongr {
            g: ConstIntAffineExpr::Var(0), m: 2, rem: ExactInt::one(),
        });
        assert!(!unit_has_unbounded_solution(&congr, 2));
    }

    #[test]
    fn indexed_admission_eliminates_nested_pivot() {
        let local = ConstIntAffineExpr::Smul(
            ExactInt::from_i64(2),
            Box::new(ConstIntAffineExpr::Var(0)),
        );
        let outer = ConstIntAffineExpr::Smul(
            ExactInt::from_i64(3),
            Box::new(ConstIntAffineExpr::Var(1)),
        );
        let equation = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: local,
            rhs: outer,
        });
        let query = LiaQueryPlan::Project(Box::new(LiaQueryPlan::Project(Box::new(equation))));
        assert!(lia_try_indexed_shapes(&query, &[]).is_some());
        assert!(check_plan_abstract(&query, &mut Vec::new(), 0).is_ok());
        assert!(lia_query_is_wf(&LiaExecutableQuery::Affine(query)));
    }

    #[test]
    fn indexed_admission_carries_relation_rows_across_active_domain_and_projection() {
        let local = ConstIntAffineExpr::Var(0);
        let outer = ConstIntAffineExpr::Var(1);
        let bounded = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Ge,
            lhs: local.clone(),
            rhs: outer.clone(),
        });
        let observed = LiaQueryPlan::Rel {
            rel: "R".into(),
            args: vec![outer, local],
        };
        let query = LiaQueryPlan::Adom(Box::new(LiaQueryPlan::Project(Box::new(
            LiaQueryPlan::Conj(Box::new(bounded), Box::new(observed)),
        ))));
        assert!(lia_try_indexed_shapes(&query, &[]).is_some());
        assert!(check_plan_abstract(&query, &mut Vec::new(), 0).is_ok());
        assert!(lia_query_is_wf(&LiaExecutableQuery::Affine(query)));
    }

    #[test]
    fn indexed_admission_checks_joint_period_before_dropping_projection() {
        let residue = |modulus| LiaQueryPlan::Atom(ConstIntAtom::Congr {
            expr: ConstIntAffineExpr::Var(0),
            modulus,
            rem: ExactInt::zero(),
        });
        let query = LiaQueryPlan::Project(Box::new(LiaQueryPlan::Disj(
            Box::new(residue(127)), Box::new(residue(131)),
        )));
        assert!(lia_try_indexed_shapes(&query, &[]).is_none());
        assert_eq!(
            check_plan_abstract(&query, &mut Vec::new(), 0).err(),
            Some(LiaCompileError::ModulusPeriodOverflow),
        );
        assert!(!lia_query_is_wf(&LiaExecutableQuery::Affine(query)));
    }

    #[test]
    fn parametric_admission_caps_period_only_for_branching_matrices() {
        let atom = |modulus| {
            ParametricLiaMatrix::Atom(ParametricLiaAtom::Congr {
                slope: None,
                intercept: IntPoly::Const(ExactInt::zero()),
                modulus,
                rem: ExactInt::zero(),
            })
        };
        let unary = |modulus| ParametricLiaMatrix::Neg(Box::new(atom(modulus)));
        assert!(!atom(0).is_wf());
        assert!(!unary(0).is_wf());
        assert!(unary(MAX_LIA_ENUM_PERIOD).is_wf());
        assert!(!unary(MAX_LIA_ENUM_PERIOD + 1).is_wf());

        let a = atom(128);
        let b = atom(129);
        assert!(ParametricLiaMatrix::Conj(Box::new(a.clone()), Box::new(b.clone())).is_wf());
        assert!(!ParametricLiaMatrix::Disj(Box::new(a), Box::new(b)).is_wf());

        let huge = ParametricLiaMatrix::Conj(
            Box::new(atom(usize::MAX)),
            Box::new(atom(usize::MAX - 1)),
        );
        assert!(huge.is_wf());
        assert!(!ParametricLiaMatrix::Neg(Box::new(huge)).is_wf());
    }

    #[test]
    fn lia_admission_reports_the_first_malformed_child() {
        let bad_modulus = LiaExecutableQuery::Affine(LiaQueryPlan::Atom(ConstIntAtom::Congr {
            expr: ConstIntAffineExpr::Const(ExactInt::zero()),
            modulus: 0,
            rem: ExactInt::zero(),
        }));
        let bad_interval = LiaExecutableQuery::Prev(
            Interval {
                left: ExactRat::Small { num: 1, den: 0 },
                left_open: false,
                right: RightBound::Finite(ExactRat::zero()),
                right_open: false,
            },
            Box::new(LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0))),
        );
        let modulus_first = LiaExecutableQuery::Conj(
            Box::new(bad_modulus.clone()),
            Box::new(bad_interval.clone()),
        );
        assert_eq!(check_exec_abstract(&modulus_first), Err(LiaCompileError::InvalidModulus));
        let interval_first =
            LiaExecutableQuery::Conj(Box::new(bad_interval), Box::new(bad_modulus));
        assert_eq!(check_exec_abstract(&interval_first), Err(LiaCompileError::MalformedInterval));
    }

    #[test]
    fn clone_int_snapshot_isolates_mutations() {
        let mut original = IntSnapshot::new();
        original.insert("R", vec![vec![ExactInt::one()]]);
        let mut cloned = clone_int_snapshot(&original);
        assert_eq!(cloned, original);

        cloned.insert("R", vec![vec![ExactInt::zero()]]);
        original.insert("S", vec![Vec::new()]);
        assert_eq!(original.tuples_for("R"), &[vec![ExactInt::one()]]);
        assert_eq!(cloned.tuples_for("R"), &[vec![ExactInt::zero()]]);
        assert!(cloned.tuples_for("S").is_empty());
    }

    #[test]
    fn internal_major1_cancellation_in_project_and_minor5_deep_add_disj() {
        let trace = IntIndexedTrace::try_new(
            vec![ExactRat::zero()],
            vec![IntSnapshot::default()],
            0,
        )
        .unwrap();

        // Major #1: K(z) = i128::MAX*z + z and 2*(i128::MAX*z) cancel cleanly on lhs - rhs.
        let k_z = ConstIntAffineExpr::Add(
            Box::new(ConstIntAffineExpr::Smul(
                ExactInt::from_i128(i128::MAX),
                Box::new(ConstIntAffineExpr::Var(0)),
            )),
            Box::new(ConstIntAffineExpr::Var(0)),
        );
        let double_max_z = ConstIntAffineExpr::Smul(
            ExactInt::from_i64(2),
            Box::new(ConstIntAffineExpr::Smul(
                ExactInt::from_i128(i128::MAX),
                Box::new(ConstIntAffineExpr::Var(0)),
            )),
        );
        for expr in [k_z, double_max_z] {
            let raw_plan = LiaQueryPlan::Project(Box::new(LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: expr.clone(),
                rhs: expr,
            })));
            assert!(raw_plan.is_wf());
            let plan = LiaCTRAPlan {
                body: LiaExecutableQuery::Affine(raw_plan),
                past: ExactRat::zero(),
                future: ExactRat::zero(),
            };
            assert!(plan.is_wf());
            assert_eq!(try_eval_lia_plan(&plan, &trace, 0, &[]), Ok(true));
            assert!(eval_lia_plan(&plan, &trace, 0, &[]));
        }

        // Minor #5: 2048-deep Add(1, ... + x) in left-nested 2048 Disj(_, atom_deep)
        // under direct `subst_scaled_var0` runs strictly linearly without quadratic Add traversals.
        let mut deep_add = ConstIntAffineExpr::Var(1);
        for _ in 0..2048 {
            deep_add = ConstIntAffineExpr::Add(
                Box::new(ConstIntAffineExpr::Const(ExactInt::one())),
                Box::new(deep_add),
            );
        }
        let deep_atom = QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Ge,
            lhs: deep_add,
            rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
        });
        let false_atom = QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Lt,
            lhs: ConstIntAffineExpr::Var(0),
            rhs: ConstIntAffineExpr::Var(0),
        });
        let mut left_disj = deep_atom.clone();
        for _ in 0..2048 {
            left_disj = QFIntFormula::Disj(Box::new(left_disj), Box::new(false_atom.clone()));
        }
        let substituted = QFIntFormula::subst_scaled_var0(
            &left_disj,
            1,
            &ExactInt::one(),
            &ConstIntAffineExpr::Var(0),
        )
        .unwrap();
        assert_eq!(substituted.eval_int(&[ExactInt::from_i64(0)]), Some(true));
        assert_eq!(substituted.eval_int(&[ExactInt::from_i64(-3000)]), Some(false));
    }

    #[test]
    fn internal_lia_eval_local_rejects_malformed_trace_and_plan_without_panic() {
        let valid_trace = IntIndexedTrace::try_new(
            vec![ExactRat::zero()],
            vec![IntSnapshot::default()],
            0,
        )
        .unwrap();
        let forged_bad_trace = IntIndexedTrace {
            range: None,
            ts: vec![ExactRat::Small { num: 1, den: 0 }],
            snapshots: vec![IntSnapshot::default()],
            base_idx: 0,
        };
        let forged_empty_ts = IntIndexedTrace {
            range: None,
            ts: vec![],
            snapshots: vec![IntSnapshot::default()],
            base_idx: 0,
        };
        let valid_plan = LiaQueryPlan::Tp(0);
        assert_eq!(
            valid_plan.eval_local(&forged_bad_trace, 0, &[]),
            Err(LiaCompileError::MalformedInterval)
        );
        assert_eq!(
            valid_plan.eval_local(&forged_empty_ts, 0, &[]),
            Err(LiaCompileError::MalformedInterval)
        );
        assert_eq!(
            valid_plan.eval_local(&valid_trace, 1, &[]),
            Err(LiaCompileError::MalformedInterval)
        );

        let valid_lia_plan = compile_lia(&IntFormula::Tp(0)).unwrap();
        assert_eq!(
            try_eval_lia_plan_trace(&valid_lia_plan, &forged_bad_trace, &[ExactInt::zero()]),
            Err(LiaEvalError::MalformedTrace)
        );
        assert_eq!(
            try_eval_lia_plan_trace(&valid_lia_plan, &valid_trace, &[]),
            Err(LiaEvalError::MalformedEnv)
        );
        let bad_iv = Interval {
            left: ExactRat::Small { num: 1, den: 0 },
            left_open: false,
            right: RightBound::Finite(ExactRat::zero()),
            right_open: false,
        };
        let tampered_lia = LiaCTRAPlan {
            body: LiaExecutableQuery::Prev(
                bad_iv,
                Box::new(LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0))),
            ),
            past: ExactRat::zero(),
            future: ExactRat::zero(),
        };
        assert_eq!(
            try_eval_lia_plan_trace(&tampered_lia, &valid_trace, &[ExactInt::zero()]),
            Err(LiaEvalError::InvalidPlan)
        );
    }

    #[test]
    fn internal_elim_int_node_and_kind_32768_clone_debug_drop_on_2mib_stack() {
        let handle = std::thread::Builder::new()
            .name("elim_int_32768".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                let leaf = ElimIntNode {
                    has_var0: false,
                    const_val: Some(true),
                    kind: ElimIntKind::Other(QFIntFormula::verum()),
                };
                let shallow_kind = ElimIntKind::Disj(Box::new(leaf.clone()), Box::new(leaf.clone()));
                let s_shallow = format!("{shallow_kind:?}");
                assert!(s_shallow.starts_with("Disj(ElimIntNode {"));

                let mut node = leaf.clone();
                for _ in 0..DEPTH {
                    node = ElimIntNode {
                        has_var0: false,
                        const_val: None,
                        kind: ElimIntKind::Conj(Box::new(leaf.clone()), Box::new(node)),
                    };
                }
                let node_cloned = node.clone();
                let s_node = format!("{node_cloned:?}");
                assert!(s_node.starts_with("ElimIntNode {"));
                drop(s_node);

                let kind_direct = ElimIntKind::Disj(Box::new(node_cloned), Box::new(leaf));
                let kind_cloned = kind_direct.clone();
                let s_kind = format!("{kind_cloned:?}");
                assert!(s_kind.starts_with("Disj("));
                drop(s_kind);
                drop(kind_cloned);
                drop(kind_direct);
                drop(node);
            })
            .expect("spawn elim_int_32768 thread");
        handle.join().expect("elim_int_32768 thread panicked");
    }
}
