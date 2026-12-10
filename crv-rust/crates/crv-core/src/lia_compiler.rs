//! Trace-independent Presburger (`IntFormula`) RQC compiler (`compile_lia`) and
//! window-local evaluator (`eval_lia_plan`), corresponding 1-to-1 to
//! `formalization/crv-lean/CrvBlock5/{LiaSymbolicElim,LiaCompiler}.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use vstd::prelude::*;

use crate::formula::{
    HorizonPair, VarId, VarRenameError, horizon_add, horizon_max, interval_upper_span,
    var_req_at_depth,
};
use crate::int_num::{ExactInt, lcm_checked_usize};
use crate::interval::{Interval, RightBound};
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
use crate::trace::{
    lemma_rat_add_window_bounds, lemma_rat_sub_window_bounds, monotone_times_spec,
};

/// Integer arithmetic polynomial over integer-valued variables (`CRV.IntPoly`).
pub enum IntPoly {
    Const(ExactInt),
    Var(VarId),
    Add(Box<IntPoly>, Box<IntPoly>),
    Sub(Box<IntPoly>, Box<IntPoly>),
    Mul(Box<IntPoly>, Box<IntPoly>),
}

impl Drop for IntPoly {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &IntPoly) -> bool {
            matches!(n, IntPoly::Const(_) | IntPoly::Var(_))
        }
        #[inline]
        fn all_children_leaves(n: &IntPoly) -> bool {
            match n {
                IntPoly::Const(_) | IntPoly::Var(_) => true,
                IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => {
                    is_leaf(a) && is_leaf(b)
                }
            }
        }
        #[inline]
        fn drain(n: &mut IntPoly, stack: &mut Vec<IntPoly>) {
            match n {
                IntPoly::Const(_) | IntPoly::Var(_) => {}
                IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) => {
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b.as_mut(), IntPoly::Var(0)));
                    }
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a.as_mut(), IntPoly::Var(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<IntPoly> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for IntPoly {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a IntPoly),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    IntPoly::Const(c) => f.debug_tuple("Const").field(c).finish()?,
                    IntPoly::Var(v) => f.debug_tuple("Var").field(v).finish()?,
                    IntPoly::Add(a, b) => {
                        f.write_str("Add(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    IntPoly::Sub(a, b) => {
                        f.write_str("Sub(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    IntPoly::Mul(a, b) => {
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

impl Clone for IntPoly {
    fn clone(&self) -> Self {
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
                    IntPoly::Var(v) => vals.push(IntPoly::Var(*v)),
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
        vals.pop().unwrap()
    }
}

impl PartialEq for IntPoly {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (IntPoly::Const(a), IntPoly::Const(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (IntPoly::Var(a), IntPoly::Var(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (IntPoly::Add(a1, b1), IntPoly::Add(a2, b2))
                | (IntPoly::Sub(a1, b1), IntPoly::Sub(a2, b2))
                | (IntPoly::Mul(a1, b1), IntPoly::Mul(a2, b2)) => {
                    stack.push((b1, b2));
                    stack.push((a1, a2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for IntPoly {}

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
        if env.len() < self.min_env_len() {
            return None;
        }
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
                    IntPoly::Var(v) => vals.push(env.get(*v)?.clone()),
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

/// Integer snapshot at one timepoint (`IntIndexedTrace` row store).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct IntSnapshot {
    pub(crate) relations: Vec<(String, Vec<Vec<ExactInt>>)>,
}

impl IntSnapshot {
    pub fn new() -> Self {
        Self {
            relations: Vec::new(),
        }
    }

    pub fn relations(&self) -> &[(String, Vec<Vec<ExactInt>>)] {
        &self.relations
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

    pub fn try_insert(
        &mut self,
        rel: impl Into<String>,
        tuples: Vec<Vec<ExactInt>>,
    ) -> Result<(), &'static str> {
        self.insert(rel, tuples);
        Ok(())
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

impl Drop for IntFormula {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &IntFormula) -> bool {
            matches!(
                n,
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_)
            )
        }
        #[inline]
        fn all_children_leaves(n: &IntFormula) -> bool {
            match n {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p)
                | IntFormula::ExAdom(p)
                | IntFormula::ExZ(p) => is_leaf(p),
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut IntFormula, stack: &mut Vec<IntFormula>) {
            match n {
                IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {}
                IntFormula::Neg(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p)
                | IntFormula::ExAdom(p)
                | IntFormula::ExZ(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), IntFormula::Tp(0)));
                    }
                }
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), IntFormula::Tp(0)));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), IntFormula::Tp(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<IntFormula> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for IntFormula {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a IntFormula),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    IntFormula::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    IntFormula::Rel { rel, args } => f
                        .debug_struct("Rel")
                        .field("rel", rel)
                        .field("args", args)
                        .finish()?,
                    IntFormula::Tp(v) => f.debug_tuple("Tp").field(v).finish()?,
                    IntFormula::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Prev(iv, p) => {
                        write!(f, "Prev({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Once(iv, p) => {
                        write!(f, "Once({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Since(iv, p, q) => {
                        write!(f, "Since({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Next(iv, p) => {
                        write!(f, "Next({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Eventually(iv, p) => {
                        write!(f, "Eventually({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::Until(iv, p, q) => {
                        write!(f, "Until({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::ExAdom(p) => {
                        f.write_str("ExAdom(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    IntFormula::ExZ(p) => {
                        f.write_str("ExZ(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
}

impl PartialEq for IntFormula {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (IntFormula::Atom(a), IntFormula::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (
                    IntFormula::Rel { rel: r1, args: a1 },
                    IntFormula::Rel { rel: r2, args: a2 },
                ) => {
                    if r1 != r2 || a1 != a2 {
                        return false;
                    }
                }
                (IntFormula::Tp(a), IntFormula::Tp(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (IntFormula::Neg(p1), IntFormula::Neg(p2))
                | (IntFormula::ExAdom(p1), IntFormula::ExAdom(p2))
                | (IntFormula::ExZ(p1), IntFormula::ExZ(p2)) => stack.push((p1, p2)),
                (IntFormula::Conj(p1, q1), IntFormula::Conj(p2, q2))
                | (IntFormula::Disj(p1, q1), IntFormula::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                (IntFormula::Prev(i1, p1), IntFormula::Prev(i2, p2))
                | (IntFormula::Once(i1, p1), IntFormula::Once(i2, p2))
                | (IntFormula::Next(i1, p1), IntFormula::Next(i2, p2))
                | (IntFormula::Eventually(i1, p1), IntFormula::Eventually(i2, p2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((p1, p2));
                }
                (IntFormula::Since(i1, p1, q1), IntFormula::Since(i2, p2, q2))
                | (IntFormula::Until(i1, p1, q1), IntFormula::Until(i2, p2, q2)) => {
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

impl Eq for IntFormula {}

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

impl Clone for IntFormula {
    fn clone(&self) -> Self {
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
                    vals.push(IntFormula::ExZ(Box::new(p)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

pub enum ConstIntAffineExpr {
    Const(ExactInt),
    Var(VarId),
    Add(Box<ConstIntAffineExpr>, Box<ConstIntAffineExpr>),
    Sub(Box<ConstIntAffineExpr>, Box<ConstIntAffineExpr>),
    Smul(ExactInt, Box<ConstIntAffineExpr>),
}

impl Drop for ConstIntAffineExpr {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &ConstIntAffineExpr) -> bool {
            matches!(
                n,
                ConstIntAffineExpr::Const(_) | ConstIntAffineExpr::Var(_)
            )
        }
        #[inline]
        fn all_children_leaves(n: &ConstIntAffineExpr) -> bool {
            match n {
                ConstIntAffineExpr::Const(_) | ConstIntAffineExpr::Var(_) => true,
                ConstIntAffineExpr::Add(a, b) | ConstIntAffineExpr::Sub(a, b) => {
                    is_leaf(a) && is_leaf(b)
                }
                ConstIntAffineExpr::Smul(_, a) => is_leaf(a),
            }
        }
        #[inline]
        fn drain(n: &mut ConstIntAffineExpr, stack: &mut Vec<ConstIntAffineExpr>) {
            match n {
                ConstIntAffineExpr::Const(_) | ConstIntAffineExpr::Var(_) => {}
                ConstIntAffineExpr::Add(a, b) | ConstIntAffineExpr::Sub(a, b) => {
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b.as_mut(), ConstIntAffineExpr::Var(0)));
                    }
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a.as_mut(), ConstIntAffineExpr::Var(0)));
                    }
                }
                ConstIntAffineExpr::Smul(_, a) => {
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a.as_mut(), ConstIntAffineExpr::Var(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<ConstIntAffineExpr> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for ConstIntAffineExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a ConstIntAffineExpr),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    ConstIntAffineExpr::Const(c) => f.debug_tuple("Const").field(c).finish()?,
                    ConstIntAffineExpr::Var(v) => f.debug_tuple("Var").field(v).finish()?,
                    ConstIntAffineExpr::Add(a, b) => {
                        f.write_str("Add(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    ConstIntAffineExpr::Sub(a, b) => {
                        f.write_str("Sub(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    ConstIntAffineExpr::Smul(c, a) => {
                        write!(f, "Smul({c:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(a));
                    }
                },
            }
        }
        Ok(())
    }
}

impl PartialEq for ConstIntAffineExpr {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (ConstIntAffineExpr::Const(a), ConstIntAffineExpr::Const(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ConstIntAffineExpr::Var(a), ConstIntAffineExpr::Var(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ConstIntAffineExpr::Add(a1, b1), ConstIntAffineExpr::Add(a2, b2))
                | (ConstIntAffineExpr::Sub(a1, b1), ConstIntAffineExpr::Sub(a2, b2)) => {
                    stack.push((b1, b2));
                    stack.push((a1, a2));
                }
                (ConstIntAffineExpr::Smul(c1, a1), ConstIntAffineExpr::Smul(c2, a2)) => {
                    if c1 != c2 {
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

impl Eq for ConstIntAffineExpr {}

impl Clone for ConstIntAffineExpr {
    fn clone(&self) -> Self {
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
                    ConstIntAffineExpr::Var(v) => vals.push(ConstIntAffineExpr::Var(*v)),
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
                    vals.push(ConstIntAffineExpr::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(ConstIntAffineExpr::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitSmul(c) => {
                    let a = vals.pop().unwrap();
                    vals.push(ConstIntAffineExpr::Smul(c, Box::new(a)));
                }
            }
        }
        vals.pop().unwrap()
    }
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
        if env.len() < self.min_env_len() {
            return None;
        }
        let mut acc = BigInt::from(0);
        let mut stack = vec![(self, BigInt::from(1))];
        while let Some((node, scale)) = stack.pop() {
            if scale.is_zero() {
                continue;
            }
            match node {
                ConstIntAffineExpr::Const(c) => acc += scale * c.to_bigint(),
                ConstIntAffineExpr::Var(v) => {
                    let val = env.get(*v)?;
                    acc += scale * val.to_bigint();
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
        Some(ExactInt::from_bigint(acc))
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
        if !self.is_wf() || env.len() < self.min_env_len() {
            return None;
        }
        match self {
            ConstIntAtom::Cmp { op, lhs, rhs } => {
                Some(cmp_eval_int(*op, &lhs.eval_int(env)?, &rhs.eval_int(env)?))
            }
            ConstIntAtom::Congr { expr, modulus, rem } => {
                let m = ExactInt::from_usize(*modulus);
                let (_, r1) = expr.eval_int(env)?.div_rem_euclid_pos(&m);
                let (_, r2) = rem.div_rem_euclid_pos(&m);
                Some(r1.eq_int(&r2))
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

impl Drop for QFIntFormula {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &QFIntFormula) -> bool {
            matches!(n, QFIntFormula::Atom(_))
        }
        #[inline]
        fn all_children_leaves(n: &QFIntFormula) -> bool {
            match n {
                QFIntFormula::Atom(_) => true,
                QFIntFormula::Neg(p) => is_leaf(p),
                QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut QFIntFormula, stack: &mut Vec<QFIntFormula>) {
            match n {
                QFIntFormula::Atom(_) => {}
                QFIntFormula::Neg(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_qf_int_leaf()));
                    }
                }
                QFIntFormula::Conj(p, q) | QFIntFormula::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), trivial_qf_int_leaf()));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_qf_int_leaf()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<QFIntFormula> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for QFIntFormula {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a QFIntFormula),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    QFIntFormula::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    QFIntFormula::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QFIntFormula::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    QFIntFormula::Disj(p, q) => {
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

impl PartialEq for QFIntFormula {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (QFIntFormula::Atom(a), QFIntFormula::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (QFIntFormula::Neg(p1), QFIntFormula::Neg(p2)) => stack.push((p1, p2)),
                (QFIntFormula::Conj(p1, q1), QFIntFormula::Conj(p2, q2))
                | (QFIntFormula::Disj(p1, q1), QFIntFormula::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for QFIntFormula {}

impl Clone for QFIntFormula {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => vals.push(QFIntFormula::Atom(a.clone())),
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
                    vals.push(QFIntFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFIntFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFIntFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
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

enum UnitIntFormula {
    Atom(UnitIntAtom),
    Neg(Box<UnitIntFormula>),
    Conj(Box<UnitIntFormula>, Box<UnitIntFormula>),
    Disj(Box<UnitIntFormula>, Box<UnitIntFormula>),
}

fn trivial_unit_int_leaf() -> UnitIntFormula {
    UnitIntFormula::Atom(UnitIntAtom::FreeCmp {
        op: CmpOp::Eq,
        g: ConstIntAffineExpr::Var(0),
    })
}

impl Drop for UnitIntFormula {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &UnitIntFormula) -> bool {
            matches!(n, UnitIntFormula::Atom(_))
        }
        #[inline]
        fn all_children_leaves(n: &UnitIntFormula) -> bool {
            match n {
                UnitIntFormula::Atom(_) => true,
                UnitIntFormula::Neg(p) => is_leaf(p),
                UnitIntFormula::Conj(p, q) | UnitIntFormula::Disj(p, q) => {
                    is_leaf(p) && is_leaf(q)
                }
            }
        }
        #[inline]
        fn drain(n: &mut UnitIntFormula, stack: &mut Vec<UnitIntFormula>) {
            match n {
                UnitIntFormula::Atom(_) => {}
                UnitIntFormula::Neg(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_unit_int_leaf()));
                    }
                }
                UnitIntFormula::Conj(p, q) | UnitIntFormula::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), trivial_unit_int_leaf()));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_unit_int_leaf()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<UnitIntFormula> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for UnitIntFormula {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a UnitIntFormula),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    UnitIntFormula::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    UnitIntFormula::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    UnitIntFormula::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    UnitIntFormula::Disj(p, q) => {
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

impl Clone for UnitIntFormula {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a UnitIntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<UnitIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    UnitIntFormula::Atom(a) => vals.push(UnitIntFormula::Atom(a.clone())),
                    UnitIntFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    UnitIntFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    UnitIntFormula::Disj(p, q) => {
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
        vals.pop().unwrap()
    }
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

    fn period(&self) -> Option<usize> {
        let mut acc = 1usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                UnitIntFormula::Atom(UnitIntAtom::UnitCongr { m, .. }) => {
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

    fn symbolic_elim_1_core_norm(norm: QFIntFormula) -> Result<QFIntFormula, LiaCompileError> {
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
        let div_cond = UnitIntFormula::Atom(UnitIntAtom::UnitCongr {
            g: ConstIntAffineExpr::Const(ExactInt::zero()),
            m: lcm_coeff,
            rem: ExactInt::zero(),
        });
        let psi = UnitIntFormula::Conj(Box::new(div_cond), Box::new(scaled));
        let period = psi
            .period()
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        if period > MAX_LIA_ENUM_PERIOD {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        let period_p1 = period
            .checked_add(1)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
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
        let cuts_p1 = cuts
            .len()
            .checked_add(1)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let _ = cuts_p1
            .checked_mul(period_p1)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;

        let twice_period = period
            .checked_mul(2)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let twice_period_p1 = twice_period
            .checked_add(1)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let cuts_cap = cuts
            .len()
            .checked_mul(twice_period_p1)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let total_cap = period
            .checked_add(cuts_cap)
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        let byte_cap = total_cap
            .checked_mul(std::mem::size_of::<QFIntFormula>())
            .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
        if byte_cap > isize::MAX as usize {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }

        let mut disjuncts = Vec::new();
        disjuncts
            .try_reserve_exact(total_cap)
            .map_err(|_| LiaCompileError::ModulusPeriodOverflow)?;
        for r in 0..period {
            let t = ConstIntAffineExpr::Const(ExactInt::from_usize(r));
            let sub = psi.subst(&t);
            match sub.as_const_bool_shallow() {
                Some(true) => return Ok(QFIntFormula::verum()),
                Some(false) => {}
                None => disjuncts.push(sub),
            }
        }
        let m_int = ExactInt::from_usize(period);
        for g in &cuts {
            for k in 0..=twice_period {
                let delta = ExactInt::from_usize(k).sub(&m_int);
                let t = ConstIntAffineExpr::add_s(g.clone(), ConstIntAffineExpr::Const(delta));
                let sub = psi.subst(&t);
                match sub.as_const_bool_shallow() {
                    Some(true) => return Ok(QFIntFormula::verum()),
                    Some(false) => {}
                    None => disjuncts.push(sub),
                }
            }
        }
        Ok(or_all_int(disjuncts.into_iter()))
    }

    fn symbolic_elim_1_norm(norm: QFIntFormula) -> Result<QFIntFormula, LiaCompileError> {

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
                                let dep_elim = Self::symbolic_elim_1_core_norm(only.into_qf())?;
                                vals.push(qf_conj_folded(free_guard, dep_elim));
                            } else {
                                let core = and_all_int(
                                    dep_factors.into_iter().map(ElimIntNode::into_qf),
                                );
                                let dep_elim = Self::symbolic_elim_1_core_norm(core)?;
                                vals.push(qf_conj_folded(free_guard, dep_elim));
                            }
                        }
                        ElimIntKind::Other(raw) => {
                            let taken = std::mem::replace(raw, trivial_qf_int_leaf());
                            vals.push(Self::symbolic_elim_1_core_norm(taken)?);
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
        Self::symbolic_elim_1_norm(norm)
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

impl Drop for ElimIntNode {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &ElimIntNode) -> bool {
            matches!(n.kind, ElimIntKind::Other(_))
        }
        #[inline]
        fn all_children_leaves(n: &ElimIntNode) -> bool {
            match &n.kind {
                ElimIntKind::Other(_) => true,
                ElimIntKind::Conj(a, b) | ElimIntKind::Disj(a, b) => is_leaf(a) && is_leaf(b),
            }
        }
        #[inline]
        fn drain(n: &mut ElimIntNode, stack: &mut Vec<ElimIntNode>) {
            match &mut n.kind {
                ElimIntKind::Other(_) => {}
                ElimIntKind::Conj(a, b) | ElimIntKind::Disj(a, b) => {
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b.as_mut(), ElimIntNode::dummy()));
                    }
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a.as_mut(), ElimIntNode::dummy()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl Drop for ElimIntKind {
    fn drop(&mut self) {
        let mut stack: Vec<ElimIntNode> = Vec::new();
        match self {
            ElimIntKind::Other(_) => return,
            ElimIntKind::Conj(a, b) | ElimIntKind::Disj(a, b) => {
                stack.push(std::mem::replace(b.as_mut(), ElimIntNode::dummy()));
                stack.push(std::mem::replace(a.as_mut(), ElimIntNode::dummy()));
            }
        }
        while let Some(mut node) = stack.pop() {
            match &mut node.kind {
                ElimIntKind::Other(_) => {}
                ElimIntKind::Conj(a, b) | ElimIntKind::Disj(a, b) => {
                    stack.push(std::mem::replace(b.as_mut(), ElimIntNode::dummy()));
                    stack.push(std::mem::replace(a.as_mut(), ElimIntNode::dummy()));
                }
            }
        }
    }
}

impl Clone for ElimIntNode {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a ElimIntNode),
            ExitConj {
                has_var0: bool,
                const_val: Option<bool>,
            },
            ExitDisj {
                has_var0: bool,
                const_val: Option<bool>,
            },
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ElimIntNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match &node.kind {
                    ElimIntKind::Other(qf) => vals.push(ElimIntNode {
                        has_var0: node.has_var0,
                        const_val: node.const_val,
                        kind: ElimIntKind::Other(qf.clone()),
                    }),
                    ElimIntKind::Conj(a, b) => {
                        ops.push(Op::ExitConj {
                            has_var0: node.has_var0,
                            const_val: node.const_val,
                        });
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ElimIntKind::Disj(a, b) => {
                        ops.push(Op::ExitDisj {
                            has_var0: node.has_var0,
                            const_val: node.const_val,
                        });
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitConj {
                    has_var0,
                    const_val,
                } => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(ElimIntNode {
                        has_var0,
                        const_val,
                        kind: ElimIntKind::Conj(Box::new(a), Box::new(b)),
                    });
                }
                Op::ExitDisj {
                    has_var0,
                    const_val,
                } => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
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
}

impl Clone for ElimIntKind {
    fn clone(&self) -> Self {
        match self {
            ElimIntKind::Other(qf) => ElimIntKind::Other(qf.clone()),
            ElimIntKind::Conj(a, b) => {
                ElimIntKind::Conj(Box::new((**a).clone()), Box::new((**b).clone()))
            }
            ElimIntKind::Disj(a, b) => {
                ElimIntKind::Disj(Box::new((**a).clone()), Box::new((**b).clone()))
            }
        }
    }
}

enum ElimIntDbgTok<'a> {
    EnterNode(&'a ElimIntNode),
    EnterKind(&'a ElimIntKind),
    Str(&'static str),
    WriteLeaf(&'a QFIntFormula),
}

fn fmt_elim_int_loop(f: &mut fmt::Formatter<'_>, init: ElimIntDbgTok<'_>) -> fmt::Result {
    let mut stack = vec![init];
    while let Some(tok) = stack.pop() {
        match tok {
            ElimIntDbgTok::Str(s) => f.write_str(s)?,
            ElimIntDbgTok::WriteLeaf(qf) => write!(f, "Other({qf:?})")?,
            ElimIntDbgTok::EnterNode(node) => {
                write!(
                    f,
                    "ElimIntNode {{ has_var0: {:?}, const_val: {:?}, kind: ",
                    node.has_var0, node.const_val
                )?;
                stack.push(ElimIntDbgTok::Str(" }"));
                stack.push(ElimIntDbgTok::EnterKind(&node.kind));
            }
            ElimIntDbgTok::EnterKind(kind) => match kind {
                ElimIntKind::Other(qf) => stack.push(ElimIntDbgTok::WriteLeaf(qf)),
                ElimIntKind::Conj(a, b) => {
                    f.write_str("Conj(")?;
                    stack.push(ElimIntDbgTok::Str(")"));
                    stack.push(ElimIntDbgTok::EnterNode(b));
                    stack.push(ElimIntDbgTok::Str(", "));
                    stack.push(ElimIntDbgTok::EnterNode(a));
                }
                ElimIntKind::Disj(a, b) => {
                    f.write_str("Disj(")?;
                    stack.push(ElimIntDbgTok::Str(")"));
                    stack.push(ElimIntDbgTok::EnterNode(b));
                    stack.push(ElimIntDbgTok::Str(", "));
                    stack.push(ElimIntDbgTok::EnterNode(a));
                }
            },
        }
    }
    Ok(())
}

impl fmt::Debug for ElimIntNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_elim_int_loop(f, ElimIntDbgTok::EnterNode(self))
    }
}

impl fmt::Debug for ElimIntKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_elim_int_loop(f, ElimIntDbgTok::EnterKind(self))
    }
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

#[derive(Debug, Clone)]
struct ParamIntSplit {
    slope: Option<IntPoly>,
    intercept: IntPoly,
}

impl ParamIntSplit {
    fn decompose(p: &IntPoly) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a IntPoly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<ParamIntSplit> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntPoly::Const(c) => vals.push(ParamIntSplit {
                        slope: None,
                        intercept: IntPoly::Const(c.clone()),
                    }),
                    IntPoly::Var(0) => vals.push(ParamIntSplit {
                        slope: Some(IntPoly::Const(ExactInt::one())),
                        intercept: IntPoly::Const(ExactInt::zero()),
                    }),
                    IntPoly::Var(k) => vals.push(ParamIntSplit {
                        slope: None,
                        intercept: IntPoly::Var(*k - 1),
                    }),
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
                    let sb = vals.pop().unwrap();
                    let sa = vals.pop().unwrap();
                    let slope = match (sa.slope, sb.slope) {
                        (None, None) => None,
                        (Some(p), None) | (None, Some(p)) => Some(p),
                        (Some(p), Some(q)) => Some(IntPoly::Add(Box::new(p), Box::new(q))),
                    };
                    vals.push(ParamIntSplit {
                        slope,
                        intercept: IntPoly::Add(Box::new(sa.intercept), Box::new(sb.intercept)),
                    });
                }
                Op::ExitSub => {
                    let sb = vals.pop().unwrap();
                    let sa = vals.pop().unwrap();
                    let slope = match (sa.slope, sb.slope) {
                        (None, None) => None,
                        (Some(p), None) => Some(p),
                        (None, Some(q)) => Some(IntPoly::Sub(
                            Box::new(IntPoly::Const(ExactInt::zero())),
                            Box::new(q),
                        )),
                        (Some(p), Some(q)) => Some(IntPoly::Sub(Box::new(p), Box::new(q))),
                    };
                    vals.push(ParamIntSplit {
                        slope,
                        intercept: IntPoly::Sub(Box::new(sa.intercept), Box::new(sb.intercept)),
                    });
                }
                Op::ExitMul => {
                    let sb = vals.pop().unwrap();
                    let sa = vals.pop().unwrap();
                    match (sa.slope, sb.slope) {
                        (Some(_), Some(_)) => return None,
                        (None, Some(qb)) => vals.push(ParamIntSplit {
                            slope: Some(IntPoly::Mul(Box::new(sa.intercept.clone()), Box::new(qb))),
                            intercept: IntPoly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                        }),
                        (None, None) => vals.push(ParamIntSplit {
                            slope: None,
                            intercept: IntPoly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                        }),
                        (Some(qa), None) => vals.push(ParamIntSplit {
                            slope: Some(IntPoly::Mul(Box::new(sb.intercept.clone()), Box::new(qa))),
                            intercept: IntPoly::Mul(Box::new(sb.intercept), Box::new(sa.intercept)),
                        }),
                    }
                }
            }
        }
        vals.pop()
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
        if env.len() < self.min_env_len() {
            return None;
        }
        match self {
            ParametricLiaAtom::Cmp { slope, bound, op } => Some(BoolLIA::Cmp(LinearIntAtom1D {
                a: match slope.as_ref() {
                    Some(p) => p.eval_int(env)?,
                    None => ExactInt::zero(),
                },
                b: bound.eval_int(env)?,
                op: *op,
            })),
            ParametricLiaAtom::Congr {
                slope,
                intercept,
                modulus,
                rem,
            } => Some(BoolLIA::Congr(CongrIntAtom1D {
                a: match slope.as_ref() {
                    Some(p) => p.eval_int(env)?,
                    None => ExactInt::zero(),
                },
                b: intercept.eval_int(env)?,
                modulus: *modulus,
                rem: rem.clone(),
            })),
        }
    }
}

pub enum ParametricLiaMatrix {
    Atom(ParametricLiaAtom),
    Neg(Box<ParametricLiaMatrix>),
    Conj(Box<ParametricLiaMatrix>, Box<ParametricLiaMatrix>),
    Disj(Box<ParametricLiaMatrix>, Box<ParametricLiaMatrix>),
}

fn trivial_parametric_lia_leaf() -> ParametricLiaMatrix {
    ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp {
        slope: None,
        bound: IntPoly::Var(0),
        op: CmpOp::Eq,
    })
}

impl Drop for ParametricLiaMatrix {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &ParametricLiaMatrix) -> bool {
            matches!(n, ParametricLiaMatrix::Atom(_))
        }
        #[inline]
        fn all_children_leaves(n: &ParametricLiaMatrix) -> bool {
            match n {
                ParametricLiaMatrix::Atom(_) => true,
                ParametricLiaMatrix::Neg(p) => is_leaf(p),
                ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) => {
                    is_leaf(p) && is_leaf(q)
                }
            }
        }
        #[inline]
        fn drain(n: &mut ParametricLiaMatrix, stack: &mut Vec<ParametricLiaMatrix>) {
            match n {
                ParametricLiaMatrix::Atom(_) => {}
                ParametricLiaMatrix::Neg(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_parametric_lia_leaf()));
                    }
                }
                ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), trivial_parametric_lia_leaf()));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_parametric_lia_leaf()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<ParametricLiaMatrix> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for ParametricLiaMatrix {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a ParametricLiaMatrix),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    ParametricLiaMatrix::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    ParametricLiaMatrix::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ParametricLiaMatrix::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    ParametricLiaMatrix::Disj(p, q) => {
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

impl Clone for ParametricLiaMatrix {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a ParametricLiaMatrix),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ParametricLiaMatrix> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ParametricLiaMatrix::Atom(a) => vals.push(ParametricLiaMatrix::Atom(a.clone())),
                    ParametricLiaMatrix::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    ParametricLiaMatrix::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ParametricLiaMatrix::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(ParametricLiaMatrix::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricLiaMatrix::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricLiaMatrix::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for ParametricLiaMatrix {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (ParametricLiaMatrix::Atom(a), ParametricLiaMatrix::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ParametricLiaMatrix::Neg(p1), ParametricLiaMatrix::Neg(p2)) => stack.push((p1, p2)),
                (ParametricLiaMatrix::Conj(p1, q1), ParametricLiaMatrix::Conj(p2, q2))
                | (ParametricLiaMatrix::Disj(p1, q1), ParametricLiaMatrix::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for ParametricLiaMatrix {}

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

    fn collect_moduli_and_cmp_count(&self, lcm_mod: &mut BigInt, cmp_count: &mut usize) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp { .. }) => {
                    if let Some(next) = cmp_count.checked_add(1) {
                        *cmp_count = next;
                    } else {
                        return false;
                    }
                }
                ParametricLiaMatrix::Atom(ParametricLiaAtom::Congr { modulus, .. }) => {
                    if *modulus == 0 {
                        return false;
                    }
                    *lcm_mod = bigint_lcm(lcm_mod, &BigInt::from(*modulus));
                }
                ParametricLiaMatrix::Neg(p) => stack.push(p),
                ParametricLiaMatrix::Conj(p, q) | ParametricLiaMatrix::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    pub fn is_wf(&self) -> bool {
        let mut lcm_mod = BigInt::from(1);
        let mut cmp_count = 0usize;
        if !self.collect_moduli_and_cmp_count(&mut lcm_mod, &mut cmp_count) {
            return false;
        }
        if !self.is_pure_conj() {
            let max_period = BigInt::from(MAX_LIA_ENUM_PERIOD);
            if lcm_mod > max_period {
                return false;
            }
            let Ok(period) = usize::try_from(&lcm_mod) else {
                return false;
            };
            if period
                .checked_mul(2)
                .and_then(|x| x.checked_add(1))
                .is_none()
            {
                return false;
            }
            let Some(period_p1) = period.checked_add(1) else {
                return false;
            };
            let Some(cuts_p1) = cmp_count.checked_add(1) else {
                return false;
            };
            let Some(max_samples) = cuts_p1.checked_mul(period_p1) else {
                return false;
            };
            let Some(byte_cap) = max_samples.checked_mul(std::mem::size_of::<ExactInt>()) else {
                return false;
            };
            if byte_cap > isize::MAX as usize {
                return false;
            }
        }
        true
    }

    pub fn compile(f: &IntFormula) -> Result<Option<Self>, LiaCompileError> {
        enum Op<'a> {
            Enter(&'a IntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<ParametricLiaMatrix> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    IntFormula::Atom(a) => {
                        let Some(pa) = ParametricLiaAtom::compile(a)? else {
                            return Ok(None);
                        };
                        vals.push(ParametricLiaMatrix::Atom(pa));
                    }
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
                    _ => return Ok(None),
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(ParametricLiaMatrix::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricLiaMatrix::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricLiaMatrix::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        Ok(vals.pop())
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
        if env.len() < self.min_env_len() {
            return None;
        }
        enum Op<'a> {
            Enter(&'a ParametricLiaMatrix),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolLIA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ParametricLiaMatrix::Atom(a) => vals.push(a.instantiate(env)?),
                    ParametricLiaMatrix::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    ParametricLiaMatrix::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ParametricLiaMatrix::Disj(p, q) => {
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

impl Drop for LiaQueryPlan {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &LiaQueryPlan) -> bool {
            matches!(
                n,
                LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_)
            )
        }
        #[inline]
        fn all_children_leaves(n: &LiaQueryPlan) -> bool {
            match n {
                LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => true,
                LiaQueryPlan::Neg(p)
                | LiaQueryPlan::Adom(p)
                | LiaQueryPlan::Project(p)
                | LiaQueryPlan::Prev(_, p)
                | LiaQueryPlan::Once(_, p)
                | LiaQueryPlan::Next(_, p)
                | LiaQueryPlan::Eventually(_, p) => is_leaf(p),
                LiaQueryPlan::Conj(p, q)
                | LiaQueryPlan::Disj(p, q)
                | LiaQueryPlan::Since(_, p, q)
                | LiaQueryPlan::Until(_, p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut LiaQueryPlan, stack: &mut Vec<LiaQueryPlan>) {
            match n {
                LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => {}
                LiaQueryPlan::Neg(p)
                | LiaQueryPlan::Adom(p)
                | LiaQueryPlan::Project(p)
                | LiaQueryPlan::Prev(_, p)
                | LiaQueryPlan::Once(_, p)
                | LiaQueryPlan::Next(_, p)
                | LiaQueryPlan::Eventually(_, p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), LiaQueryPlan::Tp(0)));
                    }
                }
                LiaQueryPlan::Conj(p, q)
                | LiaQueryPlan::Disj(p, q)
                | LiaQueryPlan::Since(_, p, q)
                | LiaQueryPlan::Until(_, p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), LiaQueryPlan::Tp(0)));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), LiaQueryPlan::Tp(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<LiaQueryPlan> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for LiaQueryPlan {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a LiaQueryPlan),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    LiaQueryPlan::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    LiaQueryPlan::Rel { rel, args } => f
                        .debug_struct("Rel")
                        .field("rel", rel)
                        .field("args", args)
                        .finish()?,
                    LiaQueryPlan::Tp(v) => f.debug_tuple("Tp").field(v).finish()?,
                    LiaQueryPlan::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Adom(p) => {
                        f.write_str("Adom(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Project(p) => {
                        f.write_str("Project(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Prev(iv, p) => {
                        write!(f, "Prev({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Once(iv, p) => {
                        write!(f, "Once({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Since(iv, p, q) => {
                        write!(f, "Since({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Next(iv, p) => {
                        write!(f, "Next({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Eventually(iv, p) => {
                        write!(f, "Eventually({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaQueryPlan::Until(iv, p, q) => {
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

impl PartialEq for LiaQueryPlan {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (LiaQueryPlan::Atom(a), LiaQueryPlan::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (LiaQueryPlan::Rel { rel: r1, args: a1 }, LiaQueryPlan::Rel { rel: r2, args: a2 }) => {
                    if r1 != r2 || a1 != a2 {
                        return false;
                    }
                }
                (LiaQueryPlan::Tp(a), LiaQueryPlan::Tp(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (LiaQueryPlan::Neg(p1), LiaQueryPlan::Neg(p2))
                | (LiaQueryPlan::Adom(p1), LiaQueryPlan::Adom(p2))
                | (LiaQueryPlan::Project(p1), LiaQueryPlan::Project(p2)) => stack.push((p1, p2)),
                (LiaQueryPlan::Conj(p1, q1), LiaQueryPlan::Conj(p2, q2))
                | (LiaQueryPlan::Disj(p1, q1), LiaQueryPlan::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                (LiaQueryPlan::Prev(i1, p1), LiaQueryPlan::Prev(i2, p2))
                | (LiaQueryPlan::Once(i1, p1), LiaQueryPlan::Once(i2, p2))
                | (LiaQueryPlan::Next(i1, p1), LiaQueryPlan::Next(i2, p2))
                | (LiaQueryPlan::Eventually(i1, p1), LiaQueryPlan::Eventually(i2, p2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((p1, p2));
                }
                (LiaQueryPlan::Since(i1, p1, q1), LiaQueryPlan::Since(i2, p2, q2))
                | (LiaQueryPlan::Until(i1, p1, q1), LiaQueryPlan::Until(i2, p2, q2)) => {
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

impl Eq for LiaQueryPlan {}

impl Clone for LiaQueryPlan {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a LiaQueryPlan),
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
        let mut vals: Vec<LiaQueryPlan> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LiaQueryPlan::Atom(a) => vals.push(LiaQueryPlan::Atom(a.clone())),
                    LiaQueryPlan::Rel { rel, args } => vals.push(LiaQueryPlan::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    }),
                    LiaQueryPlan::Tp(v) => vals.push(LiaQueryPlan::Tp(*v)),
                    LiaQueryPlan::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Adom(p) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Project(p) => {
                        ops.push(Op::ExitProject);
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Adom(Box::new(p)));
                }
                Op::ExitProject => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Project(Box::new(p)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Until(i, Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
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

const MAX_ABSTRACT_SHAPES: usize = 512;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BinderKind {
    Adom,
    Project,
}

type HomogVec = BTreeMap<VarId, BigInt>;

#[derive(Debug, Clone)]
struct AbstractPlanSummary {
    cmp_scales: BTreeMap<HomogVec, BigInt>,
    congrs: BTreeSet<(BigInt, HomogVec)>,
    must_eqs: BTreeSet<HomogVec>,
    branch_vars: BTreeSet<VarId>,
}

fn homog_check_bounds(v: &HomogVec) -> Result<(), LiaCompileError> {
    let max_i128 = BigInt::from(i128::MAX);
    for c in v.values() {
        if c.abs() > max_i128 {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
    }
    Ok(())
}

fn homog_from_expr(expr: &ConstIntAffineExpr) -> Result<HomogVec, LiaCompileError> {
    let mut vars = BTreeMap::new();
    let mut dummy_const = BigInt::from(0);
    expr.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
    vars.retain(|_, c| !c.is_zero());
    homog_check_bounds(&vars)?;
    Ok(vars)
}

fn homog_from_diff(
    lhs: &ConstIntAffineExpr,
    rhs: &ConstIntAffineExpr,
) -> Result<HomogVec, LiaCompileError> {
    let mut vars = BTreeMap::new();
    let mut dummy_const = BigInt::from(0);
    lhs.collect_bigint_coeffs(BigInt::from(1), &mut vars, &mut dummy_const);
    rhs.collect_bigint_coeffs(BigInt::from(-1), &mut vars, &mut dummy_const);
    vars.retain(|_, c| !c.is_zero());
    homog_check_bounds(&vars)?;
    Ok(vars)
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

fn homog_scale(a: &BigInt, v: &HomogVec) -> Result<HomogVec, LiaCompileError> {
    if a.is_zero() || v.is_empty() {
        return Ok(BTreeMap::new());
    }
    let max_i128 = BigInt::from(i128::MAX);
    let mut out = BTreeMap::new();
    for (&k, c) in v {
        let p = a * c;
        if p.is_zero() {
            continue;
        }
        if p.abs() > max_i128 {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        out.insert(k, p);
    }
    Ok(out)
}

fn homog_linear_comb(
    a: &BigInt,
    va: &HomogVec,
    b: &BigInt,
    vb: &HomogVec,
) -> Result<HomogVec, LiaCompileError> {
    let mut out = BTreeMap::new();
    if !a.is_zero() {
        for (&k, c) in va {
            out.insert(k, a * c);
        }
    }
    if !b.is_zero() {
        for (&k, c) in vb {
            *out.entry(k).or_insert_with(|| BigInt::from(0)) += b * c;
        }
    }
    out.retain(|_, c| !c.is_zero());
    homog_check_bounds(&out)?;
    Ok(out)
}

fn homog_content(hv: &HomogVec) -> BigInt {
    let mut acc = BigInt::from(0);
    for c in hv.values() {
        acc = bigint_gcd(acc, c.clone());
        if acc == BigInt::from(1) {
            return acc;
        }
    }
    if acc.is_zero() {
        BigInt::from(1)
    } else {
        acc
    }
}

fn homog_insert_cmp_scaled(
    map: &mut BTreeMap<HomogVec, BigInt>,
    v: HomogVec,
    raw_scale: &BigInt,
) -> Result<(), LiaCompileError> {
    if v.is_empty() {
        return Ok(());
    }
    homog_check_bounds(&v)?;
    let content = homog_content(&v);
    let clamped = if raw_scale.is_zero() {
        BigInt::from(1)
    } else {
        bigint_gcd(raw_scale.clone(), content.clone())
    };
    match map.get_mut(&v) {
        Some(prev) => {
            *prev = bigint_gcd(bigint_lcm(prev, &clamped), content);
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
    set: &mut BTreeSet<(BigInt, HomogVec)>,
    m: BigInt,
    v: HomogVec,
) -> Result<(), LiaCompileError> {
    if m <= BigInt::from(0) {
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

fn bigint_lcm(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::from(0);
    }
    let g = bigint_gcd(a.clone(), b.clone());
    (a.abs() / g) * b.abs()
}

fn lcm_bigint_set(xs: &BTreeSet<BigInt>) -> BigInt {
    let mut acc = BigInt::from(1);
    for x in xs {
        if !x.is_zero() {
            acc = bigint_lcm(&acc, x);
        }
    }
    acc
}

fn abstract_summary_of_atom(a: &ConstIntAtom) -> Result<AbstractPlanSummary, LiaCompileError> {
    if !a.is_wf() {
        return Err(LiaCompileError::InvalidModulus);
    }
    let mut out = AbstractPlanSummary::empty();
    let one = BigInt::from(1);
    match a {
        ConstIntAtom::Cmp { op, lhs, rhs } => {
            let hv = homog_from_diff(lhs, rhs)?;
            if !hv.is_empty() {
                homog_insert_cmp_scaled(&mut out.cmp_scales, hv.clone(), &one)?;
                if *op == CmpOp::Eq {
                    out.must_eqs.insert(hv);
                }
            }
        }
        ConstIntAtom::Congr { expr, modulus, .. } => {
            let hv = homog_from_expr(expr)?;
            homog_insert_congr(&mut out.congrs, BigInt::from(*modulus), hv)?;
        }
    }
    Ok(out)
}

fn subst_candidate_into_vec(
    abs_e0: &BigInt,
    rhs_vec: &HomogVec,
    v: &HomogVec,
) -> Result<HomogVec, LiaCompileError> {
    let Some(d) = v.get(&0) else {
        return Ok(homog_shift_down(v));
    };
    let g = bigint_gcd(d.clone(), abs_e0.clone());
    let d_p = d / &g;
    let c_p = abs_e0 / &g;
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
                    let one = BigInt::from(1);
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
                    hv.insert(*v, BigInt::from(1));
                    let one = BigInt::from(1);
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
                            let one = BigInt::from(1);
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

    let max_period_big = BigInt::from(MAX_LIA_ENUM_PERIOD);
    let max_usize_big = BigInt::from(usize::MAX);
    let max_i128_big = BigInt::from(i128::MAX);

    // Unconditional non-conjunctive congruence period pre-check: even when outer symbolic
    // variables are present at compile time, temporal/branch folding at runtime can eliminate them
    // and dispatch `symbolic_elim_1_core` directly to `tiered_lia_decide_1` (`CutSample`).
    if sp.branch_vars.contains(&0) {
        let mut period = BigInt::from(1);
        for (m, v) in &sp.congrs {
            if v.contains_key(&0) {
                period = bigint_lcm(&period, m);
                if period > max_period_big {
                    return Err(LiaCompileError::ModulusPeriodOverflow);
                }
            }
        }
        let period_usize = usize::try_from(&period)
            .map_err(|_| LiaCompileError::ModulusPeriodOverflow)?;
        if period_usize
            .checked_mul(2)
            .and_then(|x| x.checked_add(1))
            .is_none()
        {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
    }

    // Top-level Project (`outer_project_depth == 0`) or `!has_symbolic_outer_vars`
    // evaluates via `tiered_lia_decide_1` (`BigInt` CRT for conjunctions, `CutSample` otherwise).
    if outer_project_depth == 0 || !has_symbolic_outer_vars {
        return Ok(AbstractPlanSummary::empty());
    }

    // Nested Project (`outer_project_depth >= 1`) WITH symbolic outer variables:
    let mut dep_cmps: Vec<(&HomogVec, &BigInt)> = Vec::new();
    let mut free_cmps: Vec<(&HomogVec, &BigInt)> = Vec::new();
    for (v, scale) in &sp.cmp_scales {
        if v.contains_key(&0) {
            dep_cmps.push((v, scale));
        } else {
            free_cmps.push((v, scale));
        }
    }
    let mut dep_congrs: Vec<&(BigInt, HomogVec)> = Vec::new();
    let mut free_congrs: Vec<&(BigInt, HomogVec)> = Vec::new();
    for item in &sp.congrs {
        if item.1.contains_key(&0) {
            dep_congrs.push(item);
        } else {
            free_congrs.push(item);
        }
    }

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
            .map(|v| v[&0].abs())
            .min()
            .expect("non-empty must_eqs_var0");

        let mut candidates: Vec<(&HomogVec, &BigInt)> = Vec::new();
        for (v, scale_v) in &sp.cmp_scales {
            if let Some(c0) = v.get(&0) {
                let c0_abs = c0.abs();
                let min_c0 = &c0_abs / scale_v;
                if min_c0 <= m_best {
                    candidates.push((v, scale_v));
                }
            }
        }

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

        for &(cand, scale_e) in &candidates {
            let e0 = &cand[&0];
            let abs_e0 = e0.abs();
            if abs_e0 > max_usize_big || abs_e0 > max_i128_big {
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
            let e_rest = homog_shift_down(cand);
            let rhs_vec = if e0.is_positive() {
                homog_scale(&BigInt::from(-1), &e_rest)?
            } else {
                e_rest
            };
            if abs_e0 > BigInt::from(1) && !rhs_vec.is_empty() {
                homog_insert_congr(&mut out.congrs, abs_e0.clone(), rhs_vec.clone())?;
            }
            for &(v, scale_a) in &dep_cmps {
                let sub_v = subst_candidate_into_vec(&abs_e0, &rhs_vec, v)?;
                let raw_scale = scale_e * scale_a;
                homog_insert_cmp_scaled(&mut out.cmp_scales, sub_v, &raw_scale)?;
            }
            for (m, v) in &dep_congrs {
                let d = &v[&0];
                let g = bigint_gcd(d.clone(), abs_e0.clone());
                let d_p = d / &g;
                let c_p = &abs_e0 / &g;
                let scaled_m = &c_p * m;
                if scaled_m > max_period_big {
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
        c0_set.insert(v[&0].abs());
    }
    for (_, v) in &dep_congrs {
        c0_set.insert(v[&0].abs());
    }
    let lcm_coeff = lcm_bigint_set(&c0_set);
    if lcm_coeff > max_period_big {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    let mut period = lcm_coeff.clone();
    let mut g_of_congr: Vec<(BigInt, HomogVec)> = Vec::with_capacity(dep_congrs.len());
    for (m, v) in &dep_congrs {
        let c0 = &v[&0];
        let q_abs = &lcm_coeff / c0.abs();
        let scaled_m = &q_abs * m;
        if scaled_m > max_period_big {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        period = bigint_lcm(&period, &scaled_m);
        if period > max_period_big {
            return Err(LiaCompileError::ModulusPeriodOverflow);
        }
        let q_signed = &lcm_coeff / c0;
        let g_v = homog_scale(&q_signed, &homog_shift_down(v))?;
        g_of_congr.push((scaled_m, g_v));
    }
    if usize::try_from(&period)
        .ok()
        .and_then(|p| p.checked_mul(2).and_then(|x| x.checked_add(1)))
        .is_none()
    {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }

    let mut g_of_cmp: Vec<HomogVec> = Vec::with_capacity(dep_cmps.len());
    for &(v, _) in &dep_cmps {
        let q_signed = &lcm_coeff / &v[&0];
        let g_v = homog_scale(&q_signed, &homog_shift_down(v))?;
        g_of_cmp.push(g_v);
    }

    let mut out = AbstractPlanSummary::empty();
    // (i) Var(0)-free factors pass through shifted (preserving prior scale and independent MustEqs).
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
    // (ii) -infinity constant-sample branch (`t = r`).
    for g_v in &g_of_cmp {
        homog_insert_cmp_scaled(&mut out.cmp_scales, g_v.clone(), &lcm_coeff)?;
    }
    for (scaled_m, g_v) in &g_of_congr {
        homog_insert_congr(&mut out.congrs, scaled_m.clone(), g_v.clone())?;
    }
    // (iii) Finite cut neighborhoods (`t = -g_1 + delta`).
    let pos_one = BigInt::from(1);
    let neg_one = BigInt::from(-1);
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
    while let Some(node) = stack.pop() {
        match node {
            LiaExecutableQuery::Affine(plan) => {
                let mut binders = Vec::new();
                check_plan_abstract(plan, &mut binders, 0)?;
            }
            LiaExecutableQuery::Parametric(matrix) => {
                if !matrix.is_wf() {
                    return Err(LiaCompileError::ModulusPeriodOverflow);
                }
            }
            LiaExecutableQuery::Neg(p) | LiaExecutableQuery::Adom(p) => {
                stack.push(p);
            }
            LiaExecutableQuery::Conj(p, q) | LiaExecutableQuery::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            LiaExecutableQuery::Prev(iv, p)
            | LiaExecutableQuery::Next(iv, p)
            | LiaExecutableQuery::Once(iv, p)
            | LiaExecutableQuery::Eventually(iv, p) => {
                if !iv.is_well_formed() {
                    return Err(LiaCompileError::MalformedInterval);
                }
                stack.push(p);
            }
            LiaExecutableQuery::Since(iv, p, q) | LiaExecutableQuery::Until(iv, p, q) => {
                if !iv.is_well_formed() {
                    return Err(LiaCompileError::MalformedInterval);
                }
                stack.push(q);
                stack.push(p);
            }
        }
    }
    Ok(())
}

impl LiaQueryPlan {
    fn try_to_qf(&self) -> Option<QFIntFormula> {
        enum Op<'a> {
            Enter(&'a LiaQueryPlan),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFIntFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LiaQueryPlan::Atom(a) => vals.push(QFIntFormula::Atom(a.clone())),
                    LiaQueryPlan::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaQueryPlan::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    _ => return None,
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(QFIntFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFIntFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFIntFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }

    fn from_qf(qf: &QFIntFormula) -> Self {
        enum Op<'a> {
            Enter(&'a QFIntFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(qf)];
        let mut vals: Vec<LiaQueryPlan> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFIntFormula::Atom(a) => vals.push(LiaQueryPlan::Atom(a.clone())),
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
                    vals.push(LiaQueryPlan::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaQueryPlan::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }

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
                indices: Vec<usize>,
                idx: usize,
                acc: Vec<QFIntFormula>,
            },
            SinceUntilAfterRight {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                pairs: Vec<(usize, usize, usize)>,
                idx: usize,
                acc: Vec<QFIntFormula>,
            },
            SinceUntilAfterMid {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                pairs: Vec<(usize, usize, usize)>,
                idx: usize,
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
                                let delta = trace.ts[cur_i].sub(&trace.ts[cur_i - 1]);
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
                            if cur_i + 1 < trace.ts.len() {
                                let delta = trace.ts[cur_i + 1].sub(&trace.ts[cur_i]);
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
                            let mut indices = Vec::new();
                            for j in 0..=cur_i {
                                let delta = trace.ts[cur_i].sub(&trace.ts[j]);
                                if interval.contains(&delta) {
                                    indices.push(j);
                                }
                            }
                            if indices.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                let j0 = indices[0];
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    indices,
                                    idx: 0,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(p, j0));
                            }
                        }
                        LiaQueryPlan::Eventually(interval, p) => {
                            let mut indices = Vec::new();
                            for j in cur_i..trace.ts.len() {
                                let delta = trace.ts[j].sub(&trace.ts[cur_i]);
                                if interval.contains(&delta) {
                                    indices.push(j);
                                }
                            }
                            if indices.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                let j0 = indices[0];
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    indices,
                                    idx: 0,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(p, j0));
                            }
                        }
                        LiaQueryPlan::Since(interval, p, q) => {
                            let mut pairs = Vec::new();
                            for j in 0..=cur_i {
                                let delta = trace.ts[cur_i].sub(&trace.ts[j]);
                                if interval.contains(&delta) {
                                    pairs.push((j, j + 1, cur_i + 1));
                                }
                            }
                            if pairs.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                let j0 = pairs[0].0;
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    pairs,
                                    idx: 0,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(q, j0));
                            }
                        }
                        LiaQueryPlan::Until(interval, p, q) => {
                            let mut pairs = Vec::new();
                            for j in cur_i..trace.ts.len() {
                                let delta = trace.ts[j].sub(&trace.ts[cur_i]);
                                if interval.contains(&delta) {
                                    pairs.push((j, cur_i, j));
                                }
                            }
                            if pairs.is_empty() {
                                vals.push(QFIntFormula::falsum());
                            } else {
                                let j0 = pairs[0].0;
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    pairs,
                                    idx: 0,
                                    acc: Vec::new(),
                                });
                                ops.push(Op::Enter(q, j0));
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
                        indices,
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
                        if idx < indices.len() {
                            let j = indices[idx];
                            ops.push(Op::TemporalOrStep {
                                p,
                                indices,
                                idx,
                                acc,
                            });
                            ops.push(Op::Enter(p, j));
                        } else {
                            vals.push(or_all_int(acc.into_iter()));
                        }
                    }
                    Op::SinceUntilAfterRight {
                        p,
                        q,
                        pairs,
                        mut idx,
                        mut acc,
                    } => {
                        let right = vals.pop().unwrap();
                        if right.as_const_bool_shallow() != Some(false) {
                            let (_, k_start, k_end) = pairs[idx];
                            if k_start < k_end {
                                ops.push(Op::SinceUntilAfterMid {
                                    p,
                                    q,
                                    pairs,
                                    idx,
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
                        idx += 1;
                        if idx < pairs.len() {
                            let next_j = pairs[idx].0;
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                pairs,
                                idx,
                                acc,
                            });
                            ops.push(Op::Enter(q, next_j));
                        } else {
                            vals.push(or_all_int(acc.into_iter()));
                        }
                    }
                    Op::SinceUntilAfterMid {
                        p,
                        q,
                        pairs,
                        mut idx,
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
                                    pairs,
                                    idx,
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
                        idx += 1;
                        if idx < pairs.len() {
                            let next_j = pairs[idx].0;
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                pairs,
                                idx,
                                acc,
                            });
                            ops.push(Op::Enter(q, next_j));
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
        if !trace.is_wf() || i >= trace.ts.len() {
            return Err(LiaCompileError::MalformedInterval);
        }
        let mut binders = Vec::new();
        check_plan_abstract(self, &mut binders, 0)?;
        if env.len() < self.min_env_len() {
            return Err(LiaCompileError::MalformedInterval);
        }
        self.eval_local_unchecked(trace, i, env)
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
                indices: Vec<usize>,
                idx: usize,
            },
            SinceUntilAfterRight {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                pairs: Vec<(usize, usize, usize)>,
                idx: usize,
            },
            SinceUntilAfterMid {
                p: &'a LiaQueryPlan,
                q: &'a LiaQueryPlan,
                pairs: Vec<(usize, usize, usize)>,
                idx: usize,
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
                            let mut vals_arg = Vec::with_capacity(args.len());
                            for e in args {
                                vals_arg.push(
                                    e.eval_int(cur_env)
                                        .ok_or(LiaCompileError::MalformedInterval)?,
                                );
                            }
                            vals.push((trace.snapshots[cur_i].holds(rel, &vals_arg), default_tier));
                        }
                        LiaQueryPlan::Tp(v) => {
                            let target = ExactInt::from_usize(trace.base_idx + cur_i);
                            let val = cur_env
                                .get(*v)
                                .ok_or(LiaCompileError::MalformedInterval)?;
                            vals.push((val.eq_int(&target), default_tier));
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
                        LiaQueryPlan::Project(inner) => {
                            let mut subs: Vec<Option<ExactInt>> =
                                cur_env.iter().rev().cloned().map(Some).collect();
                            subs.push(None);
                            let qf = inner
                                .instantiate_with(trace, cur_i, &mut subs)?
                                .canonicalize()?;
                            let lra = qf
                                .linearize(&[])
                                .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
                            vals.push(tiered_lia_decide_1(&lra)?);
                        }
                        LiaQueryPlan::Prev(interval, p) => {
                            if cur_i > 0 {
                                let delta = trace.ts[cur_i].sub(&trace.ts[cur_i - 1]);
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
                            if cur_i + 1 < trace.ts.len() {
                                let delta = trace.ts[cur_i + 1].sub(&trace.ts[cur_i]);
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
                            let mut indices = Vec::new();
                            for j in 0..=cur_i {
                                let delta = trace.ts[cur_i].sub(&trace.ts[j]);
                                if interval.contains(&delta) {
                                    indices.push(j);
                                }
                            }
                            if indices.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                let j0 = indices[0];
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    indices,
                                    idx: 0,
                                });
                                ops.push(Op::Enter(p, j0));
                            }
                        }
                        LiaQueryPlan::Eventually(interval, p) => {
                            let mut indices = Vec::new();
                            for j in cur_i..trace.ts.len() {
                                let delta = trace.ts[j].sub(&trace.ts[cur_i]);
                                if interval.contains(&delta) {
                                    indices.push(j);
                                }
                            }
                            if indices.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                let j0 = indices[0];
                                ops.push(Op::TemporalOrStep {
                                    p,
                                    indices,
                                    idx: 0,
                                });
                                ops.push(Op::Enter(p, j0));
                            }
                        }
                        LiaQueryPlan::Since(interval, p, q) => {
                            let mut pairs = Vec::new();
                            for j in 0..=cur_i {
                                let delta = trace.ts[cur_i].sub(&trace.ts[j]);
                                if interval.contains(&delta) {
                                    pairs.push((j, j + 1, cur_i + 1));
                                }
                            }
                            if pairs.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                let j0 = pairs[0].0;
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    pairs,
                                    idx: 0,
                                });
                                ops.push(Op::Enter(q, j0));
                            }
                        }
                        LiaQueryPlan::Until(interval, p, q) => {
                            let mut pairs = Vec::new();
                            for j in cur_i..trace.ts.len() {
                                let delta = trace.ts[j].sub(&trace.ts[cur_i]);
                                if interval.contains(&delta) {
                                    pairs.push((j, cur_i, j));
                                }
                            }
                            if pairs.is_empty() {
                                vals.push((false, default_tier));
                            } else {
                                let j0 = pairs[0].0;
                                ops.push(Op::SinceUntilAfterRight {
                                    p,
                                    q,
                                    pairs,
                                    idx: 0,
                                });
                                ops.push(Op::Enter(q, j0));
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
                    indices,
                    mut idx,
                } => {
                    let (b, _) = vals.pop().unwrap();
                    if b {
                        vals.push((true, default_tier));
                        continue;
                    }
                    idx += 1;
                    if idx < indices.len() {
                        let j = indices[idx];
                        ops.push(Op::TemporalOrStep { p, indices, idx });
                        ops.push(Op::Enter(p, j));
                    } else {
                        vals.push((false, default_tier));
                    }
                }
                Op::SinceUntilAfterRight {
                    p,
                    q,
                    pairs,
                    mut idx,
                } => {
                    let (b_right, _) = vals.pop().unwrap();
                    if b_right {
                        let (_, k_start, k_end) = pairs[idx];
                        if k_start < k_end {
                            ops.push(Op::SinceUntilAfterMid {
                                p,
                                q,
                                pairs,
                                idx,
                                k_cur: k_start,
                                k_end,
                            });
                            ops.push(Op::Enter(p, k_start));
                            continue;
                        }
                        vals.push((true, default_tier));
                        continue;
                    }
                    idx += 1;
                    if idx < pairs.len() {
                        let next_j = pairs[idx].0;
                        ops.push(Op::SinceUntilAfterRight { p, q, pairs, idx });
                        ops.push(Op::Enter(q, next_j));
                    } else {
                        vals.push((false, default_tier));
                    }
                }
                Op::SinceUntilAfterMid {
                    p,
                    q,
                    pairs,
                    mut idx,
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
                                pairs,
                                idx,
                                k_cur,
                                k_end,
                            });
                            ops.push(Op::Enter(p, k_cur));
                            continue;
                        }
                        vals.push((true, default_tier));
                        continue;
                    }
                    idx += 1;
                    if idx < pairs.len() {
                        let next_j = pairs[idx].0;
                        ops.push(Op::SinceUntilAfterRight { p, q, pairs, idx });
                        ops.push(Op::Enter(q, next_j));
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

impl Drop for LiaExecutableQuery {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &LiaExecutableQuery) -> bool {
            matches!(
                n,
                LiaExecutableQuery::Affine(_) | LiaExecutableQuery::Parametric(_)
            )
        }
        #[inline]
        fn all_children_leaves(n: &LiaExecutableQuery) -> bool {
            match n {
                LiaExecutableQuery::Affine(_) | LiaExecutableQuery::Parametric(_) => true,
                LiaExecutableQuery::Neg(p)
                | LiaExecutableQuery::Adom(p)
                | LiaExecutableQuery::Prev(_, p)
                | LiaExecutableQuery::Next(_, p)
                | LiaExecutableQuery::Once(_, p)
                | LiaExecutableQuery::Eventually(_, p) => is_leaf(p),
                LiaExecutableQuery::Conj(p, q)
                | LiaExecutableQuery::Disj(p, q)
                | LiaExecutableQuery::Since(_, p, q)
                | LiaExecutableQuery::Until(_, p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut LiaExecutableQuery, stack: &mut Vec<LiaExecutableQuery>) {
            match n {
                LiaExecutableQuery::Affine(_) | LiaExecutableQuery::Parametric(_) => {}
                LiaExecutableQuery::Neg(p)
                | LiaExecutableQuery::Adom(p)
                | LiaExecutableQuery::Prev(_, p)
                | LiaExecutableQuery::Next(_, p)
                | LiaExecutableQuery::Once(_, p)
                | LiaExecutableQuery::Eventually(_, p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(
                            p.as_mut(),
                            LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0)),
                        ));
                    }
                }
                LiaExecutableQuery::Conj(p, q)
                | LiaExecutableQuery::Disj(p, q)
                | LiaExecutableQuery::Since(_, p, q)
                | LiaExecutableQuery::Until(_, p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(
                            q.as_mut(),
                            LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0)),
                        ));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(
                            p.as_mut(),
                            LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0)),
                        ));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for LiaExecutableQuery {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a LiaExecutableQuery),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    LiaExecutableQuery::Affine(p) => f.debug_tuple("Affine").field(p).finish()?,
                    LiaExecutableQuery::Parametric(m) => {
                        f.debug_tuple("Parametric").field(m).finish()?
                    }
                    LiaExecutableQuery::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Adom(p) => {
                        f.write_str("Adom(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Prev(iv, p) => {
                        write!(f, "Prev({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Next(iv, p) => {
                        write!(f, "Next({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Once(iv, p) => {
                        write!(f, "Once({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Eventually(iv, p) => {
                        write!(f, "Eventually({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Since(iv, p, q) => {
                        write!(f, "Since({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    LiaExecutableQuery::Until(iv, p, q) => {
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

impl Clone for LiaExecutableQuery {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a LiaExecutableQuery),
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
        let mut vals: Vec<LiaExecutableQuery> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LiaExecutableQuery::Affine(p) => {
                        vals.push(LiaExecutableQuery::Affine(p.clone()));
                    }
                    LiaExecutableQuery::Parametric(m) => {
                        vals.push(LiaExecutableQuery::Parametric(m.clone()));
                    }
                    LiaExecutableQuery::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Adom(p) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Prev(iv, p) => {
                        ops.push(Op::ExitPrev(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Next(iv, p) => {
                        ops.push(Op::ExitNext(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Once(iv, p) => {
                        ops.push(Op::ExitOnce(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Eventually(iv, p) => {
                        ops.push(Op::ExitEventually(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Since(iv, p, q) => {
                        ops.push(Op::ExitSince(iv.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    LiaExecutableQuery::Until(iv, p, q) => {
                        ops.push(Op::ExitUntil(iv.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Adom(Box::new(p)));
                }
                Op::ExitPrev(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Prev(iv, Box::new(p)));
                }
                Op::ExitNext(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Next(iv, Box::new(p)));
                }
                Op::ExitOnce(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Once(iv, Box::new(p)));
                }
                Op::ExitEventually(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Eventually(iv, Box::new(p)));
                }
                Op::ExitSince(iv) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Since(iv, Box::new(p), Box::new(q)));
                }
                Op::ExitUntil(iv) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(LiaExecutableQuery::Until(iv, Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for LiaExecutableQuery {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (LiaExecutableQuery::Affine(a), LiaExecutableQuery::Affine(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (LiaExecutableQuery::Parametric(a), LiaExecutableQuery::Parametric(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (LiaExecutableQuery::Neg(p1), LiaExecutableQuery::Neg(p2))
                | (LiaExecutableQuery::Adom(p1), LiaExecutableQuery::Adom(p2)) => {
                    stack.push((p1, p2));
                }
                (LiaExecutableQuery::Conj(p1, q1), LiaExecutableQuery::Conj(p2, q2))
                | (LiaExecutableQuery::Disj(p1, q1), LiaExecutableQuery::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                (LiaExecutableQuery::Prev(i1, p1), LiaExecutableQuery::Prev(i2, p2))
                | (LiaExecutableQuery::Next(i1, p1), LiaExecutableQuery::Next(i2, p2))
                | (LiaExecutableQuery::Once(i1, p1), LiaExecutableQuery::Once(i2, p2))
                | (LiaExecutableQuery::Eventually(i1, p1), LiaExecutableQuery::Eventually(i2, p2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((p1, p2));
                }
                (LiaExecutableQuery::Since(i1, p1, q1), LiaExecutableQuery::Since(i2, p2, q2))
                | (LiaExecutableQuery::Until(i1, p1, q1), LiaExecutableQuery::Until(i2, p2, q2)) => {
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

impl Eq for LiaExecutableQuery {}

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
pub struct ExIntSnapshot(IntSnapshot);

#[verifier::external_body]
fn clone_int_snapshot(s: &IntSnapshot) -> (res: IntSnapshot)
    ensures
        res == *s,
{
    s.clone()
}

/// Finite monotone-timestamp trace with exact integer data tuples (`CRV.IntIndexedTrace`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct IntIndexedTrace {
    pub(crate) ts: Vec<ExactRat>,
    pub(crate) snapshots: Vec<IntSnapshot>,
    pub(crate) base_idx: usize,
}

impl IntIndexedTrace {
    pub closed spec fn ts_spec(&self) -> Seq<ExactRat> {
        self.ts@
    }

    pub closed spec fn snapshots_spec(&self) -> Seq<IntSnapshot> {
        self.snapshots@
    }

    pub closed spec fn base_idx_spec(&self) -> usize {
        self.base_idx
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.ts_spec().len() > 0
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
        self.ts.as_slice()
    }

    pub fn snapshots(&self) -> (res: &[IntSnapshot])
        ensures
            res@ == self.snapshots_spec(),
    {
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
        self.ts.len()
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
        if self.ts.len() == 0
            || self.ts.len() != self.snapshots.len()
            || self.ts.len() > usize::MAX - self.base_idx
        {
            return false;
        }
        let mut k: usize = 0;
        while k < self.ts.len()
            invariant
                0 <= k <= self.ts@.len(),
                self.ts@.len() == self.snapshots@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] self.ts@[j]).wf(),
            decreases self.ts@.len() - k,
        {
            if !exact_rat_is_wf(&self.ts[k]) {
                return false;
            }
            k += 1;
        }
        let mut i: usize = 1;
        while i < self.ts.len()
            invariant
                1 <= i <= self.ts@.len(),
                forall|j: int| 0 <= j < self.ts@.len() ==> (#[trigger] self.ts@[j]).wf(),
                forall|a: int, b: int|
                    0 <= a < b < i ==> rat_le((#[trigger] self.ts@[a]).view_rat(), (#[trigger] self.ts@[b]).view_rat()),
            decreases self.ts@.len() - i,
        {
            if !self.ts[i - 1].le_rat(&self.ts[i]) {
                proof {
                    assert(0 <= (i - 1) < (i as int) < self.ts@.len());
                    assert(!rat_le(self.ts@[(i - 1) as int].view_rat(), self.ts@[i as int].view_rat()));
                }
                return false;
            }
            proof {
                assert forall|a: int, b: int|
                    0 <= a < b < i + 1
                    implies rat_le((#[trigger] self.ts@[a]).view_rat(), (#[trigger] self.ts@[b]).view_rat()) by {
                    if b == i && a < i - 1 {
                        ExactRat::lemma_rat_le_trans(
                            self.ts@[a].view_rat(),
                            self.ts@[i - 1].view_rat(),
                            self.ts@[i as int].view_rat(),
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
                let lo: int = anchor as int - (res.1 as int);
                let hi_excl: int = lo + (res.0.ts_spec().len() as int);
                0 <= lo <= anchor as int
                    && (anchor as int) < hi_excl <= self.ts_spec().len() as int
                    && res.0.ts_spec() =~= self.ts_spec().subrange(lo, hi_excl)
                    && res.0.snapshots_spec() =~= self.snapshots_spec().subrange(lo, hi_excl)
                    && res.0.base_idx_spec() == self.base_idx_spec() + lo
                    && (forall|k: int|
                        lo <= k <= anchor as int
                            ==> rat_le(
                                rat_sub(self.ts_spec()[anchor as int].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()),
                                dm.view_rat(),
                            )
                            && rat_le(
                                rat_sub(self.ts_spec()[anchor as int].view_rat(), dm.view_rat()),
                                self.ts_spec()[k].view_rat(),
                            ))
                    && (forall|k: int|
                        0 <= k < lo
                            ==> rat_lt(
                                dm.view_rat(),
                                rat_sub(self.ts_spec()[anchor as int].view_rat(), (#[trigger] self.ts_spec()[k]).view_rat()),
                            )
                            && rat_lt(
                                self.ts_spec()[k].view_rat(),
                                rat_sub(self.ts_spec()[anchor as int].view_rat(), dm.view_rat()),
                            ))
                    && (forall|k: int|
                        anchor as int <= k < hi_excl
                            ==> rat_le(
                                rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[anchor as int].view_rat()),
                                dp.view_rat(),
                            )
                            && rat_le(
                                self.ts_spec()[k].view_rat(),
                                rat_add(self.ts_spec()[anchor as int].view_rat(), dp.view_rat()),
                            ))
                    && (forall|k: int|
                        hi_excl <= k < self.ts_spec().len() as int
                            ==> rat_lt(
                                dp.view_rat(),
                                rat_sub((#[trigger] self.ts_spec()[k]).view_rat(), self.ts_spec()[anchor as int].view_rat()),
                            )
                            && rat_lt(
                                rat_add(self.ts_spec()[anchor as int].view_rat(), dp.view_rat()),
                                self.ts_spec()[k].view_rat(),
                            ))
            }),
            res.1 < res.0.ts_spec().len(),
            res.0.base_idx_spec() <= self.base_idx_spec() + anchor,
            res.0.base_idx_spec() + res.1 == self.base_idx_spec() + anchor,
            rat_eq(res.0.ts_spec()[res.1 as int].view_rat(), self.ts_spec()[anchor as int].view_rat()),
    {
        let t_anchor = &self.ts[anchor];
        let lo_bound = t_anchor.sub(dm);
        let hi_bound = t_anchor.add(dp);

        proof {
            lemma_rat_sub_window_bounds(
                self.ts@[anchor as int].view_rat(),
                dm.view_rat(),
                lo_bound.view_rat(),
                self.ts@[anchor as int].view_rat(),
            );
            lemma_rat_add_window_bounds(
                self.ts@[anchor as int].view_rat(),
                dp.view_rat(),
                hi_bound.view_rat(),
                self.ts@[anchor as int].view_rat(),
            );
        }

        let mut lo: usize = 0;
        let mut hi_l: usize = anchor;
        while lo < hi_l
            invariant
                self.wf_spec(),
                lo_bound.wf(),
                anchor < self.ts.len(),
                0 <= lo <= hi_l <= anchor,
                forall|k: int|
                    0 <= k < lo ==> rat_lt((#[trigger] self.ts@[k]).view_rat(), lo_bound.view_rat()),
                rat_le(lo_bound.view_rat(), self.ts@[hi_l as int].view_rat()),
            decreases hi_l - lo,
        {
            let mid = lo + (hi_l - lo) / 2;
            if self.ts[mid].lt_rat(&lo_bound) {
                proof {
                    assert forall|k: int| 0 <= k < mid + 1
                        implies rat_lt((#[trigger] self.ts@[k]).view_rat(), lo_bound.view_rat()) by {
                        if k < mid as int {
                            ExactRat::lemma_rat_le_lt_trans(
                                self.ts@[k].view_rat(),
                                self.ts@[mid as int].view_rat(),
                                lo_bound.view_rat(),
                            );
                        }
                    };
                }
                lo = mid + 1;
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(
                        self.ts@[mid as int].view_rat(),
                        lo_bound.view_rat(),
                    );
                }
                hi_l = mid;
            }
        }

        let mut hi: usize = anchor;
        let mut hi_r: usize = self.ts.len() - 1;
        while hi < hi_r
            invariant
                self.wf_spec(),
                hi_bound.wf(),
                anchor <= hi <= hi_r < self.ts.len(),
                rat_le(self.ts@[hi as int].view_rat(), hi_bound.view_rat()),
                forall|k: int|
                    hi_r < k < self.ts@.len() ==> rat_lt(hi_bound.view_rat(), (#[trigger] self.ts@[k]).view_rat()),
            decreases hi_r - hi,
        {
            let mid = hi + 1 + (hi_r - hi - 1) / 2;
            if self.ts[mid].le_rat(&hi_bound) {
                hi = mid;
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(
                        hi_bound.view_rat(),
                        self.ts@[mid as int].view_rat(),
                    );
                    assert forall|k: int| (mid as int - 1) < k < self.ts@.len()
                        implies rat_lt(hi_bound.view_rat(), (#[trigger] self.ts@[k]).view_rat()) by {
                        if k > mid as int {
                            ExactRat::lemma_rat_lt_le_trans(
                                hi_bound.view_rat(),
                                self.ts@[mid as int].view_rat(),
                                self.ts@[k].view_rat(),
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
                self.wf_spec(),
                lo <= anchor <= hi < self.ts.len(),
                lo <= idx <= hi + 1,
                sliced_ts@.len() == idx - lo,
                sliced_snaps@.len() == idx - lo,
                monotone_times_spec(sliced_ts@),
                forall|k: int| 0 <= k < sliced_ts@.len() ==> sliced_ts@[k] == self.ts@[lo + k],
                forall|k: int| 0 <= k < sliced_snaps@.len() ==> sliced_snaps@[k] == self.snapshots@[lo + k],
            decreases (hi + 1) - idx,
        {
            sliced_ts.push(self.ts[idx].clone_rat());
            sliced_snaps.push(clone_int_snapshot(&self.snapshots[idx]));
            idx += 1;
        }

        let slice = IntIndexedTrace {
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
                        self.ts@[lo as int].view_rat(),
                        self.ts@[k].view_rat(),
                    );
                }
                lemma_rat_sub_window_bounds(
                    self.ts@[anchor as int].view_rat(),
                    dm.view_rat(),
                    lo_bound.view_rat(),
                    self.ts@[k].view_rat(),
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
                    self.ts@[anchor as int].view_rat(),
                    dm.view_rat(),
                    lo_bound.view_rat(),
                    self.ts@[k].view_rat(),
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
                        self.ts@[k].view_rat(),
                        self.ts@[hi as int].view_rat(),
                        hi_bound.view_rat(),
                    );
                }
                lemma_rat_add_window_bounds(
                    self.ts@[anchor as int].view_rat(),
                    dp.view_rat(),
                    hi_bound.view_rat(),
                    self.ts@[k].view_rat(),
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
                    self.ts@[anchor as int].view_rat(),
                    dp.view_rat(),
                    hi_bound.view_rat(),
                    self.ts@[k].view_rat(),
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

pub uninterp spec fn lia_query_wf_spec(q: LiaExecutableQuery) -> bool;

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

    pub open spec fn wf(&self) -> bool {
        lia_query_wf_spec(self.body_spec())
            && self.past_spec().wf()
            && self.future_spec().wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past_spec().view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future_spec().view_rat())
    }
}

pub uninterp spec fn eval_lia_spec(f: IntFormula, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool;

pub uninterp spec fn eval_lia_plan_spec(plan: LiaCTRAPlan, trace: IntIndexedTrace, i: usize, env: Seq<ExactInt>) -> bool;

pub open spec fn int_trace_wf_spec(trace: IntIndexedTrace) -> bool {
    trace.wf_spec()
}

pub open spec fn int_trace_len_spec(trace: IntIndexedTrace) -> nat {
    trace.ts_spec().len()
}

pub uninterp spec fn int_formula_min_env_spec(f: IntFormula) -> nat;

pub uninterp spec fn lia_query_min_env_spec(q: LiaExecutableQuery) -> nat;

/// Trace-independent Presburger CTRA compilation (`CRV.compileLIA`, `CRV.compileLIA_sound`).
#[verifier::external_body]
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
        (env@.len() as nat) >= lia_query_min_env_spec(plan.body_spec()),
    ensures
        ans == eval_lia_plan_spec(*plan, *trace, anchor, env@),
{
    eval_lia_plan_impl(plan, trace, anchor, env)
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
        Self::try_new(ts, snapshots, base_idx)
            .ok_or("timestamps must be monotone non-decreasing")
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
    pub fn body(&self) -> &LiaExecutableQuery {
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
        lia_query_is_wf(&self.body)
            && exact_rat_is_wf(&self.past)
            && exact_rat_is_wf(&self.future)
            && !self.past.lt_rat(&zero)
            && !self.future.lt_rat(&zero)
    }
}

fn compile_lia_body(f: &IntFormula) -> Result<Option<LiaQueryPlan>, LiaCompileError> {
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
        ExitAdom,
        ExitProject,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<LiaQueryPlan> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntFormula::Atom(a) => {
                    let atom_min = a.min_env_len();
                    let Some(ca) = ConstIntAtom::from_int_atom(a)? else {
                        return Ok(None);
                    };
                    let mut plan = LiaQueryPlan::Atom(ca);
                    if plan.min_env_len() < atom_min && atom_min > 0 {
                        let guard = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                            op: CmpOp::Eq,
                            lhs: ConstIntAffineExpr::Var(atom_min - 1),
                            rhs: ConstIntAffineExpr::Var(atom_min - 1),
                        });
                        plan = LiaQueryPlan::Conj(Box::new(guard), Box::new(plan));
                    }
                    vals.push(plan);
                }
                IntFormula::Rel { rel, args } => vals.push(LiaQueryPlan::Rel {
                    rel: rel.clone(),
                    args: args.iter().map(|&v| ConstIntAffineExpr::Var(v)).collect(),
                }),
                IntFormula::Tp(v) => vals.push(LiaQueryPlan::Tp(*v)),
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
                    ops.push(Op::ExitAdom);
                    ops.push(Op::Enter(p));
                }
                IntFormula::ExZ(p) => {
                    ops.push(Op::ExitProject);
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Conj(Box::new(p), Box::new(q)));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Prev(i, Box::new(p)));
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Once(i, Box::new(p)));
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Since(i, Box::new(p), Box::new(q)));
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Next(i, Box::new(p)));
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Eventually(i, Box::new(p)));
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Until(i, Box::new(p), Box::new(q)));
            }
            Op::ExitAdom => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Adom(Box::new(p)));
            }
            Op::ExitProject => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Project(Box::new(p)));
            }
        }
    }
    Ok(vals.pop())
}

fn collect_non_affine_int_subtree_addrs(f: &IntFormula) -> std::collections::HashSet<usize> {
    enum Op<'a> {
        Enter(&'a IntFormula),
        ExitUnary(&'a IntFormula),
        ExitBinary(&'a IntFormula),
    }
    let mut non_affine = std::collections::HashSet::new();
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<bool> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                IntFormula::Atom(a) => {
                    let is_non_aff = matches!(ConstIntAtom::from_int_atom(a), Ok(None));
                    if is_non_aff {
                        non_affine.insert((node as *const IntFormula) as usize);
                    }
                    vals.push(is_non_aff);
                }
                IntFormula::Rel { .. } | IntFormula::Tp(_) => vals.push(false),
                IntFormula::Neg(p)
                | IntFormula::ExAdom(p)
                | IntFormula::ExZ(p)
                | IntFormula::Prev(_, p)
                | IntFormula::Once(_, p)
                | IntFormula::Next(_, p)
                | IntFormula::Eventually(_, p) => {
                    ops.push(Op::ExitUnary(node));
                    ops.push(Op::Enter(p));
                }
                IntFormula::Conj(p, q)
                | IntFormula::Disj(p, q)
                | IntFormula::Since(_, p, q)
                | IntFormula::Until(_, p, q) => {
                    ops.push(Op::ExitBinary(node));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitUnary(node) => {
                let b = vals.pop().unwrap();
                if b {
                    non_affine.insert((node as *const IntFormula) as usize);
                }
                vals.push(b);
            }
            Op::ExitBinary(node) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                let b = l || r;
                if b {
                    non_affine.insert((node as *const IntFormula) as usize);
                }
                vals.push(b);
            }
        }
    }
    non_affine
}

fn compile_lia_program(f: &IntFormula) -> Result<Option<LiaExecutableQuery>, LiaCompileError> {
    let non_affine_addrs = collect_non_affine_int_subtree_addrs(f);
    enum Op<'a> {
        Enter(&'a IntFormula),
        ExitNeg,
        ExitAdom,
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
    let mut vals: Vec<LiaExecutableQuery> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => {
                let addr = (node as *const IntFormula) as usize;
                if !non_affine_addrs.contains(&addr) {
                    let tightened = node.tighten_int_scopes();
                    if let Some(plan) = compile_lia_body(&tightened)? {
                        vals.push(LiaExecutableQuery::Affine(plan));
                        continue;
                    }
                }
                match node {
                    IntFormula::ExZ(body) => {
                        let Some(m) = ParametricLiaMatrix::compile(body)? else {
                            return Ok(None);
                        };
                        vals.push(LiaExecutableQuery::Parametric(m));
                    }
                    IntFormula::ExAdom(body) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(body));
                    }
                    IntFormula::Neg(body) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(body));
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
                    IntFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    IntFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    _ => return Ok(None),
                }
            }
            Op::ExitAdom => {
                let b = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Adom(Box::new(b)));
            }
            Op::ExitNeg => {
                let b = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Neg(Box::new(b)));
            }
            Op::ExitConj => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Conj(Box::new(l), Box::new(r)));
            }
            Op::ExitDisj => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Disj(Box::new(l), Box::new(r)));
            }
            Op::ExitPrev(i) => {
                let b = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Prev(i, Box::new(b)));
            }
            Op::ExitNext(i) => {
                let b = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Next(i, Box::new(b)));
            }
            Op::ExitOnce(i) => {
                let b = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Once(i, Box::new(b)));
            }
            Op::ExitEventually(i) => {
                let b = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Eventually(i, Box::new(b)));
            }
            Op::ExitSince(i) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Since(i, Box::new(l), Box::new(r)));
            }
            Op::ExitUntil(i) => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Until(i, Box::new(l), Box::new(r)));
            }
        }
    }
    Ok(vals.pop())
}

fn compile_time_elim_pure_projects(plan: LiaQueryPlan) -> Result<LiaQueryPlan, LiaCompileError> {
    enum Op {
        Enter(LiaQueryPlan),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitAdom,
        ExitPrev(Interval),
        ExitOnce(Interval),
        ExitNext(Interval),
        ExitEventually(Interval),
        ExitSince(Interval),
        ExitUntil(Interval),
        ExitProject,
    }
    let mut ops = vec![Op::Enter(plan)];
    let mut vals: Vec<LiaQueryPlan> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(mut node) => match &mut node {
                LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => {
                    vals.push(node);
                }
                LiaQueryPlan::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(std::mem::replace(
                        q.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(std::mem::replace(
                        q.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Adom(p) => {
                    ops.push(Op::ExitAdom);
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Prev(iv, p) => {
                    ops.push(Op::ExitPrev(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Once(iv, p) => {
                    ops.push(Op::ExitOnce(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Next(iv, p) => {
                    ops.push(Op::ExitNext(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Eventually(iv, p) => {
                    ops.push(Op::ExitEventually(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Since(iv, p, q) => {
                    ops.push(Op::ExitSince(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(
                        q.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Until(iv, p, q) => {
                    ops.push(Op::ExitUntil(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(
                        q.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
                LiaQueryPlan::Project(p) => {
                    ops.push(Op::ExitProject);
                    ops.push(Op::Enter(std::mem::replace(
                        p.as_mut(),
                        LiaQueryPlan::Tp(0),
                    )));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Conj(Box::new(p), Box::new(q)));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitAdom => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Adom(Box::new(p)));
            }
            Op::ExitPrev(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Prev(iv, Box::new(p)));
            }
            Op::ExitOnce(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Once(iv, Box::new(p)));
            }
            Op::ExitNext(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Next(iv, Box::new(p)));
            }
            Op::ExitEventually(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Eventually(iv, Box::new(p)));
            }
            Op::ExitSince(iv) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Since(iv, Box::new(p), Box::new(q)));
            }
            Op::ExitUntil(iv) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaQueryPlan::Until(iv, Box::new(p), Box::new(q)));
            }
            Op::ExitProject => {
                let child = vals.pop().unwrap();
                if let Some(qf) = child.try_to_qf() {
                    let outer_req = qf.min_outer_env_len();
                    let elim = qf.symbolic_elim_1()?;
                    let mut res_plan = LiaQueryPlan::from_qf(&elim);
                    if res_plan.min_env_len() < outer_req && outer_req > 0 {
                        let guard = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                            op: CmpOp::Eq,
                            lhs: ConstIntAffineExpr::Var(outer_req - 1),
                            rhs: ConstIntAffineExpr::Var(outer_req - 1),
                        });
                        res_plan = LiaQueryPlan::Conj(Box::new(guard), Box::new(res_plan));
                    }
                    vals.push(res_plan);
                } else {
                    vals.push(LiaQueryPlan::Project(Box::new(child)));
                }
            }
        }
    }
    Ok(vals.pop().unwrap())
}

fn compile_time_elim_pure_query(
    exec: LiaExecutableQuery,
) -> Result<LiaExecutableQuery, LiaCompileError> {
    enum Op {
        Enter(LiaExecutableQuery),
        ExitNeg,
        ExitAdom,
        ExitConj,
        ExitDisj,
        ExitPrev(Interval),
        ExitOnce(Interval),
        ExitNext(Interval),
        ExitEventually(Interval),
        ExitSince(Interval),
        ExitUntil(Interval),
    }
    let trivial = || LiaExecutableQuery::Affine(LiaQueryPlan::Tp(0));
    let mut ops = vec![Op::Enter(exec)];
    let mut vals: Vec<LiaExecutableQuery> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(mut node) => match &mut node {
                LiaExecutableQuery::Affine(plan) => {
                    let owned_plan = std::mem::replace(plan, LiaQueryPlan::Tp(0));
                    vals.push(LiaExecutableQuery::Affine(compile_time_elim_pure_projects(
                        owned_plan,
                    )?));
                }
                LiaExecutableQuery::Parametric(_) => vals.push(node),
                LiaExecutableQuery::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Adom(p) => {
                    ops.push(Op::ExitAdom);
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(std::mem::replace(q.as_mut(), trivial())));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(std::mem::replace(q.as_mut(), trivial())));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Prev(iv, p) => {
                    ops.push(Op::ExitPrev(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Once(iv, p) => {
                    ops.push(Op::ExitOnce(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Next(iv, p) => {
                    ops.push(Op::ExitNext(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Eventually(iv, p) => {
                    ops.push(Op::ExitEventually(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Since(iv, p, q) => {
                    ops.push(Op::ExitSince(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(q.as_mut(), trivial())));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
                LiaExecutableQuery::Until(iv, p, q) => {
                    ops.push(Op::ExitUntil(iv.clone()));
                    ops.push(Op::Enter(std::mem::replace(q.as_mut(), trivial())));
                    ops.push(Op::Enter(std::mem::replace(p.as_mut(), trivial())));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Neg(Box::new(p)));
            }
            Op::ExitAdom => {
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Adom(Box::new(p)));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Conj(Box::new(p), Box::new(q)));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitPrev(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Prev(iv, Box::new(p)));
            }
            Op::ExitOnce(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Once(iv, Box::new(p)));
            }
            Op::ExitNext(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Next(iv, Box::new(p)));
            }
            Op::ExitEventually(iv) => {
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Eventually(iv, Box::new(p)));
            }
            Op::ExitSince(iv) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Since(iv, Box::new(p), Box::new(q)));
            }
            Op::ExitUntil(iv) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(LiaExecutableQuery::Until(iv, Box::new(p), Box::new(q)));
            }
        }
    }
    Ok(vals.pop().unwrap())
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
    let compiled = compile_lia_program(f)?.ok_or(LiaCompileError::NonAffineProduct)?;
    let mut body = compile_time_elim_pure_query(compiled)?;
    let req_env = f.min_env_len();
    if body.min_env_len() < req_env && req_env > 0 {
        let guard = LiaExecutableQuery::Affine(LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Var(req_env - 1),
            rhs: ConstIntAffineExpr::Var(req_env - 1),
        }));
        body = LiaExecutableQuery::Conj(Box::new(guard), Box::new(body));
    }
    check_exec_abstract(&body)?;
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
            indices: Vec<usize>,
            idx: usize,
        },
        SinceUntilAfterRight {
            p: &'a LiaExecutableQuery,
            q: &'a LiaExecutableQuery,
            pairs: Vec<(usize, usize, usize)>,
            idx: usize,
        },
        SinceUntilAfterMid {
            p: &'a LiaExecutableQuery,
            q: &'a LiaExecutableQuery,
            pairs: Vec<(usize, usize, usize)>,
            idx: usize,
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
                        let bool_lia = matrix
                            .instantiate(cur_env)
                            .ok_or(LiaCompileError::MalformedInterval)?;
                        vals.push(tiered_lia_decide_1(&bool_lia)?.0);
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
                            let delta = trace.ts[cur_i].sub(&trace.ts[cur_i - 1]);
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
                        if cur_i + 1 < trace.ts.len() {
                            let delta = trace.ts[cur_i + 1].sub(&trace.ts[cur_i]);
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
                        let t_i = &trace.ts[cur_i];
                        let lo = match &interval.right {
                            RightBound::Infinite => 0,
                            RightBound::Finite(u) => {
                                let min_t = t_i.sub(u);
                                trace.ts[..=cur_i].partition_point(|t| {
                                    if interval.right_open {
                                        t.le_rat(&min_t)
                                    } else {
                                        t.lt_rat(&min_t)
                                    }
                                })
                            }
                        };
                        let max_t = t_i.sub(&interval.left);
                        let hi_rel = trace.ts[lo..=cur_i].partition_point(|t| {
                            if interval.left_open {
                                t.lt_rat(&max_t)
                            } else {
                                t.le_rat(&max_t)
                            }
                        });
                        let indices: Vec<usize> = (lo..lo + hi_rel).collect();
                        if indices.is_empty() {
                            vals.push(false);
                        } else {
                            let j0 = indices[0];
                            ops.push(Op::TemporalOrStep {
                                p,
                                indices,
                                idx: 0,
                            });
                            ops.push(Op::Enter(p, j0));
                        }
                    }
                    LiaExecutableQuery::Eventually(interval, p) => {
                        let t_i = &trace.ts[cur_i];
                        let min_t = t_i.add(&interval.left);
                        let lo = cur_i
                            + trace.ts[cur_i..].partition_point(|t| {
                                if interval.left_open {
                                    t.le_rat(&min_t)
                                } else {
                                    t.lt_rat(&min_t)
                                }
                            });
                        let hi = match &interval.right {
                            RightBound::Infinite => trace.ts.len(),
                            RightBound::Finite(u) => {
                                let max_t = t_i.add(u);
                                lo + trace.ts[lo..].partition_point(|t| {
                                    if interval.right_open {
                                        t.lt_rat(&max_t)
                                    } else {
                                        t.le_rat(&max_t)
                                    }
                                })
                            }
                        };
                        let indices: Vec<usize> = (lo..hi).collect();
                        if indices.is_empty() {
                            vals.push(false);
                        } else {
                            let j0 = indices[0];
                            ops.push(Op::TemporalOrStep {
                                p,
                                indices,
                                idx: 0,
                            });
                            ops.push(Op::Enter(p, j0));
                        }
                    }
                    LiaExecutableQuery::Since(interval, p, q) => {
                        let t_i = &trace.ts[cur_i];
                        let lo = match &interval.right {
                            RightBound::Infinite => 0,
                            RightBound::Finite(u) => {
                                let min_t = t_i.sub(u);
                                trace.ts[..=cur_i].partition_point(|t| {
                                    if interval.right_open {
                                        t.le_rat(&min_t)
                                    } else {
                                        t.lt_rat(&min_t)
                                    }
                                })
                            }
                        };
                        let max_t = t_i.sub(&interval.left);
                        let hi_rel = trace.ts[lo..=cur_i].partition_point(|t| {
                            if interval.left_open {
                                t.lt_rat(&max_t)
                            } else {
                                t.le_rat(&max_t)
                            }
                        });
                        let pairs: Vec<(usize, usize, usize)> =
                            (lo..lo + hi_rel).map(|j| (j, j + 1, cur_i + 1)).collect();
                        if pairs.is_empty() {
                            vals.push(false);
                        } else {
                            let j0 = pairs[0].0;
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                pairs,
                                idx: 0,
                            });
                            ops.push(Op::Enter(q, j0));
                        }
                    }
                    LiaExecutableQuery::Until(interval, p, q) => {
                        let t_i = &trace.ts[cur_i];
                        let min_t = t_i.add(&interval.left);
                        let lo = cur_i
                            + trace.ts[cur_i..].partition_point(|t| {
                                if interval.left_open {
                                    t.le_rat(&min_t)
                                } else {
                                    t.lt_rat(&min_t)
                                }
                            });
                        let hi = match &interval.right {
                            RightBound::Infinite => trace.ts.len(),
                            RightBound::Finite(u) => {
                                let max_t = t_i.add(u);
                                lo + trace.ts[lo..].partition_point(|t| {
                                    if interval.right_open {
                                        t.lt_rat(&max_t)
                                    } else {
                                        t.le_rat(&max_t)
                                    }
                                })
                            }
                        };
                        let pairs: Vec<(usize, usize, usize)> =
                            (lo..hi).map(|j| (j, cur_i, j)).collect();
                        if pairs.is_empty() {
                            vals.push(false);
                        } else {
                            let j0 = pairs[0].0;
                            ops.push(Op::SinceUntilAfterRight {
                                p,
                                q,
                                pairs,
                                idx: 0,
                            });
                            ops.push(Op::Enter(q, j0));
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
                indices,
                mut idx,
            } => {
                if vals.pop().unwrap() {
                    vals.push(true);
                    continue;
                }
                idx += 1;
                if idx < indices.len() {
                    let j = indices[idx];
                    ops.push(Op::TemporalOrStep { p, indices, idx });
                    ops.push(Op::Enter(p, j));
                } else {
                    vals.push(false);
                }
            }
            Op::SinceUntilAfterRight {
                p,
                q,
                pairs,
                mut idx,
            } => {
                if vals.pop().unwrap() {
                    let (_, k_start, k_end) = pairs[idx];
                    if k_start < k_end {
                        ops.push(Op::SinceUntilAfterMid {
                            p,
                            q,
                            pairs,
                            idx,
                            k_cur: k_start,
                            k_end,
                        });
                        ops.push(Op::Enter(p, k_start));
                        continue;
                    }
                    vals.push(true);
                    continue;
                }
                idx += 1;
                if idx < pairs.len() {
                    let next_j = pairs[idx].0;
                    ops.push(Op::SinceUntilAfterRight { p, q, pairs, idx });
                    ops.push(Op::Enter(q, next_j));
                } else {
                    vals.push(false);
                }
            }
            Op::SinceUntilAfterMid {
                p,
                q,
                pairs,
                mut idx,
                mut k_cur,
                k_end,
            } => {
                if vals.pop().unwrap() {
                    k_cur += 1;
                    if k_cur < k_end {
                        ops.push(Op::SinceUntilAfterMid {
                            p,
                            q,
                            pairs,
                            idx,
                            k_cur,
                            k_end,
                        });
                        ops.push(Op::Enter(p, k_cur));
                        continue;
                    }
                    vals.push(true);
                    continue;
                }
                idx += 1;
                if idx < pairs.len() {
                    let next_j = pairs[idx].0;
                    ops.push(Op::SinceUntilAfterRight { p, q, pairs, idx });
                    ops.push(Op::Enter(q, next_j));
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
    if !trace.is_wf() || anchor >= trace.ts.len() {
        return Err(LiaEvalError::MalformedTrace);
    }
    if !plan.is_wf() {
        return Err(LiaEvalError::InvalidPlan);
    }
    if env.len() < plan.body.min_env_len() {
        return Err(LiaEvalError::MalformedEnv);
    }
    let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
    eval_lia_program(&plan.body, &window, local_idx, env).map_err(LiaEvalError::Compile)
}

fn eval_lia_plan_impl(
    plan: &LiaCTRAPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> bool {
    try_eval_lia_plan_impl(plan, trace, anchor, env)
        .expect("eval_lia_plan precondition violated: trace, env, and plan must be well-formed with anchor < ts.len()")
}

/// Evaluate a certified [`LiaCTRAPlan`] at every anchor `0..trace.ts.len()` in one pass,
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
    if env.len() < plan.body.min_env_len() {
        return Err(LiaEvalError::MalformedEnv);
    }
    let mut out = Vec::with_capacity(trace.ts.len());
    for anchor in 0..trace.ts.len() {
        let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
        out.push(eval_lia_program(&plan.body, &window, local_idx, env).map_err(LiaEvalError::Compile)?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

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
            ts: vec![ExactRat::Small { num: 1, den: 0 }],
            snapshots: vec![IntSnapshot::default()],
            base_idx: 0,
        };
        let forged_empty_ts = IntIndexedTrace {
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
