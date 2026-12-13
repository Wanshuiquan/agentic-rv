//! Two-sided Extended MFOLTL formulas, `PastOnly`, `guaranteed_bound_vars`,
//! `EventGuardedAdom`, finite two-sided `horizon`, and `tighten_real_scopes`.
//!
//! Extracted from `crv-lean/CrvBase.lean`, `CrvBlock1/HorizonLocality.lean`, and
//! `CrvBlock3/ScopeTightening.lean`.

use std::collections::BTreeSet;
use std::fmt;
use vstd::prelude::*;

use crate::interval::{Interval, RightBound};
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::{
    core_formula_all_wf_spec, lra_formula_horizon, lra_formula_view,
    lra_horizon_add, lra_horizon_max, lra_poly_view, lra_poly_wf,
    lra_rat_value, lra_upper_span,
};
#[cfg(verus_keep_ghost)]
use crate::compiler::{lra_need_max, lra_poly_need, lra_var_need};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_eq, rat_le, rat_zero};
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

verus! {

/// Arithmetic polynomial over real-valued variables.
pub enum Poly {
    Const(ExactRat),
    Var(VarId),
    Add(Box<Poly>, Box<Poly>),
    Sub(Box<Poly>, Box<Poly>),
    Mul(Box<Poly>, Box<Poly>),
}

spec fn poly_rats_wf_size(node: Poly) -> nat
    decreases node,
{
    match node {
        Poly::Add(p, q)
        | Poly::Sub(p, q)
        | Poly::Mul(p, q) => 1 + poly_rats_wf_size(*p) + poly_rats_wf_size(*q),
        _ => 1,
    }
}

spec fn poly_rats_wf_work_size(work: Seq<&Poly>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { poly_rats_wf_work_size(work.drop_last()) + poly_rats_wf_size(*work.last()) }
}

spec fn poly_rats_wf_pending(work: Seq<&Poly>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { poly_rats_wf_pending(work.drop_last()) && lra_poly_wf(lra_poly_view(*work.last())) }
}

proof fn lemma_poly_rats_wf_push(work: Seq<&Poly>, node: &Poly)
    ensures
        poly_rats_wf_pending(work.push(node)) == (poly_rats_wf_pending(work) && lra_poly_wf(lra_poly_view(*node))),
        poly_rats_wf_work_size(work.push(node)) == poly_rats_wf_work_size(work) + poly_rats_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

impl Poly {
    pub fn all_rats_wf(&self) -> (b: bool)
        ensures
            b == lra_poly_wf(lra_poly_view(*self)),
    {
        let mut work: Vec<&Poly> = Vec::new();
        work.push(self);
        proof { lemma_poly_rats_wf_push(Seq::empty(), self); }
        while work.len() > 0
            invariant poly_rats_wf_pending(work@) == lra_poly_wf(lra_poly_view(*self)),
            decreases poly_rats_wf_work_size(work@),
        {
            let ghost before = work@;
            let node = work.pop().unwrap();
            let ghost remaining = work@;
            proof {
                assert(before =~= remaining.push(node));
                lemma_poly_rats_wf_push(remaining, node);
            }
            match node {
                Poly::Const(q) => {
                    if !exact_rat_is_wf(q) { return false; }
                }
                Poly::Var(_) => {}
                Poly::Add(p, q)
                | Poly::Sub(p, q)
                | Poly::Mul(p, q) => {
                    let p = &**p;
                    let q = &**q;
                    work.push(q);
                    work.push(p);
                    proof {
                        lemma_poly_rats_wf_push(remaining, q);
                        lemma_poly_rats_wf_push(remaining.push(q), p);
                    }
                }
            }
        }
        true
    }
}

impl ArithAtom {
    pub fn all_rats_wf(&self) -> (b: bool)
        ensures
            b == (lra_poly_wf(lra_poly_view(self.lhs)) && lra_poly_wf(lra_poly_view(self.rhs))),
    {
        self.lhs.all_rats_wf() && self.rhs.all_rats_wf()
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> (need: usize)
        ensures
            need == lra_need_max(
                lra_poly_need(lra_poly_view(self.lhs), depth as nat, usize::MAX as nat),
                lra_poly_need(lra_poly_view(self.rhs), depth as nat, usize::MAX as nat),
            ),
    {
        self.lhs
            .min_env_len_at_u128(depth)
            .max(self.rhs.min_env_len_at_u128(depth))
    }
}

impl Poly {
    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> (need: usize)
        ensures
            need == lra_poly_need(lra_poly_view(*self), depth as nat, usize::MAX as nat),
    {
        let mut req = 0usize;
        let mut work: Vec<&Poly> = Vec::new();
        work.push(self);
        proof { lemma_poly_env_push(Seq::empty(), self, depth); }
        while work.len() > 0
            invariant
                lra_need_max(req as nat, poly_env_pending(work@, depth)) == lra_poly_need(lra_poly_view(*self), depth as nat, usize::MAX as nat),
            decreases poly_rats_wf_work_size(work@),
        {
            let ghost before = work@;
            let node = work.pop().unwrap();
            let ghost rest = work@;
            proof {
                assert(before =~= rest.push(node));
                lemma_poly_env_push(rest, node, depth);
            }
            match node {
                Poly::Const(_) => {}
                Poly::Var(v) => {
                    let need = var_req_at_depth(*v, depth);
                    req = req.max(need);
                }
                Poly::Add(p, q) | Poly::Sub(p, q) | Poly::Mul(p, q) => {
                    let p = &**p;
                    let q = &**q;
                    work.push(q);
                    work.push(p);
                    proof {
                        lemma_poly_env_push(rest, q, depth);
                        lemma_poly_env_push(rest.push(q), p, depth);
                    }
                }
            }
        }
        req
    }
}

#[inline]
pub(crate) fn var_req_at_depth(v: VarId, depth: u128) -> (req: usize)
    ensures
        req == lra_var_need(v as int, depth as nat, usize::MAX as nat),
{
    let vu = v as u128;
    proof { assert(usize::BITS <= 64); }
    if vu >= depth {
        ((vu - depth) + 1).min(usize::MAX as u128) as usize
    } else {
        0
    }
}

spec fn poly_env_node_size(poly: &Poly) -> nat {
    poly_rats_wf_size(*poly)
}

spec fn poly_env_pending(work: Seq<&Poly>, depth: u128) -> nat
    decreases work.len(),
{
    if work.len() == 0 {
        0
    } else {
        lra_need_max(poly_env_pending(work.drop_last(), depth), lra_poly_need(lra_poly_view(*work.last()), depth as nat, usize::MAX as nat))
    }
}

proof fn lemma_poly_env_push(work: Seq<&Poly>, node: &Poly, depth: u128)
    ensures
        poly_env_pending(work.push(node), depth)
            == lra_need_max(poly_env_pending(work, depth), lra_poly_need(lra_poly_view(*node), depth as nat, usize::MAX as nat)),
        poly_rats_wf_work_size(work.push(node)) == poly_rats_wf_work_size(work) + poly_env_node_size(node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

#[derive(Clone, Copy)]
enum PolyEvalCombine { Add, Sub, Mul }

enum PolyEvalWork<'a> {
    Enter(&'a Poly),
    Finish(PolyEvalCombine),
}

spec fn poly_eval_combined(op: PolyEvalCombine, a: real, b: real) -> real {
    match op {
        PolyEvalCombine::Add => a + b,
        PolyEvalCombine::Sub => a - b,
        PolyEvalCombine::Mul => a * b,
    }
}

pub(crate) open spec fn poly_eval_model(p: Poly, env: Seq<ExactRat>) -> Option<real> {
    crate::compiler::lra_real_poly_eval(lra_poly_view(p), crate::compiler::core_lra_real_env(env))
}

spec fn poly_eval_real_values(vals: Seq<ExactRat>) -> Seq<real> {
    crate::compiler::core_lra_real_env(vals)
}

// The outer option distinguishes a malformed stack from the ordinary
// missing-variable failure of the inner option.
spec fn poly_eval_finish(
    work: Seq<PolyEvalWork<'_>>, vals: Seq<real>, env: Seq<ExactRat>,
) -> Option<Option<Seq<real>>>
    decreases work.len(),
{
    if work.len() == 0 { Some(Some(vals)) }
    else {
        let rest = work.drop_last();
        match work.last() {
            PolyEvalWork::Enter(node) => match poly_eval_model(*node, env) {
                Some(x) => poly_eval_finish(rest, vals.push(x), env),
                None => Some(None),
            },
            PolyEvalWork::Finish(op) => if vals.len() < 2 { None } else {
                poly_eval_finish(rest, vals.drop_last().drop_last().push(
                    poly_eval_combined(op, vals[vals.len() as int - 2], vals.last()),
                ), env)
            },
        }
    }
}

spec fn poly_eval_pending_wf(work: Seq<PolyEvalWork<'_>>) -> bool {
    forall|i: int| 0 <= i < work.len() ==>
        match #[trigger] work[i] {
            PolyEvalWork::Enter(node) => lra_poly_wf(lra_poly_view(*node)),
            _ => true,
        }
}

spec fn poly_eval_work_size(work: Seq<PolyEvalWork<'_>>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        poly_eval_work_size(work.drop_last()) + match work.last() {
            PolyEvalWork::Enter(node) => 2 * poly_rats_wf_size(*node),
            _ => 1,
        }
    }
}

proof fn lemma_poly_eval_push(work: Seq<PolyEvalWork<'_>>, step: PolyEvalWork<'_>, vals: Seq<real>, env: Seq<ExactRat>)
    ensures
        poly_eval_pending_wf(work.push(step)) == (poly_eval_pending_wf(work)
            && match step { PolyEvalWork::Enter(node) => lra_poly_wf(lra_poly_view(*node)), _ => true }),
        poly_eval_work_size(work.push(step)) == poly_eval_work_size(work) + match step {
            PolyEvalWork::Enter(node) => 2 * poly_rats_wf_size(*node), _ => 1,
        },
        poly_eval_finish(work.push(step), vals, env) == match step {
            PolyEvalWork::Enter(node) => match poly_eval_model(*node, env) {
                Some(x) => poly_eval_finish(work, vals.push(x), env),
                None => Some(None),
            },
            PolyEvalWork::Finish(op) => if vals.len() < 2 { None } else {
                poly_eval_finish(work, vals.drop_last().drop_last().push(
                    poly_eval_combined(op, vals[vals.len() as int - 2], vals.last()),
                ), env)
            },
        },
{
    assert(work.push(step).drop_last() =~= work);
    if poly_eval_pending_wf(work.push(step)) {
        assert(work.push(step)[work.len() as int] == step);
        assert forall|i: int| 0 <= i < work.len() implies
            match #[trigger] work[i] {
                PolyEvalWork::Enter(node) => lra_poly_wf(lra_poly_view(*node)),
                _ => true,
            } by {
            assert(work[i] == work.push(step)[i]);
        }
    }
}

proof fn lemma_poly_eval_expand(
    work: Seq<PolyEvalWork<'_>>, vals: Seq<real>, env: Seq<ExactRat>,
    node: &Poly, left: &Poly, right: &Poly, op: PolyEvalCombine,
)
    requires
        match (node, op) {
            (Poly::Add(l, r), PolyEvalCombine::Add) | (Poly::Sub(l, r), PolyEvalCombine::Sub)
                | (Poly::Mul(l, r), PolyEvalCombine::Mul) => **l == *left && **r == *right,
            _ => false,
        },
    ensures
        poly_eval_finish(work.push(PolyEvalWork::Enter(node)), vals, env)
            == poly_eval_finish(work.push(PolyEvalWork::Finish(op)).push(PolyEvalWork::Enter(right))
                .push(PolyEvalWork::Enter(left)), vals, env),
        poly_rats_wf_size(*node) == 1 + poly_rats_wf_size(*left) + poly_rats_wf_size(*right),
        lra_poly_wf(lra_poly_view(*node)) ==> lra_poly_wf(lra_poly_view(*left)) && lra_poly_wf(lra_poly_view(*right)),
{
    let join = PolyEvalWork::Finish(op);
    let r = PolyEvalWork::Enter(right);
    let l = PolyEvalWork::Enter(left);
    lemma_poly_eval_push(work, PolyEvalWork::Enter(node), vals, env);
    lemma_poly_eval_push(work.push(join).push(r), l, vals, env);
    if let Some(a) = poly_eval_model(*left, env) {
        lemma_poly_eval_push(work.push(join), r, vals.push(a), env);
        if let Some(b) = poly_eval_model(*right, env) {
            lemma_poly_eval_push(work, join, vals.push(a).push(b), env);
            assert(vals.push(a).push(b).drop_last() =~= vals.push(a));
            assert(vals.push(a).drop_last() =~= vals);
            assert(vals.push(a).push(b)[vals.len() as int] == a);
        }
    }
    match (node, op) {
        (Poly::Add(_, _), PolyEvalCombine::Add) | (Poly::Sub(_, _), PolyEvalCombine::Sub)
            | (Poly::Mul(_, _), PolyEvalCombine::Mul) => {},
        _ => {},
    }
}

fn poly_eval_combine(op: PolyEvalCombine, a: &ExactRat, b: &ExactRat) -> (out: ExactRat)
    requires a.wf(), b.wf(),
    ensures
        out.wf(),
        lra_rat_value(out.view_rat()) == poly_eval_combined(op, lra_rat_value(a.view_rat()), lra_rat_value(b.view_rat())),
{
    let out = match op {
        PolyEvalCombine::Add => a.add(b),
        PolyEvalCombine::Sub => a.sub(b),
        PolyEvalCombine::Mul => a.mul(b),
    };
    proof {
        let x = a.view_rat();
        let y = b.view_rat();
        let raw = match op {
            PolyEvalCombine::Add => crate::num::rat_add(x, y),
            PolyEvalCombine::Sub => crate::num::rat_sub(x, y),
            PolyEvalCombine::Mul => crate::num::rat_mul(x, y),
        };
        match op {
            PolyEvalCombine::Add | PolyEvalCombine::Sub => crate::locality::lemma_time_shift(x, y),
            PolyEvalCombine::Mul => crate::nra_interval_filter::lemma_fraction_arith(x, y),
        }
        crate::locality::lemma_real_fraction_order(out.view_rat(), raw);
    }
    out
}

proof fn lemma_poly_eval_values_push(vals: Seq<ExactRat>, x: ExactRat)
    ensures
        poly_eval_real_values(vals.push(x)) =~= poly_eval_real_values(vals).push(lra_rat_value(x.view_rat())),
        crate::compiler::env_rat_wf(vals.push(x)) == (crate::compiler::env_rat_wf(vals) && x.wf()),
{
    if crate::compiler::env_rat_wf(vals.push(x)) {
        assert(vals.push(x)[vals.len() as int] == x);
        assert forall|i: int| 0 <= i < vals.len() implies (#[trigger] vals[i]).wf() by {
            assert(vals[i] == vals.push(x)[i]);
        }
    }
}

impl Poly {
    #[verifier::spinoff_prover]
    pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> (out: Option<ExactRat>)
            requires lra_poly_wf(lra_poly_view(*self)), crate::compiler::env_rat_wf(env@),
            ensures
                match out {
                    Some(q) => q.wf() && poly_eval_model(*self, env@) == Some(lra_rat_value(q.view_rat())),
                    None => poly_eval_model(*self, env@).is_none(),
                },
    {
        let ghost expected = match poly_eval_model(*self, env@) {
            Some(x) => Some(seq![x]),
            None => None,
        };
        let mut ops = Vec::new();
        let mut vals: Vec<ExactRat> = Vec::new();
        let enter = PolyEvalWork::Enter(self);
        proof {
            lemma_poly_eval_push(ops@, enter, poly_eval_real_values(vals@), env@);
            if let Some(x) = poly_eval_model(*self, env@) {
                assert(poly_eval_real_values(vals@).push(x) =~= seq![x]);
            }
        }
        ops.push(enter);
        while ops.len() > 0
            invariant
                poly_eval_finish(ops@, poly_eval_real_values(vals@), env@) == Some(expected),
                expected == match poly_eval_model(*self, env@) {
                    Some(x) => Some(seq![x]), None => None,
                },
                poly_eval_pending_wf(ops@),
                crate::compiler::env_rat_wf(vals@), crate::compiler::env_rat_wf(env@),
            decreases poly_eval_work_size(ops@),
        {
            let ghost old_ops = ops@;
            let ghost old_vals = vals@;
            let ghost old_real = poly_eval_real_values(old_vals);
            let step = ops.pop().unwrap();
            let ghost rest = ops@;
            proof {
                assert(old_ops =~= rest.push(step));
                lemma_poly_eval_push(rest, step, old_real, env@);
            }
            match step {
                PolyEvalWork::Enter(node) => match node {
                    Poly::Const(q) => {
                        let value = q.clone_rat();
                        proof { lemma_poly_eval_values_push(old_vals, value); }
                        vals.push(value);
                    },
                    Poly::Var(v) => {
                        if *v >= env.len() {
                            assert(poly_eval_model(*node, env@).is_none());
                            return None;
                        }
                        let value = env[*v].clone_rat();
                        proof { lemma_poly_eval_values_push(old_vals, value); }
                        vals.push(value);
                    },
                    Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                        let op = match node {
                            Poly::Add(_, _) => PolyEvalCombine::Add,
                            Poly::Sub(_, _) => PolyEvalCombine::Sub,
                            _ => PolyEvalCombine::Mul,
                        };
                        let join = PolyEvalWork::Finish(op);
                        let right = PolyEvalWork::Enter(&**b);
                        let left = PolyEvalWork::Enter(&**a);
                        proof {
                            lemma_poly_eval_expand(rest, old_real, env@, node, &**a, &**b, op);
                            lemma_poly_eval_push(rest, join, old_real, env@);
                            lemma_poly_eval_push(rest.push(join), right, old_real, env@);
                            lemma_poly_eval_push(rest.push(join).push(right), left, old_real, env@);
                        }
                        ops.push(join);
                        ops.push(right);
                        ops.push(left);
                    },
                },
                PolyEvalWork::Finish(op) => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    let ghost mid = vals@.push(a);
                    proof {
                        assert(mid.push(b) =~= old_vals);
                        lemma_poly_eval_values_push(vals@, a);
                        lemma_poly_eval_values_push(mid, b);
                        assert(poly_eval_real_values(vals@) =~= old_real.drop_last().drop_last());
                        assert(old_real[old_real.len() as int - 2] == lra_rat_value(a.view_rat()));
                        assert(old_real.last() == lra_rat_value(b.view_rat()));
                    }
                    let out = poly_eval_combine(op, &a, &b);
                    proof { lemma_poly_eval_values_push(vals@, out); }
                    vals.push(out);
                },
            }
        }
        vals.pop()
    }
}

impl ArithAtom {
    pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> (out: Option<bool>)
            requires
                lra_poly_wf(lra_poly_view(self.lhs)), lra_poly_wf(lra_poly_view(self.rhs)),
                crate::compiler::env_rat_wf(env@),
            ensures out == match (poly_eval_model(self.lhs, env@), poly_eval_model(self.rhs, env@)) {
                (Some(l), Some(r)) => Some(crate::compiler::lra_real_cmp(self.op, l, r)),
                _ => None,
            },
    {
        let l = self.lhs.eval_rat_wf(env)?;
        let r = self.rhs.eval_rat_wf(env)?;
        let result = self.op.eval_rat(&l, &r);
        proof {
            crate::locality::lemma_real_fraction_order(l.view_rat(), r.view_rat());
            crate::locality::lemma_real_fraction_order(r.view_rat(), l.view_rat());
        }
        Some(result)
    }
}

} // verus!

impl_iter_ast! {
    ty: Poly,
    eq: true,
    dummy: Poly::Var(0),
    leaves_tuple: [Const, Var],
    leaves_struct: [],
    unary: [],
    unary_scalar: [],
    binary: [Add, Sub, Mul],
    binary_scalar: [],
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

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<ExactRat> {
        self.try_eval_rat(env)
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

verus! {

/// Arithmetic comparison atom over `Poly`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ArithAtom {
    pub op: CmpOp,
    pub lhs: Poly,
    pub rhs: Poly,
}

} // verus!

impl ArithAtom {
    pub fn new(op: CmpOp, lhs: Poly, rhs: Poly) -> Self {
        Self { op, lhs, rhs }
    }

    pub(crate) fn min_env_raw_u128(&self) -> u128 {
        self.lhs.min_env_raw_u128().max(self.rhs.min_env_raw_u128())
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

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<bool> {
        self.try_eval_rat(env)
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
        match (*a, *b, res) {
            (None, None, None) => true,
            (None, Some(y), None) => true,
            (Some(x), None, None) => true,
            (Some(x), Some(y), Some(z)) => rat_eq(z.view_rat(), rat_add(x.view_rat(), y.view_rat())),
            _ => false,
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
        match (*a, *b, res) {
            (None, None, None) => true,
            (None, Some(y), None) => true,
            (Some(x), None, None) => true,
            (Some(x), Some(y), Some(z)) => rat_eq(z.view_rat(), if rat_le(x.view_rat(), y.view_rat()) { y.view_rat() } else { x.view_rat() }),
            _ => false,
        },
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
        match res { Some(z) => z.wf(), None => true },
        match (interval.right, res) {
            (RightBound::Infinite, None) => true,
            (RightBound::Finite(x), Some(z)) => rat_eq(z.view_rat(), x.view_rat()),
            _ => false,
        },
{
    match &interval.right {
        RightBound::Infinite => None,
        RightBound::Finite(u) => Some(u.clone_rat()),
    }
}

} // verus!

verus! {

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

} // verus!

impl_iter_ast! {
    ty: CoreFormula,
    eq: true,
    dummy: CoreFormula::Tp(0),
    leaves_tuple: [Atom, Tp],
    leaves_struct: [Rel { rel, args }],
    unary: [Neg, ExAdom, ExR],
    unary_scalar: [Prev, Once, Next, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

verus! {

enum HorizonStep<'a> {
    Visit(&'a CoreFormula),
    Max,
    Past(Option<ExactRat>),
    Future(Option<ExactRat>),
    Since(Option<ExactRat>),
    Until(Option<ExactRat>),
}

#[cfg(verus_keep_ghost)]
type RealHorizon = (Option<real>, Option<real>);

spec fn real_bound(q: Option<ExactRat>) -> Option<real> {
    match q { Some(q) => Some(lra_rat_value(q.view_rat())), None => None }
}

spec fn bound_wf(q: Option<ExactRat>) -> bool {
    match q { Some(q) => q.wf(), None => true }
}

spec fn real_horizon(h: HorizonPair) -> RealHorizon {
    (real_bound(h.past), real_bound(h.future))
}

spec fn combine_horizon(a: RealHorizon, b: RealHorizon) -> RealHorizon {
    (lra_horizon_max(a.0, b.0), lra_horizon_max(a.1, b.1))
}

spec fn add_horizon_span(h: RealHorizon, span: Option<real>, past: bool) -> RealHorizon {
    if past { (lra_horizon_add(span, h.0), h.1) }
    else { (h.0, lra_horizon_add(span, h.1)) }
}

spec fn horizon_model(f: CoreFormula) -> RealHorizon {
    lra_formula_horizon(lra_formula_view(f))
}

spec fn horizon_count(f: CoreFormula) -> nat
    decreases f,
{
    match f {
        CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
        | CoreFormula::Prev(_, p) | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p) | CoreFormula::Eventually(_, p) => 2 + horizon_count(*p),
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => 2 + horizon_count(*p) + horizon_count(*q),
        _ => 1,
    }
}

spec fn horizon_weight(work: Seq<HorizonStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { horizon_weight(work.drop_last()) + match work.last() {
        HorizonStep::Visit(f) => horizon_count(*f),
        _ => 1nat,
    } }
}

spec fn horizon_sufficient(work: Seq<HorizonStep>, n: nat) -> bool
    decreases work.len(),
{
    if work.len() == 0 { n == 1 }
    else {
        let rest = work.drop_last();
        match work.last() {
            HorizonStep::Visit(f) => core_formula_all_wf_spec(*f) && horizon_sufficient(rest,n+1),
            HorizonStep::Max => n >= 2 && horizon_sufficient(rest,(n-1) as nat),
            HorizonStep::Past(u) | HorizonStep::Future(u) => n >= 1 && bound_wf(u) && horizon_sufficient(rest,n),
            HorizonStep::Since(u) | HorizonStep::Until(u) => n >= 2 && bound_wf(u) && horizon_sufficient(rest,(n-1) as nat),
        }
    }
}

spec fn horizon_interpret(work: Seq<HorizonStep>, hs: Seq<RealHorizon>) -> RealHorizon
    decreases work.len(),
{
    if work.len() == 0 { hs[0] } else {
        let rest = work.drop_last();
        let top = hs.last();
        let left = hs[hs.len() - 2];
        let combined = combine_horizon(left,top);
        match work.last() {
            HorizonStep::Visit(f) => horizon_interpret(rest,hs.push(horizon_model(*f))),
            HorizonStep::Max => horizon_interpret(rest,hs.drop_last().drop_last().push(combined)),
            HorizonStep::Past(u) => horizon_interpret(rest,hs.drop_last().push(add_horizon_span(top,real_bound(u),true))),
            HorizonStep::Future(u) => horizon_interpret(rest,hs.drop_last().push(add_horizon_span(top,real_bound(u),false))),
            HorizonStep::Since(u) => horizon_interpret(rest,hs.drop_last().drop_last().push(add_horizon_span(combined,real_bound(u),true))),
            HorizonStep::Until(u) => horizon_interpret(rest,hs.drop_last().drop_last().push(add_horizon_span(combined,real_bound(u),false))),
        }
    }
}

proof fn lemma_horizon_push(work: Seq<HorizonStep>, op: HorizonStep)
    ensures
        work.push(op).drop_last() == work,
        work.push(op).last() == op,
        horizon_weight(work.push(op)) == horizon_weight(work) + match op {
            HorizonStep::Visit(f) => horizon_count(*f), _ => 1nat,
        },
{
    assert(work.push(op).drop_last() =~= work);
}

proof fn lemma_horizon_binary(work: Seq<HorizonStep>, hs: Seq<RealHorizon>, p: &CoreFormula, q: &CoreFormula, op: HorizonStep)
    requires
        horizon_sufficient(work,hs.len()+1),
        core_formula_all_wf_spec(*p), core_formula_all_wf_spec(*q),
        match op { HorizonStep::Max => true, HorizonStep::Since(u) | HorizonStep::Until(u) => bound_wf(u), _ => false },
    ensures
        ({
            let extended = work.push(op).push(HorizonStep::Visit(q)).push(HorizonStep::Visit(p));
            let joined = combine_horizon(horizon_model(*p),horizon_model(*q));
            let expected = match op {
                HorizonStep::Since(u) => add_horizon_span(joined,real_bound(u),true),
                HorizonStep::Until(u) => add_horizon_span(joined,real_bound(u),false),
                _ => joined,
            };
            &&& horizon_sufficient(extended,hs.len())
            &&& horizon_interpret(extended,hs) == horizon_interpret(work,hs.push(expected))
            &&& horizon_weight(extended) == horizon_weight(work) + 1 + horizon_count(*p) + horizon_count(*q)
        }),
{
    let after = work.push(op);
    let right = after.push(HorizonStep::Visit(q));
    lemma_horizon_push(work,op);
    lemma_horizon_push(after,HorizonStep::Visit(q));
    lemma_horizon_push(right,HorizonStep::Visit(p));
    assert(hs.push(horizon_model(*p)).push(horizon_model(*q)).drop_last().drop_last() =~= hs);
    reveal_with_fuel(horizon_sufficient,4);
    reveal_with_fuel(horizon_interpret,4);
}

proof fn lemma_horizon_unary(work: Seq<HorizonStep>, hs: Seq<RealHorizon>, p: &CoreFormula, op: HorizonStep)
    requires
        horizon_sufficient(work,hs.len()+1), core_formula_all_wf_spec(*p),
        match op { HorizonStep::Past(u) | HorizonStep::Future(u) => bound_wf(u), _ => false },
    ensures
        ({
            let extended = work.push(op).push(HorizonStep::Visit(p));
            let h = horizon_model(*p);
            let expected = match op {
                HorizonStep::Past(u) => add_horizon_span(h,real_bound(u),true),
                HorizonStep::Future(u) => add_horizon_span(h,real_bound(u),false),
                _ => h,
            };
            &&& horizon_sufficient(extended,hs.len())
            &&& horizon_interpret(extended,hs) == horizon_interpret(work,hs.push(expected))
            &&& horizon_weight(extended) == horizon_weight(work) + 1 + horizon_count(*p)
        }),
{
    let after = work.push(op);
    lemma_horizon_push(work,op);
    lemma_horizon_push(after,HorizonStep::Visit(p));
    assert(hs.push(horizon_model(*p)).drop_last() =~= hs);
    reveal_with_fuel(horizon_sufficient,3);
    reveal_with_fuel(horizon_interpret,3);
}

fn horizon_span(i: &Interval) -> (out: Option<ExactRat>)
    requires i.wf(),
    ensures bound_wf(out), real_bound(out) == lra_upper_span(*i),
{
    let res = interval_upper_span(i);
    proof {
        if let (RightBound::Finite(x), Some(y)) = (&i.right,&res) {
            let a = x.view_rat();
            let b = y.view_rat();
            assert(a.0 as real / a.1 as real == b.0 as real / b.1 as real)
                by (nonlinear_arith) requires a.1 > 0, b.1 > 0, a.0*b.1 == b.0*a.1;
        }
    }
    res
}

fn horizon_combine_max(a: &Option<ExactRat>, b: &Option<ExactRat>) -> (out: Option<ExactRat>)
    requires bound_wf(*a), bound_wf(*b),
    ensures bound_wf(out), real_bound(out) == lra_horizon_max(real_bound(*a),real_bound(*b)),
{
    let out = horizon_max(a,b);
    proof {
        if let (Some(x),Some(y),Some(z)) = (a,b,&out) {
            let x = x.view_rat();
            let y = y.view_rat();
            let z = z.view_rat();
            assert(rat_le(x,y) <==> (x.0 as real / x.1 as real <= y.0 as real / y.1 as real))
                by (nonlinear_arith) requires x.1 > 0, y.1 > 0;
            let w = if rat_le(x,y) { y } else { x };
            assert(w.0 as real / w.1 as real == z.0 as real / z.1 as real)
                by (nonlinear_arith) requires w.1 > 0, z.1 > 0, w.0*z.1 == z.0*w.1;
        }
    }
    out
}

fn horizon_combine_add(a: &Option<ExactRat>, b: &Option<ExactRat>) -> (out: Option<ExactRat>)
    requires bound_wf(*a), bound_wf(*b),
    ensures bound_wf(out), real_bound(out) == lra_horizon_add(real_bound(*a),real_bound(*b)),
{
    let out = horizon_add(a,b);
    proof {
        if let (Some(x),Some(y),Some(z)) = (a,b,&out) {
            let x = x.view_rat();
            let y = y.view_rat();
            let z = z.view_rat();
            assert(z.0 as real / z.1 as real == x.0 as real / x.1 as real + y.0 as real / y.1 as real)
                by (nonlinear_arith) requires x.1>0, y.1>0, z.1>0, rat_eq(z,rat_add(x,y));
        }
    }
    out
}

impl CoreFormula {
    pub(crate) fn horizon_wf(&self) -> (out: HorizonPair)
        requires core_formula_all_wf_spec(*self),
        ensures
            out.wf(),
            match out.past { Some(p) => Some(lra_rat_value(p.view_rat())), None => None }
                == lra_formula_horizon(lra_formula_view(*self)).0,
            match out.future { Some(f) => Some(lra_rat_value(f.view_rat())), None => None }
                == lra_formula_horizon(lra_formula_view(*self)).1,
    {
        let mut work = Vec::new();
        let mut values: Vec<HorizonPair> = Vec::new();
        proof {
            lemma_horizon_push(work@,HorizonStep::Visit(self));
            let hs = values@.map_values(|v: HorizonPair| real_horizon(v));
            assert(hs.push(horizon_model(*self))[0] == horizon_model(*self));
            reveal_with_fuel(horizon_interpret,2);
            reveal_with_fuel(horizon_sufficient,2);
        }
        work.push(HorizonStep::Visit(self));
        while work.len() > 0
            invariant
                horizon_sufficient(work@,values@.len()),
                horizon_interpret(work@,values@.map_values(|v: HorizonPair| real_horizon(v))) == horizon_model(*self),
                forall|i: int| 0 <= i < values@.len() ==> (#[trigger] values@[i]).wf(),
            decreases horizon_weight(work@),
        {
            let ghost before = work@;
            let ghost old_values = values@;
            let ghost hs = old_values.map_values(|v: HorizonPair| real_horizon(v));
            let task = work.pop().unwrap();
            let ghost rest = work@;
            assert(before =~= rest.push(task));
            assert(before.last() == task);
            assert(horizon_weight(before) == horizon_weight(rest) + match task {
                HorizonStep::Visit(f) => horizon_count(*f), _ => 1nat,
            });
            let out = match task {
                HorizonStep::Visit(f) => {
                    let (p, right, step) = match f {
                        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                            let out = HorizonPair { past: Some(ExactRat::zero()), future: Some(ExactRat::zero()) };
                            proof {
                                assert(0real / 1real == 0real) by (nonlinear_arith);
                                assert(real_horizon(out) == horizon_model(*f));
                            }
                            values.push(out);
                            assert(values@.map_values(|v: HorizonPair| real_horizon(v)) =~= hs.push(real_horizon(out)));
                            continue;
                        },
                        CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                            assert(horizon_model(*f) == horizon_model(**p));
                            proof { lemma_horizon_push(rest,HorizonStep::Visit(&**p)); }
                            work.push(HorizonStep::Visit(&**p));
                            continue;
                        },
                        CoreFormula::Conj(p,q) | CoreFormula::Disj(p,q) => (&**p,Some(&**q),HorizonStep::Max),
                        CoreFormula::Since(i,p,q) => (&**p,Some(&**q),HorizonStep::Since(horizon_span(i))),
                        CoreFormula::Until(i,p,q) => (&**p,Some(&**q),HorizonStep::Until(horizon_span(i))),
                        CoreFormula::Prev(i,p) | CoreFormula::Once(i,p) => (&**p,None,HorizonStep::Past(horizon_span(i))),
                        CoreFormula::Next(i,p) | CoreFormula::Eventually(i,p) => (&**p,None,HorizonStep::Future(horizon_span(i))),
                    };
                    assert(horizon_model(*f) == match (right,step) {
                        (Some(q),HorizonStep::Since(u)) => add_horizon_span(combine_horizon(horizon_model(*p),horizon_model(*q)),real_bound(u),true),
                        (Some(q),HorizonStep::Until(u)) => add_horizon_span(combine_horizon(horizon_model(*p),horizon_model(*q)),real_bound(u),false),
                        (Some(q),HorizonStep::Max) => combine_horizon(horizon_model(*p),horizon_model(*q)),
                        (None,HorizonStep::Past(u)) => add_horizon_span(horizon_model(*p),real_bound(u),true),
                        (None,HorizonStep::Future(u)) => add_horizon_span(horizon_model(*p),real_bound(u),false),
                        _ => arbitrary(),
                    });
                    if let Some(q) = right {
                        proof { lemma_horizon_binary(rest,hs,p,q,step); }
                        work.push(step);
                        work.push(HorizonStep::Visit(q));
                    } else {
                        proof { lemma_horizon_unary(rest,hs,p,step); }
                        work.push(step);
                    }
                    work.push(HorizonStep::Visit(p));
                    continue;
                },
                HorizonStep::Past(ref u) | HorizonStep::Future(ref u) => {
                    let h = values.pop().unwrap();
                    if matches!(task,HorizonStep::Past(_)) {
                        HorizonPair { past: horizon_combine_add(u,&h.past), future: h.future }
                    } else {
                        HorizonPair { past: h.past, future: horizon_combine_add(u,&h.future) }
                    }
                },
                HorizonStep::Max | HorizonStep::Since(_) | HorizonStep::Until(_) => {
                    let b = values.pop().unwrap();
                    let a = values.pop().unwrap();
                    let past = horizon_combine_max(&a.past,&b.past);
                    let future = horizon_combine_max(&a.future,&b.future);
                    match task {
                        HorizonStep::Since(u) => HorizonPair { past: horizon_combine_add(&u,&past), future },
                        HorizonStep::Until(u) => HorizonPair { past, future: horizon_combine_add(&u,&future) },
                        _ => HorizonPair { past, future },
                    }
                },
            };
            let ghost remaining = values@;
            assert(remaining.map_values(|v: HorizonPair| real_horizon(v)) =~=
                if matches!(task,HorizonStep::Past(_) | HorizonStep::Future(_)) { hs.drop_last() }
                else { hs.drop_last().drop_last() });
            values.push(out);
            assert(values@.map_values(|v: HorizonPair| real_horizon(v)) =~=
                remaining.map_values(|v: HorizonPair| real_horizon(v)).push(real_horizon(out)));
        }
        values.pop().unwrap()
    }
}

} // verus!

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
        crate::compiler::lra_source_guarded(self)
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
