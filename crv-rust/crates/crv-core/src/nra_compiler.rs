//! Stage B Parametric Cohen–Hörmander real quantifier elimination (`QFPolyFormula`,
//! `ParamPoly`), `fmt.pdf` Theorem 13.19 compile-time RQC template collapse
//! (`rqc_collapse_core`), and bounded-horizon two-sided temporal NRA compiler
//! (`compile_nra`, `eval_nra_plan`), corresponding to `CrvBlock6/SymbolicNRA.lean`
//! and `CrvBlock6/RqcNRA.lean`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::OnceLock;

use vstd::prelude::*;

use crate::compiler::{CompileError, ConstAffineAtom, ConstAffineExpr, QFLinearFormula};
#[cfg(verus_keep_ghost)]
use crate::compiler::{
    core_formula_min_env_spec, core_lra_real_env, env_rat_wf, eval_lra_formula_bounds, eval_lra_spec,
    lra_eval_tree_need, lra_formula_eval_tree, lra_need_max, lra_needs_max, lra_poly_need, lra_var_need,
};
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::{core_formula_all_wf_spec, lra_formula_view, lra_poly_view, lra_poly_wf, lra_rat_value, LraPoly};
#[cfg(verus_keep_ghost)]
use crate::trace::window_bounds;
pub use crate::compiler::NraEvalError;
use crate::ast_macros::{verified_future_window_range, verified_past_window_range};
use crate::formula::{ArithAtom, CoreFormula, Poly, VarId, var_req_at_depth};
use crate::interval::Interval;
use crate::nra_rqc::{
    BoolNRA, Sign3, cmp_holds_sign, nra_decide_1, split_insert_table,
};
use crate::num::ExactRat;
use crate::rqc::CmpOp;
use crate::trace::{IndexedTrace, exact_rat_is_wf};

#[cfg(verus_keep_ghost)]
use crate::locality::{lemma_core_formula_window_local, lemma_core_horizon, lemma_window_exists};

verus! {

/// Quantifier-free polynomial Boolean formula (`CRV.QFPolyFormula`).
pub enum QFPolyFormula {
    Atom(ArithAtom),
    Neg(Box<QFPolyFormula>),
    Conj(Box<QFPolyFormula>, Box<QFPolyFormula>),
    Disj(Box<QFPolyFormula>, Box<QFPolyFormula>),
}

pub(crate) open spec fn nra_qf_eval_model(f: QFPolyFormula, env: Seq<ExactRat>) -> Option<bool>
    decreases f,
{
    match f {
        QFPolyFormula::Atom(a) => match (crate::formula::poly_eval_model(a.lhs, env), crate::formula::poly_eval_model(a.rhs, env)) {
            (Some(l), Some(r)) => Some(crate::compiler::lra_real_cmp(a.op, l, r)),
            _ => None,
        },
        QFPolyFormula::Neg(p) => match nra_qf_eval_model(*p, env) {
            Some(b) => Some(!b), None => None,
        },
        QFPolyFormula::Conj(p, q) => match nra_qf_eval_model(*p, env) {
            Some(true) => nra_qf_eval_model(*q, env), val => val,
        },
        QFPolyFormula::Disj(p, q) => match nra_qf_eval_model(*p, env) {
            Some(false) => nra_qf_eval_model(*q, env), val => val,
        },
    }
}

spec fn nra_qf_total(f:QFPolyFormula,env:Seq<ExactRat>) -> bool
    decreases f,
{
    match f {
        QFPolyFormula::Atom(_) => nra_qf_eval_model(f,env)==Some(true),
        QFPolyFormula::Neg(p) => !nra_qf_total(*p,env),
        QFPolyFormula::Conj(p,r) => nra_qf_total(*p,env) && nra_qf_total(*r,env),
        QFPolyFormula::Disj(p,r) => nra_qf_total(*p,env) || nra_qf_total(*r,env),
    }
}

spec fn nra_qf_eval_mode(f:QFPolyFormula,env:Seq<ExactRat>,closed:bool) -> Option<bool> {
    if closed { Some(nra_qf_total(f,env)) } else { nra_qf_eval_model(f,env) }
}

enum NraQfEvalOp<'a> {
    Enter(&'a QFPolyFormula),
    Neg,
    AfterLeft(&'a QFPolyFormula, bool),
}

spec fn nra_qf_eval_finish(
    ops: Seq<NraQfEvalOp<'_>>, vals: Seq<bool>, env: Seq<ExactRat>, closed: bool,
) -> Option<Option<Seq<bool>>>
    decreases ops.len(),
{
    if ops.len() == 0 { Some(Some(vals)) }
    else {
        let rest = ops.drop_last();
        match ops.last() {
            NraQfEvalOp::Enter(f) => match nra_qf_eval_mode(*f, env, closed) {
                Some(b) => nra_qf_eval_finish(rest, vals.push(b), env, closed),
                None => Some(None),
            },
            NraQfEvalOp::Neg => if vals.len() == 0 { None } else {
                nra_qf_eval_finish(rest, vals.drop_last().push(!vals.last()), env, closed)
            },
            NraQfEvalOp::AfterLeft(f, done) => if vals.len() == 0 { None } else {
                if vals.last() == done { nra_qf_eval_finish(rest, vals, env, closed) }
                else {
                    match nra_qf_eval_mode(*f, env, closed) {
                        Some(b) => nra_qf_eval_finish(rest, vals.drop_last().push(b), env, closed),
                        None => Some(None),
                    }
                }
            },
        }
    }
}

spec fn nra_qf_eval_ops_wf(ops: Seq<NraQfEvalOp<'_>>) -> bool {
    forall|i: int| 0 <= i < ops.len() ==> match #[trigger] ops[i] {
        NraQfEvalOp::Enter(f) | NraQfEvalOp::AfterLeft(f, _) => nra_qf_wf(*f),
        _ => true,
    }
}

spec fn nra_qf_eval_cost(ops: Seq<NraQfEvalOp<'_>>) -> nat
    decreases ops.len(),
{
    if ops.len() == 0 { 0 }
    else {
        nra_qf_eval_cost(ops.drop_last()) + match ops.last() {
            NraQfEvalOp::Enter(f) => 2 * nra_qf_wf_size(*f),
            NraQfEvalOp::AfterLeft(f, _) => 2 * nra_qf_wf_size(*f) + 1,
            _ => 1,
        }
    }
}

proof fn lemma_nra_qf_eval_push(ops: Seq<NraQfEvalOp<'_>>, op: NraQfEvalOp<'_>, vals: Seq<bool>, env: Seq<ExactRat>, closed: bool)
    ensures
        nra_qf_eval_cost(ops.push(op)) == nra_qf_eval_cost(ops) + match op {
            NraQfEvalOp::Enter(f) => 2 * nra_qf_wf_size(*f),
            NraQfEvalOp::AfterLeft(f, _) => 2 * nra_qf_wf_size(*f) + 1,
            _ => 1,
        },
        nra_qf_eval_ops_wf(ops.push(op)) == (nra_qf_eval_ops_wf(ops) && match op {
            NraQfEvalOp::Enter(f) | NraQfEvalOp::AfterLeft(f, _) => nra_qf_wf(*f),
            _ => true,
        }),
        nra_qf_eval_finish(ops.push(op), vals, env, closed) == match op {
            NraQfEvalOp::Enter(f) => match nra_qf_eval_mode(*f, env, closed) {
                Some(b) => nra_qf_eval_finish(ops, vals.push(b), env, closed),
                None => Some(None),
            },
            NraQfEvalOp::Neg => if vals.len() == 0 { None } else {
                nra_qf_eval_finish(ops, vals.drop_last().push(!vals.last()), env, closed)
            },
            NraQfEvalOp::AfterLeft(f, done) => if vals.len() == 0 { None } else {
                if vals.last() == done { nra_qf_eval_finish(ops, vals, env, closed) }
                else {
                    match nra_qf_eval_mode(*f, env, closed) {
                        Some(b) => nra_qf_eval_finish(ops, vals.drop_last().push(b), env, closed),
                        None => Some(None),
                    }
                }
            },
        },
{
    assert(ops.push(op).drop_last() =~= ops);
    if nra_qf_eval_ops_wf(ops.push(op)) {
        assert(ops.push(op)[ops.len() as int] == op);
        assert forall|i: int| 0 <= i < ops.len() implies match #[trigger] ops[i] {
            NraQfEvalOp::Enter(f) | NraQfEvalOp::AfterLeft(f, _) => nra_qf_wf(*f),
            _ => true,
        } by {
            assert(ops[i] == ops.push(op)[i]);
        }
    }
}

impl QFPolyFormula {
    #[verifier::spinoff_prover]
    pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> (out: Option<bool>)
            requires
                crate::lra_rqc_philly::lra_formula_wf(lra_formula_view(nra_qf_formula_spec(*self))),
                env_rat_wf(env@),
            ensures out == nra_qf_eval_model(*self, env@),
    {
        self.eval_rat_mode(env, false)
    }

    #[verifier::spinoff_prover]
    fn eval_rat_mode(&self, env: &[ExactRat], closed: bool) -> (out: Option<bool>)
            requires
                crate::lra_rqc_philly::lra_formula_wf(lra_formula_view(nra_qf_formula_spec(*self))),
                env_rat_wf(env@),
            ensures out == nra_qf_eval_mode(*self, env@, closed),
    {
        let ghost expected = match nra_qf_eval_mode(*self, env@, closed) {
            Some(b) => Some(seq![b]), None => None,
        };
        let mut ops = Vec::new();
        let mut vals = Vec::new();
        let enter = NraQfEvalOp::Enter(self);
        proof {
            lemma_nra_qf_eval_push(ops@, enter, vals@, env@, closed);
            if let Some(b) = nra_qf_eval_mode(*self, env@, closed) { assert(vals@.push(b) =~= seq![b]); }
        }
        ops.push(enter);
        while ops.len() > 0
            invariant
                nra_qf_eval_ops_wf(ops@), env_rat_wf(env@),
                nra_qf_eval_finish(ops@, vals@, env@, closed) == Some(expected),
                expected == match nra_qf_eval_mode(*self, env@, closed) {
                    Some(b) => Some(seq![b]), None => None,
                },
            decreases nra_qf_eval_cost(ops@),
        {
            let ghost prior = ops@;
            let ghost vals_before = vals@;
            let next = ops.pop().unwrap();
            let ghost rest = ops@;
            proof {
                assert(prior =~= rest.push(next));
                lemma_nra_qf_eval_push(rest, next, vals@, env@, closed);
            }
            match next {
                NraQfEvalOp::Enter(f) => match f {
                    QFPolyFormula::Atom(a) => {
                        let value = a.eval_rat_wf(env);
                        let outcome = if closed && value.is_none() { Some(false) } else { value };
                        assert(outcome == nra_qf_eval_mode(*f, env@, closed));
                        vals.push(outcome?);
                    },
                    QFPolyFormula::Neg(p) => {
                        let after = NraQfEvalOp::Neg;
                        let child = NraQfEvalOp::Enter(&**p);
                        proof {
                            lemma_nra_qf_eval_push(rest, after, vals@, env@, closed);
                            lemma_nra_qf_eval_push(rest.push(after), child, vals@, env@, closed);
                            if let Some(b) = nra_qf_eval_mode(**p, env@, closed) {
                                lemma_nra_qf_eval_push(rest, after, vals@.push(b), env@, closed);
                                assert(vals@.push(b).drop_last() =~= vals@);
                            }
                        }
                        ops.push(after);
                        ops.push(child);
                    },
                    QFPolyFormula::Conj(p, q) | QFPolyFormula::Disj(p, q) => {
                        let short = matches!(f, QFPolyFormula::Disj(_, _));
                        let after = NraQfEvalOp::AfterLeft(&**q, short);
                        let child = NraQfEvalOp::Enter(&**p);
                        proof {
                            lemma_nra_qf_eval_push(rest, after, vals@, env@, closed);
                            lemma_nra_qf_eval_push(rest.push(after), child, vals@, env@, closed);
                            if let Some(b) = nra_qf_eval_mode(**p, env@, closed) {
                                lemma_nra_qf_eval_push(rest, after, vals@.push(b), env@, closed);
                                assert(vals@.push(b).drop_last() =~= vals@);
                            }
                        }
                        ops.push(after);
                        ops.push(child);
                    },
                },
                NraQfEvalOp::Neg => {
                    let b = vals.pop().unwrap();
                    vals.push(!b);
                },
                NraQfEvalOp::AfterLeft(q, short) => {
                    if *vals.last().unwrap() != short {
                        vals.pop();
                        let child = NraQfEvalOp::Enter(q);
                        proof {
                            assert(vals@ =~= vals_before.drop_last());
                            lemma_nra_qf_eval_push(rest, child, vals@, env@, closed);
                        }
                        ops.push(child);
                    }
                },
            }
        }
        vals.pop()
    }
}

proof fn lemma_nra_qf_eval_defined_sound(
    q: QFPolyFormula, env: Seq<ExactRat>, t: IndexedTrace, i: int, lo: int, hi: int,
)
    requires nra_qf_eval_model(q, env).is_some(),
    ensures
        nra_qf_eval_model(q, env).unwrap() == crate::compiler::lra_eval_tree(
            crate::compiler::lra_formula_eval_tree(lra_formula_view(nra_qf_formula_spec(q))),
            t, i, core_lra_real_env(env), lo, hi,
        ),
    decreases q,
{
    match q {
        QFPolyFormula::Atom(_) => {},
        QFPolyFormula::Neg(p) => lemma_nra_qf_eval_defined_sound(*p, env, t, i, lo, hi),
        QFPolyFormula::Conj(p, q) => {
            lemma_nra_qf_eval_defined_sound(*p, env, t, i, lo, hi);
            if nra_qf_eval_model(*p, env) == Some(true) {
                lemma_nra_qf_eval_defined_sound(*q, env, t, i, lo, hi);
            }
        },
        QFPolyFormula::Disj(p, q) => {
            lemma_nra_qf_eval_defined_sound(*p, env, t, i, lo, hi);
            if nra_qf_eval_model(*p, env) == Some(false) {
                lemma_nra_qf_eval_defined_sound(*q, env, t, i, lo, hi);
            }
        },
    }
}

} // verus!

fn trivial_qf_poly_leaf() -> QFPolyFormula {
    QFPolyFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::Var(0), Poly::Var(0)))
}

impl_iter_ast! {
    ty: QFPolyFormula,
    eq: true,
    dummy: trivial_qf_poly_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

/// Pure existential real-arithmetic formula (`CRV.PureNRA`).
pub enum PureNRA {
    Atom(ArithAtom),
    Neg(Box<PureNRA>),
    Conj(Box<PureNRA>, Box<PureNRA>),
    Disj(Box<PureNRA>, Box<PureNRA>),
    Ex(Box<PureNRA>),
}

fn trivial_pure_nra_leaf() -> PureNRA {
    PureNRA::Atom(ArithAtom::new(CmpOp::Eq, Poly::Var(0), Poly::Var(0)))
}

impl_iter_ast! {
    ty: PureNRA,
    eq: true,
    dummy: trivial_pure_nra_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg, Ex],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

/// Parametric univariate polynomial in `Var(0)` with outer `Poly` coefficients (`CRV.ParamPoly`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamPoly {
    pub coeffs: Vec<Poly>,
}

/// Observation template collecting inner `ExAdom` slots surrounding an atomic polynomial
/// (`CRV.ObservationTemplate`, `fmt.pdf` §13.4).
pub enum ObservationTemplate {
    Atom(Poly),
    Bind(Box<ObservationTemplate>),
}

impl_iter_ast! {
    ty: ObservationTemplate,
    eq: true,
    dummy: ObservationTemplate::Atom(Poly::Var(0)),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Bind],
    unary_scalar: [],
    binary: [],
    binary_scalar: [],
}

verus! {

/// Compiled bounded-horizon two-sided temporal NRA query AST (`CRV.NraProgram`).
pub enum NraExecutableQuery {
    PureQF(QFPolyFormula),
    Rel { rel: String, args: Vec<VarId> },
    Tp(VarId),
    Neg(Box<NraExecutableQuery>),
    Conj(Box<NraExecutableQuery>, Box<NraExecutableQuery>),
    Disj(Box<NraExecutableQuery>, Box<NraExecutableQuery>),
    ExAdom(Box<NraExecutableQuery>),
    ExR(Box<NraExecutableQuery>),
    Prev(Interval, Box<NraExecutableQuery>),
    Once(Interval, Box<NraExecutableQuery>),
    Since(Interval, Box<NraExecutableQuery>, Box<NraExecutableQuery>),
    Next(Interval, Box<NraExecutableQuery>),
    Eventually(Interval, Box<NraExecutableQuery>),
    Until(Interval, Box<NraExecutableQuery>, Box<NraExecutableQuery>),
}

} // verus!

impl_iter_ast! {
    ty: NraExecutableQuery,
    eq: true,
    dummy: NraExecutableQuery::Tp(0),
    leaves_tuple: [PureQF, Tp],
    leaves_struct: [Rel { rel, args }],
    unary: [Neg, ExAdom, ExR],
    unary_scalar: [Prev, Once, Next, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

verus! {

pub open spec fn nra_qf_formula_spec(f: QFPolyFormula) -> CoreFormula
    decreases f,
{
    match f {
        QFPolyFormula::Atom(a) => CoreFormula::Atom(a),
        QFPolyFormula::Neg(p) => CoreFormula::Neg(Box::new(nra_qf_formula_spec(*p))),
        QFPolyFormula::Conj(p, q) => CoreFormula::Conj(
            Box::new(nra_qf_formula_spec(*p)), Box::new(nra_qf_formula_spec(*q)),
        ),
        QFPolyFormula::Disj(p, q) => CoreFormula::Disj(
            Box::new(nra_qf_formula_spec(*p)), Box::new(nra_qf_formula_spec(*q)),
        ),
    }
}

pub open spec fn nra_query_formula_spec(q: NraExecutableQuery) -> CoreFormula
    decreases q,
{
    match q {
        NraExecutableQuery::PureQF(p) => nra_qf_formula_spec(p),
        NraExecutableQuery::Rel { rel, args } => CoreFormula::Rel { rel, args },
        NraExecutableQuery::Tp(v) => CoreFormula::Tp(v),
        NraExecutableQuery::Neg(p) => CoreFormula::Neg(Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::Conj(p, q) => CoreFormula::Conj(
            Box::new(nra_query_formula_spec(*p)), Box::new(nra_query_formula_spec(*q)),
        ),
        NraExecutableQuery::Disj(p, q) => CoreFormula::Disj(
            Box::new(nra_query_formula_spec(*p)), Box::new(nra_query_formula_spec(*q)),
        ),
        NraExecutableQuery::ExAdom(p) => CoreFormula::ExAdom(Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::ExR(p) => CoreFormula::ExR(Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::Prev(iv, p) => CoreFormula::Prev(iv, Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::Once(iv, p) => CoreFormula::Once(iv, Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::Since(iv, p, q) => CoreFormula::Since(
            iv, Box::new(nra_query_formula_spec(*p)), Box::new(nra_query_formula_spec(*q)),
        ),
        NraExecutableQuery::Next(iv, p) => CoreFormula::Next(iv, Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::Eventually(iv, p) => CoreFormula::Eventually(iv, Box::new(nra_query_formula_spec(*p))),
        NraExecutableQuery::Until(iv, p, q) => CoreFormula::Until(
            iv, Box::new(nra_query_formula_spec(*p)), Box::new(nra_query_formula_spec(*q)),
        ),
    }
}

pub open spec fn nra_query_wf_spec(q: NraExecutableQuery) -> bool {
    core_formula_all_wf_spec(nra_query_formula_spec(q))
}

spec fn nra_qf_need_at(formula: QFPolyFormula, depth: nat) -> nat {
    lra_eval_tree_need(lra_formula_eval_tree(lra_formula_view(nra_qf_formula_spec(formula))),
        depth, usize::MAX as nat)
}

spec fn nra_qf_env_node_size(formula: &QFPolyFormula) -> nat {
    nra_qf_wf_size(*formula)
}

spec fn nra_qf_env_pending(work: Seq<&QFPolyFormula>, depth: u128) -> nat
    decreases work.len(),
{
    if work.len() == 0 {
        0
    } else {
        lra_need_max(nra_qf_env_pending(work.drop_last(), depth), nra_qf_need_at(*work.last(), depth as nat))
    }
}

proof fn lemma_nra_qf_env_push(work: Seq<&QFPolyFormula>, node: &QFPolyFormula, depth: u128)
    ensures
        nra_qf_env_pending(work.push(node), depth)
            == lra_need_max(nra_qf_env_pending(work, depth), nra_qf_need_at(*node, depth as nat)),
        nra_qf_wf_work_size(work.push(node)) == nra_qf_wf_work_size(work) + nra_qf_env_node_size(node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

impl QFPolyFormula {
    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> (need: usize)
        ensures
            need == lra_eval_tree_need(
                lra_formula_eval_tree(lra_formula_view(nra_qf_formula_spec(*self))),
                depth as nat, usize::MAX as nat,
            ),
    {
        let mut req = 0usize;
        let mut work: Vec<&QFPolyFormula> = Vec::new();
        work.push(self);
        proof { lemma_nra_qf_env_push(Seq::empty(), self, depth); }
        while work.len() > 0
            invariant
                lra_need_max(req as nat, nra_qf_env_pending(work@, depth)) == nra_qf_need_at(*self, depth as nat),
            decreases nra_qf_wf_work_size(work@),
        {
            let ghost before = work@;
            let node = work.pop().unwrap();
            let ghost rest = work@;
            proof {
                assert(before =~= rest.push(node));
                lemma_nra_qf_env_push(rest, node, depth);
            }
            match node {
                QFPolyFormula::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                QFPolyFormula::Neg(p) => {
                    let p = &**p;
                    work.push(p);
                    proof {
                        lemma_nra_qf_env_push(rest, p, depth);
                    }
                }
                QFPolyFormula::Conj(p, q) | QFPolyFormula::Disj(p, q) => {
                    let p = &**p;
                    let q = &**q;
                    work.push(q);
                    work.push(p);
                    proof {
                        lemma_nra_qf_env_push(rest, q, depth);
                        lemma_nra_qf_env_push(rest.push(q), p, depth);
                    }
                }
            }
        }
        req
    }
}

spec fn nra_qf_wf(node: QFPolyFormula) -> bool {
    core_formula_all_wf_spec(nra_qf_formula_spec(node))
}

spec fn nra_qf_wf_size(node: QFPolyFormula) -> nat
    decreases node,
{
    match node {
        QFPolyFormula::Neg(p) => 1 + nra_qf_wf_size(*p),
        QFPolyFormula::Conj(p, q)
        | QFPolyFormula::Disj(p, q) => 1 + nra_qf_wf_size(*p) + nra_qf_wf_size(*q),
        _ => 1,
    }
}

spec fn nra_qf_wf_work_size(work: Seq<&QFPolyFormula>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { nra_qf_wf_work_size(work.drop_last()) + nra_qf_wf_size(*work.last()) }
}

spec fn nra_qf_wf_pending(work: Seq<&QFPolyFormula>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { nra_qf_wf_pending(work.drop_last()) && nra_qf_wf(*work.last()) }
}

proof fn lemma_nra_qf_wf_push(work: Seq<&QFPolyFormula>, node: &QFPolyFormula)
    ensures
        nra_qf_wf_pending(work.push(node)) == (nra_qf_wf_pending(work) && nra_qf_wf(*node)),
        nra_qf_wf_work_size(work.push(node)) == nra_qf_wf_work_size(work) + nra_qf_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

fn nra_qf_wf_check(root: &QFPolyFormula) -> (b: bool)
    ensures
        b == nra_qf_wf(*root),
{
    let mut work: Vec<&QFPolyFormula> = Vec::new();
    work.push(root);
    proof { lemma_nra_qf_wf_push(Seq::empty(), root); }
    while work.len() > 0
        invariant nra_qf_wf_pending(work@) == nra_qf_wf(*root),
        decreases nra_qf_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_nra_qf_wf_push(remaining, node);
        }
        match node {
            QFPolyFormula::Atom(a) => {
                if !a.all_rats_wf() { return false; }
            }
            QFPolyFormula::Neg(p) => {
                let p = &**p;
                work.push(p);
                proof { lemma_nra_qf_wf_push(remaining, p); }
            }
            QFPolyFormula::Conj(p, q)
            | QFPolyFormula::Disj(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_nra_qf_wf_push(remaining, q);
                    lemma_nra_qf_wf_push(remaining.push(q), p);
                }
            }
        }
    }
    true
}

pub(crate) open spec fn nra_no_real_projection(q: NraExecutableQuery) -> bool
    decreases q,
{
    match q {
        NraExecutableQuery::PureQF(_) => true,
        NraExecutableQuery::Rel { .. } => true,
        NraExecutableQuery::Tp(_) => true,
        NraExecutableQuery::ExR(_) => false,
        NraExecutableQuery::Neg(p) => nra_no_real_projection(*p),
        NraExecutableQuery::ExAdom(p) => nra_no_real_projection(*p),
        NraExecutableQuery::Prev(_, p) => nra_no_real_projection(*p),
        NraExecutableQuery::Once(_, p) => nra_no_real_projection(*p),
        NraExecutableQuery::Next(_, p) => nra_no_real_projection(*p),
        NraExecutableQuery::Eventually(_, p) => nra_no_real_projection(*p),
        NraExecutableQuery::Conj(p, q) => nra_no_real_projection(*p) && nra_no_real_projection(*q),
        NraExecutableQuery::Disj(p, q) => nra_no_real_projection(*p) && nra_no_real_projection(*q),
        NraExecutableQuery::Since(_, p, q) => nra_no_real_projection(*p) && nra_no_real_projection(*q),
        NraExecutableQuery::Until(_, p, q) => nra_no_real_projection(*p) && nra_no_real_projection(*q),
    }
}

spec fn nra_projection_free_pending(work: Seq<&NraExecutableQuery>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (nra_projection_free_pending(work.drop_last())
        && nra_no_real_projection(*work.last()))
}

proof fn lemma_nra_validate_push(work: Seq<&NraExecutableQuery>, node: &NraExecutableQuery)
    ensures
        nra_query_wf_pending(work.push(node)) == (nra_query_wf_pending(work) && nra_query_wf_spec(*node)),
        nra_query_wf_work_size(work.push(node)) == nra_query_wf_work_size(work) + nra_query_wf_size(*node),
        nra_projection_free_pending(work.push(node)) ==
            (nra_projection_free_pending(work) && nra_no_real_projection(*node)),
{
    lemma_nra_query_wf_push(work,node);
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last()==node);
}

spec fn nra_query_wf_size(node: NraExecutableQuery) -> nat
    decreases node,
{
    match node {
        NraExecutableQuery::Neg(p)
        | NraExecutableQuery::ExAdom(p)
        | NraExecutableQuery::ExR(p) | NraExecutableQuery::Prev(_, p)
        | NraExecutableQuery::Once(_, p)
        | NraExecutableQuery::Next(_, p)
        | NraExecutableQuery::Eventually(_, p) => 1 + nra_query_wf_size(*p),
        NraExecutableQuery::Conj(p, q)
        | NraExecutableQuery::Disj(p, q) | NraExecutableQuery::Since(_, p, q)
        | NraExecutableQuery::Until(_, p, q) => 1 + nra_query_wf_size(*p) + nra_query_wf_size(*q),
        _ => 1,
    }
}

spec fn nra_query_wf_work_size(work: Seq<&NraExecutableQuery>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { nra_query_wf_work_size(work.drop_last()) + nra_query_wf_size(*work.last()) }
}

spec fn nra_query_wf_pending(work: Seq<&NraExecutableQuery>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { nra_query_wf_pending(work.drop_last()) && nra_query_wf_spec(*work.last()) }
}

proof fn lemma_nra_query_wf_push(work: Seq<&NraExecutableQuery>, node: &NraExecutableQuery)
    ensures
        nra_query_wf_pending(work.push(node)) == (nra_query_wf_pending(work) && nra_query_wf_spec(*node)),
        nra_query_wf_work_size(work.push(node)) == nra_query_wf_work_size(work) + nra_query_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

/// Runtime well-formedness check verifying all rational constants and temporal intervals in `q`.
pub fn nra_query_is_wf(q: &NraExecutableQuery) -> (b: bool)
    ensures
        b == nra_query_wf_spec(*q),
{
    nra_query_validate(q).is_some()
}

fn nra_query_validate(q: &NraExecutableQuery) -> (no_projection: Option<bool>)
    ensures
        no_projection.is_some() == nra_query_wf_spec(*q),
        no_projection.is_some() ==> no_projection.unwrap() == nra_no_real_projection(*q),
{
    let mut work: Vec<&NraExecutableQuery> = Vec::new();
    work.push(q);
    let mut closed=true;
    proof { lemma_nra_validate_push(Seq::empty(), q); }
    while work.len() > 0
        invariant nra_query_wf_pending(work@) == nra_query_wf_spec(*q),
            (closed && nra_projection_free_pending(work@)) == nra_no_real_projection(*q),
        decreases nra_query_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_nra_validate_push(remaining, node);
        }
        closed = closed && !matches!(node, NraExecutableQuery::ExR(_));
        match node {
            NraExecutableQuery::PureQF(p) => {
                if !nra_qf_wf_check(p) { return None; }
            }
            NraExecutableQuery::Rel { .. } | NraExecutableQuery::Tp(_) => {}
            NraExecutableQuery::Neg(p)
            | NraExecutableQuery::ExAdom(p)
            | NraExecutableQuery::ExR(p) => {
                let p = &**p;
                work.push(p);
                proof { lemma_nra_validate_push(remaining, p); }
            }
            NraExecutableQuery::Conj(p, q)
            | NraExecutableQuery::Disj(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_nra_validate_push(remaining, q);
                    lemma_nra_validate_push(remaining.push(q), p);
                }
            }
            NraExecutableQuery::Prev(iv, p)
            | NraExecutableQuery::Once(iv, p)
            | NraExecutableQuery::Next(iv, p)
            | NraExecutableQuery::Eventually(iv, p) => {
                if !iv.is_well_formed() { return None; }
                let p = &**p;
                work.push(p);
                proof { lemma_nra_validate_push(remaining, p); }
            }
            NraExecutableQuery::Since(iv, p, q)
            | NraExecutableQuery::Until(iv, p, q) => {
                if !iv.is_well_formed() { return None; }
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_nra_validate_push(remaining, q);
                    lemma_nra_validate_push(remaining.push(q), p);
                }
            }
        }
    }
    Some(closed)
}

/// Trace-independent NRA CTRA plan paired with certified past and future horizon bounds
/// (`CRV.NraCTRAPlan`).
pub struct NraCTRAPlan {
    body: NraExecutableQuery,
    pub(crate) past: ExactRat,
    pub(crate) future: ExactRat,
    projected: OnceLock<Option<Box<NraExecutableQuery>>>,
}

impl NraCTRAPlan {
    pub closed spec fn body_spec(&self) -> NraExecutableQuery {
        self.body
    }

    pub closed spec fn past_spec(&self) -> ExactRat {
        self.past
    }

    pub closed spec fn future_spec(&self) -> ExactRat {
        self.future
    }

    pub fn body(&self) -> (res: &NraExecutableQuery)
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
        nra_query_wf_spec(self.body_spec())
            && self.past_spec().wf()
            && self.future_spec().wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past_spec().view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future_spec().view_rat())
    }
}

pub open spec fn eval_nra_spec(
    f: CoreFormula,
    trace: IndexedTrace,
    i: usize,
    env: Seq<ExactRat>,
) -> bool {
    eval_lra_spec(f, trace, i, env)
}

pub open spec fn eval_nra_plan_spec(
    plan: NraCTRAPlan,
    trace: IndexedTrace,
    i: usize,
    env: Seq<ExactRat>,
) -> bool {
    exists|lo: int, hi: int|
        #[trigger] window_bounds(trace.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi)
        && eval_lra_formula_bounds(
            lra_formula_view(nra_query_formula_spec(plan.body_spec())),
            trace, i as int, core_lra_real_env(env), lo, hi,
        )
}

spec fn nra_core_need_at(f: CoreFormula, depth: nat) -> nat {
    lra_eval_tree_need(
        lra_formula_eval_tree(lra_formula_view(f)), depth, usize::MAX as nat,
    )
}

spec fn nra_query_need_at(q: NraExecutableQuery, depth: nat) -> nat {
    nra_core_need_at(nra_query_formula_spec(q), depth)
}

spec fn nra_relation_arg_demands(args: Seq<usize>, depth: nat) -> Seq<nat> {
    Seq::new(args.len(), |i: int| lra_var_need(args[i] as int, depth, usize::MAX as nat))
}

proof fn lemma_nra_relation_need(rel: String, args: Vec<usize>, depth: nat)
    ensures
        nra_core_need_at(CoreFormula::Rel { rel, args }, depth)
            == lra_needs_max(nra_relation_arg_demands(args@, depth)),
{
    let idx = Seq::new(args@.len(), |i: int| args@[i] as int);
    let params = Seq::new(idx.len(), |i: int| LraPoly::Var(idx[i]));
    let demands = Seq::new(params.len(), |i: int| lra_poly_need(params[i], depth, usize::MAX as nat));
    assert(idx.len() == args@.len() && params.len() == idx.len() && demands.len() == params.len());
    assert forall |i: int| 0 <= i < demands.len() implies
        #[trigger] demands[i] == nra_relation_arg_demands(args@, depth)[i] by {
        assert(idx[i] == args@[i]);
        assert(params[i] == LraPoly::Var(idx[i]));
    }
    assert(demands =~= nra_relation_arg_demands(args@, depth));
}

proof fn lemma_nra_demands_zero(demands: Seq<nat>)
    requires
        forall|i: int| 0 <= i < demands.len() ==> #[trigger] demands[i] == 0,
    ensures
        lra_needs_max(demands) == 0,
    decreases demands.len(),
{
    if demands.len() > 0 {
        assert(demands[0] == 0);
        let tail = demands.drop_first();
        assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == 0 by {
            assert(tail[i] == demands[i + 1]);
        }
        lemma_nra_demands_zero(tail);
    }
}

proof fn lemma_nra_poly_need_deep(poly: Poly, depth: nat)
    requires
        depth > usize::MAX,
    ensures
        lra_poly_need(lra_poly_view(poly), depth, usize::MAX as nat) == 0,
    decreases poly,
{
    match poly {
        Poly::Add(p, q) | Poly::Sub(p, q) | Poly::Mul(p, q) => {
            lemma_nra_poly_need_deep(*p, depth);
            lemma_nra_poly_need_deep(*q, depth);
        },
        _ => {},
    }
}

proof fn lemma_nra_core_need_deep(f: CoreFormula, depth: nat)
    requires
        depth > usize::MAX,
    ensures
        nra_core_need_at(f, depth) == 0,
    decreases f,
{
    match f {
        CoreFormula::Atom(a) => {
            lemma_nra_poly_need_deep(a.lhs, depth);
            lemma_nra_poly_need_deep(a.rhs, depth);
        },
        CoreFormula::Rel { rel, args } => {
            lemma_nra_relation_need(rel, args, depth);
            let demands = nra_relation_arg_demands(args@, depth);
            assert forall|i: int| 0 <= i < demands.len() implies #[trigger] demands[i] == 0 by {
                assert(args@[i] < depth);
            }
            lemma_nra_demands_zero(demands);
        },
        CoreFormula::Tp(_) => {},
        CoreFormula::Neg(p) | CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
        | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p) => {
            lemma_nra_core_need_deep(*p, depth);
        },
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => {
            lemma_nra_core_need_deep(*p, depth);
            lemma_nra_core_need_deep(*q, depth);
        },
        CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
            lemma_nra_core_need_deep(*p, depth + 1);
        },
    }
}

fn nra_relation_min_env(args: &[usize], depth: u128) -> (need: usize)
    ensures
        need == lra_needs_max(nra_relation_arg_demands(args@, depth as nat)),
{
    let ghost demands = nra_relation_arg_demands(args@, depth as nat);
    let mut req = 0usize;
    let mut i = 0usize;
    assert(demands.skip(0) =~= demands);
    while i < args.len()
        invariant
            i <= args@.len(),
            demands == nra_relation_arg_demands(args@, depth as nat),
            lra_need_max(req as nat, lra_needs_max(demands.skip(i as int))) == lra_needs_max(demands),
        decreases args@.len() - i,
    {
        let v = var_req_at_depth(args[i], depth);
        proof {
            let suffix = demands.skip(i as int);
            assert(suffix.len() > 0);
            assert(suffix[0] == v);
            assert(suffix.drop_first() =~= demands.skip((i + 1) as int));
        }
        req = req.max(v);
        i += 1;
    }
    req
}

spec fn nra_query_env_work_size(work: Seq<(&NraExecutableQuery, u128)>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { nra_query_env_work_size(work.drop_last()) + nra_query_wf_size(*work.last().0) }
}

spec fn nra_query_env_pending(work: Seq<(&NraExecutableQuery, u128)>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lra_need_max(nra_query_env_pending(work.drop_last()),
            nra_query_need_at(*work.last().0, work.last().1 as nat))
    }
}

proof fn lemma_nra_query_env_push(work: Seq<(&NraExecutableQuery, u128)>, node: (&NraExecutableQuery, u128))
    ensures
        nra_query_env_pending(work.push(node))
            == lra_need_max(nra_query_env_pending(work), nra_query_need_at(*node.0, node.1 as nat)),
        nra_query_env_work_size(work.push(node)) == nra_query_env_work_size(work) + nra_query_wf_size(*node.0),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

impl NraExecutableQuery {
    pub fn min_env_len(&self) -> (need: usize)
        ensures
            need == nra_query_min_env_spec(*self),
    {
        let mut req = 0usize;
        let mut work: Vec<(&NraExecutableQuery, u128)> = Vec::new();
        work.push((self, 0));
        proof { lemma_nra_query_env_push(Seq::empty(), (self, 0)); }
        while work.len() > 0
            invariant
                lra_need_max(req as nat, nra_query_env_pending(work@)) == nra_query_min_env_spec(*self),
            decreases nra_query_env_work_size(work@),
        {
            let ghost before = work@;
            let (node, depth) = work.pop().unwrap();
            let ghost rest = work@;
            proof {
                assert(before =~= rest.push((node, depth)));
                lemma_nra_query_env_push(rest, (node, depth));
            }
            match node {
                NraExecutableQuery::PureQF(qf) => {
                    req = req.max(qf.min_env_len_at_u128(depth));
                }
                NraExecutableQuery::Rel { rel: _rel, args } => {
                    proof { lemma_nra_relation_need(*_rel, *args, depth as nat); }
                    req = req.max(nra_relation_min_env(args.as_slice(), depth));
                }
                NraExecutableQuery::Tp(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                NraExecutableQuery::Neg(p)
                | NraExecutableQuery::Prev(_, p)
                | NraExecutableQuery::Once(_, p)
                | NraExecutableQuery::Next(_, p)
                | NraExecutableQuery::Eventually(_, p) => {
                    let p = &**p;
                    work.push((p, depth));
                    proof { lemma_nra_query_env_push(rest, (p, depth)); }
                }
                NraExecutableQuery::Conj(p, q)
                | NraExecutableQuery::Disj(p, q)
                | NraExecutableQuery::Since(_, p, q)
                | NraExecutableQuery::Until(_, p, q) => {
                    let p = &**p;
                    let q = &**q;
                    work.push((q, depth));
                    work.push((p, depth));
                    proof {
                        lemma_nra_query_env_push(rest, (q, depth));
                        lemma_nra_query_env_push(rest.push((q, depth)), (p, depth));
                    }
                }
                NraExecutableQuery::ExAdom(p) | NraExecutableQuery::ExR(p) => {
                    let p = &**p;
                    let deeper = depth.saturating_add(1);
                    work.push((p, deeper));
                    proof {
                        if depth == u128::MAX {
                            assert(usize::BITS <= 64);
                            lemma_nra_core_need_deep(nra_query_formula_spec(*p), depth as nat + 1);
                            lemma_nra_core_need_deep(nra_query_formula_spec(*p), deeper as nat);
                        }
                        assert(nra_query_need_at(*p, deeper as nat) == nra_query_need_at(*p, depth as nat + 1));
                        lemma_nra_query_env_push(rest, (p, deeper));
                    }
                }
            }
        }
        req
    }
}

pub open spec fn nra_query_min_env_spec(q: NraExecutableQuery) -> nat {
    core_formula_min_env_spec(nra_query_formula_spec(q))
}

#[derive(Clone, Copy)]
enum PolyCloneOp {
    Add,
    Sub,
    Mul,
}

enum PolyCloneFrame<'a> {
    Left(PolyCloneOp, &'a Poly),
    Right(PolyCloneOp, Poly),
}

spec fn poly_clone_node(op: PolyCloneOp, a: Poly, b: Poly) -> Poly {
    match op {
        PolyCloneOp::Add => Poly::Add(Box::new(a), Box::new(b)),
        PolyCloneOp::Sub => Poly::Sub(Box::new(a), Box::new(b)),
        PolyCloneOp::Mul => Poly::Mul(Box::new(a), Box::new(b)),
    }
}

spec fn poly_clone_finish(stack: Seq<PolyCloneFrame>, value: Poly) -> Poly
    decreases stack.len(),
{
    if stack.len() == 0 { value } else {
        let node = match stack.last() {
            PolyCloneFrame::Left(op, rhs) => poly_clone_node(op, value, *rhs),
            PolyCloneFrame::Right(op, lhs) => poly_clone_node(op, lhs, value),
        };
        poly_clone_finish(stack.drop_last(), node)
    }
}

spec fn poly_clone_weight(p: Poly) -> nat
    decreases p,
{
    match p {
        Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) =>
            3 + poly_clone_weight(*a) + poly_clone_weight(*b),
        _ => 1,
    }
}

spec fn poly_clone_pending(stack: Seq<PolyCloneFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { poly_clone_pending(stack.drop_last()) + match stack.last() {
        PolyCloneFrame::Left(_, rhs) => 2 + poly_clone_weight(*rhs),
        PolyCloneFrame::Right(_, _) => 1,
    } }
}

proof fn lemma_poly_clone_push(stack: Seq<PolyCloneFrame>, next: PolyCloneFrame, value: Poly)
    ensures
        poly_clone_finish(stack.push(next), value) == poly_clone_finish(stack, match next {
            PolyCloneFrame::Left(op, rhs) => poly_clone_node(op, value, *rhs),
            PolyCloneFrame::Right(op, lhs) => poly_clone_node(op, lhs, value),
        }),
        poly_clone_pending(stack.push(next)) == poly_clone_pending(stack) + match next {
            PolyCloneFrame::Left(_, rhs) => 2 + poly_clone_weight(*rhs),
            PolyCloneFrame::Right(_, _) => 1,
        },
{
    assert(stack.push(next).drop_last() =~= stack);
}

pub(crate) fn clone_poly(p: &Poly) -> (out: Poly)
    ensures out == *p,
{
    let mut stack = Vec::new();
    let mut next = Some(p);
    let mut value = Poly::Var(0);
    loop
        invariant
            poly_clone_finish(stack@, match next { Some(node) => *node, None => value }) == *p,
        decreases poly_clone_pending(stack@)
            + match next { Some(node) => poly_clone_weight(*node), None => 0nat },
    {
        if let Some(node) = next {
            next = None;
            match node {
                Poly::Var(v) => value = Poly::Var(*v),
                Poly::Const(c) => value = Poly::Const(c.clone_rat()),
                Poly::Add(lhs, rhs) | Poly::Sub(lhs, rhs) | Poly::Mul(lhs, rhs) => {
                    let op = match node {
                        Poly::Add(_, _) => PolyCloneOp::Add,
                        Poly::Sub(_, _) => PolyCloneOp::Sub,
                        _ => PolyCloneOp::Mul,
                    };
                    let frame = PolyCloneFrame::Left(op, &**rhs);
                    proof { lemma_poly_clone_push(stack@, frame, **lhs); }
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
            proof { lemma_poly_clone_push(stack@, frame, value); }
            match frame {
                PolyCloneFrame::Left(op, rhs) => {
                    let frame = PolyCloneFrame::Right(op, value);
                    proof { lemma_poly_clone_push(stack@, frame, *rhs); }
                    stack.push(frame);
                    next = Some(rhs);
                    value = Poly::Var(0);
                },
                PolyCloneFrame::Right(op, lhs) => {
                    value = match op {
                        PolyCloneOp::Add => Poly::Add(Box::new(lhs), Box::new(value)),
                        PolyCloneOp::Sub => Poly::Sub(Box::new(lhs), Box::new(value)),
                        PolyCloneOp::Mul => Poly::Mul(Box::new(lhs), Box::new(value)),
                    };
                },
            }
        }
    }
}

fn clone_atom(a: &ArithAtom) -> (out: ArithAtom)
    ensures out == *a,
{
    ArithAtom { op: a.op, lhs: clone_poly(&a.lhs), rhs: clone_poly(&a.rhs) }
}

// Abstracting a frame as a context with one hole lets the compiler descend
// on a heap stack while retaining source-view equality at every step.
enum LowerUnary {
    Neg, ExR, ExAdom, Prev(Interval), Next(Interval), Once(Interval), Eventually(Interval),
}

enum LowerBinary {
    Conj, Disj, Since(Interval), Until(Interval),
}

enum LowerFrame<'a> {
    Unary(LowerUnary),
    Left(LowerBinary, &'a CoreFormula),
    Right(LowerBinary, NraExecutableQuery),
}

spec fn lower_binary(op: LowerBinary, a: CoreFormula, b: CoreFormula) -> CoreFormula {
    match op {
        LowerBinary::Conj => CoreFormula::Conj(Box::new(a),Box::new(b)),
        LowerBinary::Disj => CoreFormula::Disj(Box::new(a),Box::new(b)),
        LowerBinary::Since(iv) => CoreFormula::Since(iv,Box::new(a),Box::new(b)),
        LowerBinary::Until(iv) => CoreFormula::Until(iv,Box::new(a),Box::new(b)),
    }
}

spec fn plug(frame: LowerFrame, p: CoreFormula) -> CoreFormula {
    match frame {
        LowerFrame::Unary(op) => match op {
            LowerUnary::Neg => CoreFormula::Neg(Box::new(p)),
            LowerUnary::ExR => CoreFormula::ExR(Box::new(p)),
            LowerUnary::ExAdom => CoreFormula::ExAdom(Box::new(p)),
            LowerUnary::Prev(iv) => CoreFormula::Prev(iv,Box::new(p)),
            LowerUnary::Next(iv) => CoreFormula::Next(iv,Box::new(p)),
            LowerUnary::Once(iv) => CoreFormula::Once(iv,Box::new(p)),
            LowerUnary::Eventually(iv) => CoreFormula::Eventually(iv,Box::new(p)),
        },
        LowerFrame::Left(op,rhs) => lower_binary(op,p,*rhs),
        LowerFrame::Right(op,lhs) => lower_binary(op,nra_query_formula_spec(lhs),p),
    }
}

spec fn fill(stack: Seq<LowerFrame>, p: CoreFormula) -> CoreFormula
    decreases stack.len(),
{
    if stack.len() == 0 { p } else { fill(stack.drop_last(),plug(stack.last(),p)) }
}

// Cloning a Vec preserves the arguments but need not preserve its allocation.
proof fn lemma_fill_view(stack: Seq<LowerFrame>, a: CoreFormula, b: CoreFormula)
    requires lra_formula_view(a) == lra_formula_view(b),
    ensures lra_formula_view(fill(stack,a)) == lra_formula_view(fill(stack,b)),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let x = stack.last();
        let fa = plug(x,a);
        let fb = plug(x,b);
        match x {
            LowerFrame::Unary(op) => match op {
                LowerUnary::Neg | LowerUnary::ExR | LowerUnary::ExAdom
                | LowerUnary::Prev(_) | LowerUnary::Next(_) | LowerUnary::Once(_) | LowerUnary::Eventually(_) => {},
            },
            LowerFrame::Left(op,_) | LowerFrame::Right(op,_) => match op {
                LowerBinary::Conj | LowerBinary::Disj | LowerBinary::Since(_) | LowerBinary::Until(_) => {},
            },
        }
        lemma_fill_view(stack.drop_last(),fa,fb);
    }
}

spec fn source_weight(f: CoreFormula) -> nat
    decreases f,
{
    match f {
        CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
        | CoreFormula::Prev(_,p) | CoreFormula::Once(_,p)
        | CoreFormula::Next(_,p) | CoreFormula::Eventually(_,p) => 2 + source_weight(*p),
        CoreFormula::Conj(p,q) | CoreFormula::Disj(p,q)
        | CoreFormula::Since(_,p,q) | CoreFormula::Until(_,p,q) => 3 + source_weight(*p) + source_weight(*q),
        _ => 1,
    }
}

spec fn pending(stack: Seq<LowerFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { pending(stack.drop_last()) + match stack.last() {
        LowerFrame::Left(_,rhs) => 2 + source_weight(*rhs),
        _ => 1nat,
    } }
}

spec fn pending_wf(stack: Seq<LowerFrame>) -> bool
    decreases stack.len(),
{
    stack.len() == 0 || (pending_wf(stack.drop_last()) && match stack.last() {
        LowerFrame::Left(_,rhs) => core_formula_all_wf_spec(*rhs),
        _ => true,
    })
}

proof fn lemma_lower_push(stack: Seq<LowerFrame>, frame: LowerFrame, p: CoreFormula)
    ensures
        fill(stack.push(frame),p) == fill(stack,plug(frame,p)),
        pending(stack.push(frame)) == pending(stack) + match frame {
            LowerFrame::Left(_,rhs) => 2 + source_weight(*rhs),
            _ => 1nat,
        },
        pending_wf(stack.push(frame)) == (pending_wf(stack) && match frame {
            LowerFrame::Left(_,rhs) => core_formula_all_wf_spec(*rhs),
            _ => true,
        }),
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn lower_unary(op: LowerUnary, p: NraExecutableQuery) -> (out: NraExecutableQuery)
    ensures nra_query_formula_spec(out) == plug(LowerFrame::Unary(op),nra_query_formula_spec(p)),
{
    match op {
        LowerUnary::Neg => NraExecutableQuery::Neg(Box::new(p)),
        LowerUnary::ExR => NraExecutableQuery::ExR(Box::new(p)),
        LowerUnary::ExAdom => NraExecutableQuery::ExAdom(Box::new(p)),
        LowerUnary::Prev(iv) => NraExecutableQuery::Prev(iv,Box::new(p)),
        LowerUnary::Next(iv) => NraExecutableQuery::Next(iv,Box::new(p)),
        LowerUnary::Once(iv) => NraExecutableQuery::Once(iv,Box::new(p)),
        LowerUnary::Eventually(iv) => NraExecutableQuery::Eventually(iv,Box::new(p)),
    }
}

fn lower_pair(op: LowerBinary, a: NraExecutableQuery, b: NraExecutableQuery) -> (out: NraExecutableQuery)
    ensures nra_query_formula_spec(out) == lower_binary(op,nra_query_formula_spec(a),nra_query_formula_spec(b)),
{
    match op {
        LowerBinary::Conj => NraExecutableQuery::Conj(Box::new(a),Box::new(b)),
        LowerBinary::Disj => NraExecutableQuery::Disj(Box::new(a),Box::new(b)),
        LowerBinary::Since(iv) => NraExecutableQuery::Since(iv,Box::new(a),Box::new(b)),
        LowerBinary::Until(iv) => NraExecutableQuery::Until(iv,Box::new(a),Box::new(b)),
    }
}

#[verifier::spinoff_prover]
fn lower_nra(f: &CoreFormula) -> (out: NraExecutableQuery)
    requires core_formula_all_wf_spec(*f),
    ensures lra_formula_view(nra_query_formula_spec(out)) == lra_formula_view(*f),
{
    let mut stack = Vec::new();
    let mut next = Some(f);
    let mut value = NraExecutableQuery::Tp(0);
    loop
        invariant
            lra_formula_view(fill(stack@,match next { Some(p) => *p, None => nra_query_formula_spec(value) })) == lra_formula_view(*f),
            pending_wf(stack@),
            match next { Some(p) => core_formula_all_wf_spec(*p), None => true },
        decreases pending(stack@) + match next { Some(p) => source_weight(*p), None => 0nat },
    {
        if let Some(node) = next {
            next = None;
            match node {
                CoreFormula::Atom(a) => value = NraExecutableQuery::PureQF(QFPolyFormula::Atom(clone_atom(a))),
                CoreFormula::Tp(v) => value = NraExecutableQuery::Tp(*v),
                CoreFormula::Rel { rel, args } => {
                    let name = rel.clone();
                    let vs = args.clone();
                    assert(name == *rel);
                    assert(vs@ =~= args@);
                    value = NraExecutableQuery::Rel { rel: name, args: vs };
                },
                CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
                | CoreFormula::Prev(_,p) | CoreFormula::Next(_,p)
                | CoreFormula::Once(_,p) | CoreFormula::Eventually(_,p) => {
                    let op = match node {
                        CoreFormula::Prev(iv,_) => LowerUnary::Prev(iv.clone_interval()),
                        CoreFormula::Next(iv,_) => LowerUnary::Next(iv.clone_interval()),
                        CoreFormula::Once(iv,_) => LowerUnary::Once(iv.clone_interval()),
                        CoreFormula::Eventually(iv,_) => LowerUnary::Eventually(iv.clone_interval()),
                        CoreFormula::ExR(_) => LowerUnary::ExR,
                        CoreFormula::ExAdom(_) => LowerUnary::ExAdom,
                        _ => LowerUnary::Neg,
                    };
                    let frame = LowerFrame::Unary(op);
                    proof { lemma_lower_push(stack@,frame,**p); }
                    assert(plug(frame,**p) == *node);
                    stack.push(frame);
                    next = Some(p);
                },
                CoreFormula::Conj(p,q) | CoreFormula::Disj(p,q)
                | CoreFormula::Since(_,p,q) | CoreFormula::Until(_,p,q) => {
                    let op = match node {
                        CoreFormula::Since(iv,_,_) => LowerBinary::Since(iv.clone_interval()),
                        CoreFormula::Until(iv,_,_) => LowerBinary::Until(iv.clone_interval()),
                        CoreFormula::Disj(_,_) => LowerBinary::Disj,
                        _ => LowerBinary::Conj,
                    };
                    let frame = LowerFrame::Left(op,&**q);
                    proof { lemma_lower_push(stack@,frame,**p); }
                    assert(plug(frame,**p) == *node);
                    stack.push(frame);
                    next = Some(p);
                },
            }
            if next.is_none() {
                proof { lemma_fill_view(stack@,nra_query_formula_spec(value),*node); }
            }
        } else if stack.len() == 0 {
            return value;
        } else {
            let ghost before = stack@;
            let frame = stack.pop().unwrap();
            assert(before =~= stack@.push(frame));
            proof { lemma_lower_push(stack@,frame,nra_query_formula_spec(value)); }
            match frame {
                LowerFrame::Left(op,rhs) => {
                    let frame = LowerFrame::Right(op,value);
                    proof { lemma_lower_push(stack@,frame,*rhs); }
                    stack.push(frame);
                    next = Some(rhs);
                    value = NraExecutableQuery::Tp(0);
                },
                LowerFrame::Right(op,lhs) => value = lower_pair(op,lhs,value),
                LowerFrame::Unary(op) => value = lower_unary(op,value),
            }
        }
    }
}

/// Trace-independent NRA CTRA compilation (`CRV.compileNRA`, `CRV.compileNRA_sound`).
#[verifier::spinoff_prover]
pub fn compile_nra(f: &CoreFormula) -> (res: Result<NraCTRAPlan, CompileError>)
    ensures
        match res {
            Ok(plan) => plan.wf()
                && nra_query_min_env_spec(plan.body_spec()) == core_formula_min_env_spec(*f)
                && (forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
                    t.wf_spec()
                        && i < t.ts_spec().len()
                        && env_rat_wf(env)
                        && (env.len() as nat) >= core_formula_min_env_spec(*f)
                    ==> #[trigger] eval_nra_plan_spec(plan, t, i, env) == eval_nra_spec(*f, t, i, env)),
            Err(_) => true,
        },
{
    if !crate::compiler::lra_source_is_wf(f) {
        return Err(CompileError::MalformedInterval);
    }
    if !crate::compiler::lra_source_guarded(f) {
        return Err(CompileError::UnguardedAdom);
    }
    let h = f.horizon_wf();
    let dm = match h.past {
        Some(x) => x,
        None => return Err(CompileError::UnboundedHorizon),
    };
    let dp = match h.future {
        Some(x) => x,
        None => return Err(CompileError::UnboundedHorizon),
    };
    let plan = NraCTRAPlan {
        body: lower_nra(f),
        past: dm,
        future: dp,
        projected: OnceLock::default(),
    };
    proof {
        let v = lra_formula_view(*f);
        lemma_core_horizon(*f,dm,dp);
        assert(plan.wf());
        assert forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
            t.wf_spec() && i < t.ts_spec().len() && env_rat_wf(env)
            && (env.len() as nat) >= core_formula_min_env_spec(*f)
            implies #[trigger] eval_nra_plan_spec(plan,t,i,env) == eval_nra_spec(*f,t,i,env) by {
            let ts = t.ts_spec();
            let a = i as int;
            let e = core_lra_real_env(env);
            lemma_window_exists(ts,a,dm,dp);
            assert forall|lo: int, hi: int| #[trigger] window_bounds(ts,a,dm,dp,lo,hi)
                implies eval_lra_formula_bounds(v,t,a,e,lo,hi) == eval_nra_spec(*f,t,i,env) by {
                lemma_core_formula_window_local(*f,t,i,env,dm,dp,lo,hi);
            }
            let (lo,hi) = choose|lo: int, hi: int| #[trigger] window_bounds(ts,a,dm,dp,lo,hi);
            assert(eval_lra_formula_bounds(v,t,a,e,lo,hi) == eval_nra_spec(*f,t,i,env));
        }
    }
    Ok(plan)
}

/// Evaluate a certified NRA CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalNraPlan`, `CRV.compileNRA_sound`, `CRV.horizon_locality`), checking `trace.is_wf()`,
/// `anchor < trace.ts().len()`, `env` rational well-formedness and length, and `plan` body/horizon
/// well-formedness without panicking.
pub fn eval_nra_plan(
    plan: &NraCTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> (res: Result<bool, NraEvalError>)
    ensures
        (plan.wf()
            && trace.wf_spec()
            && anchor < trace.ts_spec().len()
            && env_rat_wf(env@)
            && (env@.len() as nat) >= nra_query_min_env_spec(plan.body_spec()))
            ==> res == Ok(eval_nra_plan_spec(*plan, *trace, anchor, env@)),
        (plan.wf()
            && trace.wf_spec()
            && anchor < trace.ts_spec().len()
            && env_rat_wf(env@)
            && (env@.len() as nat) < nra_query_min_env_spec(plan.body_spec()))
            ==> res == Err(NraEvalError::MalformedEnv),
{
    let (window, local, adom, closed) = prepare_nra_run(plan, trace, anchor, env)?;
    proof {
        assert(eval_nra_spec(nra_query_formula_spec(plan.body_spec()), window, local, env@)
            == nra_full_eval(plan.body_spec(), window, local as int, env@));
    }
    if closed {
        eval_nra_closed(&plan.body, &window, &adom, local, env)
    } else if let Some(answer)=nra_single_try_root(&plan.body,&window,&adom,local,env) {
        Ok(answer)
    } else {
        eval_nra_real_projection(plan, &window, &adom, local, env, Ghost(*trace), Ghost(anchor))
    }
}

fn nra_plan_wf_check(plan: &NraCTRAPlan) -> (valid: Option<bool>)
    ensures
        valid.is_some() == plan.wf(),
        valid.is_some() ==> valid.unwrap() == nra_no_real_projection(plan.body_spec()),
{
    let zero = ExactRat::zero();
    let closed = nra_query_validate(&plan.body)?;
    if exact_rat_is_wf(&plan.past)
        && exact_rat_is_wf(&plan.future)
        && !plan.past.lt_rat(&zero)
        && !plan.future.lt_rat(&zero)
    {
        Some(closed)
    } else {
        None
    }
}

fn nra_eval_env_wf(env: &[ExactRat]) -> (valid: bool)
    ensures
        valid == env_rat_wf(env@),
{
    let mut i = 0usize;
    while i < env.len()
        invariant
            i <= env@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] env@[k]).wf(),
        decreases env@.len() - i,
    {
        if !exact_rat_is_wf(&env[i]) {
            return false;
        }
        i += 1;
    }
    true
}

spec fn nra_eval_rel_bindings(args: Seq<usize>, env: Seq<ExactRat>) -> bool {
    forall|j: int| 0 <= j < args.len() ==> #[trigger] args[j] < env.len()
}

#[verifier::spinoff_prover]
fn nra_eval_relation_at(
    trace: &IndexedTrace, i: usize, rel: &str, args: &[usize], env: &[ExactRat],
) -> (out: Option<bool>)
    requires trace.wf_spec(), i < trace.ts_spec().len(), env_rat_wf(env@),
    ensures out == if nra_eval_rel_bindings(args@, env@) {
        Some(crate::trace::snapshot_holds_spec(trace.snapshots_spec()[i as int], rel@,
            Seq::new(args@.len(), |j: int| core_lra_real_env(env@)[args@[j] as int])))
    } else { None },
{
    let mut tuple = Vec::with_capacity(args.len());
    let mut j = 0usize;
    while j < args.len()
        invariant
            j <= args@.len(), tuple@.len() == j, env_rat_wf(env@),
            forall|k: int| 0 <= k < j ==> (#[trigger] args@[k]) < env@.len(),
            forall|k: int| 0 <= k < j ==> #[trigger] tuple@[k] == env@[args@[k] as int],
        decreases args@.len() - j,
    {
        let v = args[j];
        if v >= env.len() {
            assert(!nra_eval_rel_bindings(args@, env@));
            return None;
        }
        let value = env[v].clone_rat();
        let ghost prior = tuple@;
        tuple.push(value);
        proof {
            assert forall|k: int| 0 <= k <= j implies #[trigger] tuple@[k] == env@[args@[k] as int] by {
                if k < j {
                    assert(tuple@[k] == prior[k]);
                } else {
                    assert(tuple@[k] == value);
                }
            }
        }
        j += 1;
    }
    proof {
        assert(nra_eval_rel_bindings(args@, env@));
        assert forall|k: int| 0 <= k < tuple@.len() implies (#[trigger] tuple@[k]).wf() by {
            assert(tuple@[k] == env@[args@[k] as int]);
        }
        assert(core_lra_real_env(tuple@) =~= Seq::new(args@.len(), |j: int| core_lra_real_env(env@)[args@[j] as int]));
    }
    Some(trace.snapshots()[i].holds_wf(rel, tuple.as_slice()))
}

fn nra_eval_tp_at(trace: &IndexedTrace, i: usize, var: usize, env: &[ExactRat]) -> (out: Option<bool>)
    requires trace.wf_spec(), i < trace.ts_spec().len(), env_rat_wf(env@),
    ensures out == if var < env@.len() {
        Some((trace.base_idx_spec() as int + i as int) as real == core_lra_real_env(env@)[var as int])
    } else { None },
{
    if var >= env.len() { return None; }
    let val = &env[var];
    let tp = (trace.base_idx() + i) as i128;
    let tp_rat = ExactRat::from_i128(tp);
    proof {
        crate::locality::lemma_real_fraction_order(val.view_rat(), tp_rat.view_rat());
        assert(crate::lra_rqc_philly::lra_rat_value(tp_rat.view_rat()) == tp as real) by (nonlinear_arith)
            requires tp_rat.view_rat() == (tp as int, 1int);
    }
    Some(val.eq_rat(&tp_rat))
}

spec fn nra_eval_tree(q: NraExecutableQuery) -> crate::compiler::LraEvalTree {
    lra_formula_eval_tree(lra_formula_view(nra_query_formula_spec(q)))
}

spec fn nra_full_eval(q: NraExecutableQuery, t: IndexedTrace, i: int, env: Seq<ExactRat>) -> bool {
    crate::compiler::lra_eval_tree(nra_eval_tree(q), t, i, core_lra_real_env(env), 0, t.ts_spec().len() as int)
}

proof fn lemma_nra_qf_present(
    q: QFPolyFormula, t: IndexedTrace, i: int, e: Seq<ExactRat>,
)
    requires nra_qf_eval_model(q,e).is_some(),
    ensures nra_full_eval(NraExecutableQuery::PureQF(q),t,i,e) == nra_qf_eval_model(q,e).unwrap(),
    decreases q,
{
    match q {
        QFPolyFormula::Atom(_) => {},
        QFPolyFormula::Neg(p) => lemma_nra_qf_present(*p,t,i,e),
        QFPolyFormula::Conj(p,r) => {
            lemma_nra_qf_present(*p,t,i,e);
            if nra_qf_eval_model(*p,e).unwrap() {
                lemma_nra_qf_present(*r,t,i,e);
            }
        },
        QFPolyFormula::Disj(p,r) => {
            lemma_nra_qf_present(*p,t,i,e);
            if !nra_qf_eval_model(*p,e).unwrap() {
                lemma_nra_qf_present(*r,t,i,e);
            }
        },
    }
}

proof fn lemma_nra_rel_value(
    rel:String, args:Vec<usize>, t:IndexedTrace, i:int, env:Seq<ExactRat>,
)
    requires nra_eval_rel_bindings(args@,env),
    ensures nra_full_eval(NraExecutableQuery::Rel{rel,args},t,i,env) ==
        crate::trace::snapshot_holds_spec(t.snapshots_spec()[i],rel@,
            Seq::new(args@.len(),|j:int| core_lra_real_env(env)[args@[j] as int])),
{
    let e=core_lra_real_env(env);
    let params=Seq::new(args@.len(),|j:int| LraPoly::Var(args@[j] as int));
    let cast=Seq::new(args@.len(),|j:int| args@[j] as int);
    assert(params =~= Seq::new(cast.len(),|j:int| LraPoly::Var(cast[j])));
    assert forall|k:int| 0<=k<params.len() implies #[trigger] crate::compiler::lra_real_poly_eval(params[k],e)
        == Some(e[args@[k] as int]) by {
        assert(params[k]==LraPoly::Var(args@[k] as int));
        assert(args@[k]<env.len());
    }
    assert(Seq::new(params.len(),|j:int| crate::compiler::lra_real_poly_eval(params[j],e).unwrap())
        =~= Seq::new(args@.len(),|j:int| e[args@[j] as int]));
}

spec fn nra_domain_covers(adom: Seq<ExactRat>, t:IndexedTrace) -> bool {
    &&& env_rat_wf(adom)
    &&& forall|a:real| #[trigger] crate::compiler::lra_eval_active_domain(t,a,0,t.ts_spec().len() as int)
        == (exists|k:int| 0<=k<adom.len() && #[trigger] crate::lra_rqc_philly::lra_rat_value(adom[k].view_rat())==a)
}

#[verifier::spinoff_prover]
proof fn lemma_nra_domain_covers(adom:Seq<ExactRat>,t:IndexedTrace)
    requires
        t.wf_spec(),
        env_rat_wf(adom),
        forall|k:int| 0<=k<adom.len() ==> crate::trace::trace_active_domain_contains(t,(#[trigger] adom[k]).view_rat()),
        forall|r:(int,int)| crate::num::rat_wf(r) && #[trigger] crate::trace::trace_active_domain_contains(t,r) ==>
            exists|k:int| 0<=k<adom.len() && crate::num::rat_eq((#[trigger] adom[k]).view_rat(),r),
    ensures nra_domain_covers(adom,t),
{
    assert forall|a:real| #[trigger] crate::compiler::lra_eval_active_domain(t,a,0,t.ts_spec().len() as int)
        == (exists|k:int| 0<=k<adom.len() && #[trigger] crate::lra_rqc_philly::lra_rat_value(adom[k].view_rat())==a) by {
        if crate::compiler::lra_eval_active_domain(t,a,0,t.ts_spec().len() as int) {
            let j=choose|j:int| 0<=j<t.ts_spec().len() && #[trigger] crate::trace::snapshot_contains_real(t.snapshots_spec()[j],a);
            let r=choose|r:(int,int)| #[trigger] crate::trace::snapshot_contains_rat(t.snapshots_spec()[j],r)
                && crate::lra_rqc_philly::lra_rat_value(r)==a;
            assert(crate::num::rat_wf(r));
            assert(crate::trace::trace_active_domain_contains(t,r));
            let k=choose|k:int| 0<=k<adom.len() && crate::num::rat_eq((#[trigger] adom[k]).view_rat(),r);
            crate::locality::lemma_real_fraction_order(adom[k].view_rat(),r);
            assert(crate::lra_rqc_philly::lra_rat_value(adom[k].view_rat())==a);
        }
        if exists|k:int| 0<=k<adom.len() && #[trigger] crate::lra_rqc_philly::lra_rat_value(adom[k].view_rat())==a {
            let k=choose|k:int| 0<=k<adom.len() && #[trigger] crate::lra_rqc_philly::lra_rat_value(adom[k].view_rat())==a;
            let r=adom[k].view_rat();
            assert(crate::trace::trace_active_domain_contains(t,r));
            let j=choose|j:int| 0<=j<t.snapshots_spec().len() && #[trigger] crate::trace::snapshot_contains_rat(t.snapshots_spec()[j],r);
            assert(crate::trace::snapshot_contains_real(t.snapshots_spec()[j],a));
        }
    }
}

spec fn nra_adom_search(q:NraExecutableQuery,t:IndexedTrace,i:int,env:Seq<ExactRat>,adom:Seq<ExactRat>,start:int) -> bool {
    exists|k:int| start<=k<adom.len() && #[trigger] nra_full_eval(q,t,i,Seq::empty().push(adom[k])+env)
}

proof fn lemma_nra_adom_search(q:NraExecutableQuery,t:IndexedTrace,i:int,env:Seq<ExactRat>,adom:Seq<ExactRat>)
    requires nra_domain_covers(adom,t),
    ensures nra_adom_search(q,t,i,env,adom,0) == nra_full_eval(NraExecutableQuery::ExAdom(Box::new(q)),t,i,env),
{
    let e=core_lra_real_env(env);
    let len=t.ts_spec().len() as int;
    let v=nra_eval_tree(q);
    let eval=|a:real| crate::compiler::lra_eval_tree(v,t,i,Seq::empty().push(a)+e,0,len);
    if nra_adom_search(q,t,i,env,adom,0) {
        let k=choose|k:int| 0<=k<adom.len() && #[trigger] nra_full_eval(q,t,i,Seq::empty().push(adom[k])+env);
        let x=adom[k];
        let a=crate::lra_rqc_philly::lra_rat_value(x.view_rat());
        assert(core_lra_real_env(Seq::empty().push(x)+env) =~= Seq::empty().push(a)+e);
        assert(eval(a));
        assert(crate::compiler::lra_eval_active_domain(t,a,0,len));
        assert(crate::compiler::lra_eval_tree(v,t,i,Seq::empty().push(a)+e,0,len));
    }
    let ex=NraExecutableQuery::ExAdom(Box::new(q));
    if nra_full_eval(ex,t,i,env) {
        let a=choose|a:real| #![trigger Seq::<real>::empty().push(a)]
            crate::compiler::lra_eval_active_domain(t,a,0,len) && crate::compiler::lra_eval_tree(v,t,i,Seq::empty().push(a)+e,0,len);
        let k=choose|k:int| 0<=k<adom.len() && #[trigger] crate::lra_rqc_philly::lra_rat_value(adom[k].view_rat())==a;
        assert(core_lra_real_env(Seq::empty().push(adom[k])+env) =~= Seq::empty().push(a)+e);
        assert(nra_full_eval(q,t,i,Seq::empty().push(adom[k])+env));
    }
}

#[derive(Clone, Copy)]
struct NraTemporalBand<'a> {
    guard: Option<&'a NraExecutableQuery>,
    witness: &'a NraExecutableQuery,
    anchor: usize,
    end: usize,
    past: bool,
}

spec fn nra_path_bounds(band:NraTemporalBand, j:int) -> (int,int) {
    if band.past { (j+1, band.anchor as int+1) } else { (band.anchor as int,j) }
}

spec fn nra_path_tail(band:NraTemporalBand,t:IndexedTrace,e:Seq<ExactRat>,lo:int,hi:int) -> bool {
    match band.guard {
        None => true,
        Some(p) => forall|k:int| lo<=k<hi ==> #[trigger] nra_full_eval(*p,t,k,e),
    }
}

spec fn nra_band_unexplored(band:NraTemporalBand,t:IndexedTrace,e:Seq<ExactRat>,first:int) -> bool {
    exists|j:int| first<=j<band.end && #[trigger] nra_full_eval(*band.witness,t,j,e)
        && nra_path_tail(band,t,e,nra_path_bounds(band,j).0,nra_path_bounds(band,j).1)
}

proof fn lemma_nra_band_first_transition(band:NraTemporalBand,t:IndexedTrace,e:Seq<ExactRat>,j:int)
    requires j<band.end,
    ensures nra_band_unexplored(band,t,e,j) ==
        ((nra_full_eval(*band.witness,t,j,e)
            && nra_path_tail(band,t,e,nra_path_bounds(band,j).0,nra_path_bounds(band,j).1))
            || nra_band_unexplored(band,t,e,j+1)),
{
    if nra_band_unexplored(band,t,e,j) {
        let v=choose|v:int| j<=v<band.end && #[trigger] nra_full_eval(*band.witness,t,v,e)
            && nra_path_tail(band,t,e,nra_path_bounds(band,v).0,nra_path_bounds(band,v).1);
        if v>j {assert(nra_band_unexplored(band,t,e,j+1));}
    }
    if nra_band_unexplored(band,t,e,j+1) {
        let v=choose|v:int| j+1<=v<band.end && #[trigger] nra_full_eval(*band.witness,t,v,e)
            && nra_path_tail(band,t,e,nra_path_bounds(band,v).0,nra_path_bounds(band,v).1);
        assert(nra_band_unexplored(band,t,e,j));
    }
}

proof fn lemma_nra_path_first_transition(band:NraTemporalBand,t:IndexedTrace,e:Seq<ExactRat>,k:int,hi:int)
    requires band.guard.is_some(), k<hi,
    ensures nra_path_tail(band,t,e,k,hi) == (nra_full_eval(*band.guard.unwrap(),t,k,e)
        && nra_path_tail(band,t,e,k+1,hi)),
{
    if nra_path_tail(band,t,e,k+1,hi) && nra_full_eval(*band.guard.unwrap(),t,k,e) {
        assert forall|j:int| k<=j<hi implies #[trigger] nra_full_eval(*band.guard.unwrap(),t,j,e) by {
            if k<j {assert(nra_full_eval(*band.guard.unwrap(),t,j,e));}
        }
    }
}

spec fn nra_band_compatible(q:NraExecutableQuery,band:NraTemporalBand,iv:Interval) -> bool {
    match q {
        NraExecutableQuery::Once(iv2,p) => iv==iv2 && band.past && band.guard.is_none() && *band.witness==*p,
        NraExecutableQuery::Eventually(iv2,p) => iv==iv2 && !band.past && band.guard.is_none() && *band.witness==*p,
        NraExecutableQuery::Since(iv2,p,r) => iv==iv2 && band.past && band.guard.is_some()
            && *band.guard.unwrap()==*p && *band.witness==*r,
        NraExecutableQuery::Until(iv2,p,r) => iv==iv2 && !band.past && band.guard.is_some()
            && *band.guard.unwrap()==*p && *band.witness==*r,
        _=>false,
    }
}

spec fn nra_band_contains(band:NraTemporalBand,iv:Interval,ts:Seq<ExactRat>,first:int) -> bool {
    0<=first<=band.end<=ts.len()
        && forall|j:int| 0<=j<ts.len() ==> (first<=j<band.end)
            == #[trigger] crate::ast_macros::time_window_member(ts,iv,band.anchor as int,j,band.past)
}

#[verifier::spinoff_prover]
proof fn lemma_nra_search_equivalence(
    q:NraExecutableQuery,band:NraTemporalBand,iv:Interval,t:IndexedTrace,e:Seq<ExactRat>,first:int,
)
    requires nra_band_compatible(q,band,iv), nra_band_contains(band,iv,t.ts_spec(),first),
        band.anchor<t.ts_spec().len(),
    ensures nra_band_unexplored(band,t,e,first)==nra_full_eval(q,t,band.anchor as int,e),
{
    let ts=t.ts_spec();
    let i=band.anchor as int;
    let hi=ts.len() as int;
    let env=core_lra_real_env(e);
    let r=nra_eval_tree(*band.witness);
    let l=match band.guard {Some(p)=>nra_eval_tree(*p),None=>r};
    let cond=|j:int| crate::ast_macros::time_window_member(ts,iv,i,j,band.past);
    let path=|j:int| nra_path_tail(band,t,e,nra_path_bounds(band,j).0,nra_path_bounds(band,j).1);
    let sat=|j:int| crate::compiler::lra_eval_tree(r,t,j,env,0,hi);
    if nra_band_unexplored(band,t,e,first) {
        let j=choose|j:int| first<=j<band.end && #[trigger] nra_full_eval(*band.witness,t,j,e) && path(j);
        assert(cond(j));
        assert(sat(j));
        assert(ts[j]==ts[j]);
        if band.guard.is_some() {
            assert forall|k:int| #[trigger] crate::compiler::lra_eval_in_range(k,0,hi)
                && nra_path_bounds(band,j).0<=k<nra_path_bounds(band,j).1
                implies crate::compiler::lra_eval_tree(l,t,k,env,0,hi) by {
                assert(nra_full_eval(*band.guard.unwrap(),t,k,e));
            }
        }
        match q {
            NraExecutableQuery::Once(_,_) | NraExecutableQuery::Eventually(_,_) => {
                assert(nra_full_eval(q,t,i,e));
            },
            NraExecutableQuery::Since(_,_,_) | NraExecutableQuery::Until(_,_,_) => {
                assert(nra_full_eval(q,t,i,e));
            },
            _=>{},
        }
    }
    if nra_full_eval(q,t,i,e) {
        let j:int = match q {
            NraExecutableQuery::Once(_,_) | NraExecutableQuery::Eventually(_,_) => {
                choose|j:int| #![trigger ts[j]] 0<=j<hi && cond(j) && sat(j)
            },
            NraExecutableQuery::Since(_,_,_) | NraExecutableQuery::Until(_,_,_) => {
                choose|j:int| #![trigger ts[j]] 0<=j<hi && cond(j) && sat(j)
                    && (forall|k:int| #[trigger] crate::compiler::lra_eval_in_range(k,0,hi)
                        && nra_path_bounds(band,j).0<=k<nra_path_bounds(band,j).1 ==>
                            crate::compiler::lra_eval_tree(l,t,k,env,0,hi))
            },
            _=>{assert(false); 0int},
        };
        assert(first<=j<band.end);
        if let Some(p)=band.guard {
            assert forall|k:int| nra_path_bounds(band,j).0<=k<nra_path_bounds(band,j).1 implies
                #[trigger] nra_full_eval(*p,t,k,e) by {
                assert(crate::compiler::lra_eval_in_range(k,0,hi));
            }
        }
        assert(path(j));
        assert(sat(j));
        assert(nra_full_eval(*band.witness,t,j,e));
        assert(nra_band_unexplored(band,t,e,first));
    }
}

#[derive(Clone, Copy)]
enum NraTemporalFrame<'a> {
    Witness(NraTemporalBand<'a>, usize),
    Guard(NraTemporalBand<'a>, usize, usize),
}

enum NraTemporalAction<'a> {
    Done(bool),
    Evaluate(&'a NraExecutableQuery, usize, NraTemporalFrame<'a>),
}

spec fn nra_band_valid(b:NraTemporalBand,t:IndexedTrace) -> bool {
    &&& b.anchor<t.ts_spec().len()
    &&& t.ts_spec().len()<=usize::MAX
    &&& b.end <= t.ts_spec().len()
    &&& (b.past ==> b.end <= b.anchor + 1)
    &&& nra_query_wf_spec(*b.witness)
    &&& (b.guard.is_some() ==> nra_query_wf_spec(*b.guard.unwrap()))
}

spec fn nra_band_index_valid(b:NraTemporalBand,j:usize) -> bool {
    j<b.end && (!b.past ==> b.anchor<=j)
}

spec fn nra_temporal_frame_valid(f:NraTemporalFrame,t:IndexedTrace) -> bool {
    match f {
        NraTemporalFrame::Witness(b,j)=>nra_band_valid(b,t) && nra_band_index_valid(b,j),
        NraTemporalFrame::Guard(b,j,k)=>nra_band_valid(b,t) && nra_band_index_valid(b,j) && b.guard.is_some()
            && nra_path_bounds(b,j as int).0 < k <= nra_path_bounds(b,j as int).1,
    }
}

spec fn nra_temporal_frame_value(f:NraTemporalFrame,t:IndexedTrace,e:Seq<ExactRat>,value:bool) -> bool {
    match f {
        NraTemporalFrame::Witness(b,j)=>
            (value && nra_path_tail(b,t,e,nra_path_bounds(b,j as int).0,nra_path_bounds(b,j as int).1))
            || nra_band_unexplored(b,t,e,j as int+1),
        NraTemporalFrame::Guard(b,j,k)=>
            (value && nra_path_tail(b,t,e,k as int,nra_path_bounds(b,j as int).1))
            || nra_band_unexplored(b,t,e,j as int+1),
    }
}

spec fn nra_temporal_action_valid(a:NraTemporalAction,t:IndexedTrace) -> bool {
    match a {
        NraTemporalAction::Done(_)=>true,
        NraTemporalAction::Evaluate(q,i,f)=>
            i<t.ts_spec().len() && nra_query_wf_spec(*q) && nra_temporal_frame_valid(f,t),
    }
}

spec fn nra_temporal_action_value(a:NraTemporalAction,t:IndexedTrace,e:Seq<ExactRat>) -> bool {
    match a {
        NraTemporalAction::Done(v)=>v,
        NraTemporalAction::Evaluate(q,i,f)=>nra_temporal_frame_value(f,t,e,nra_full_eval(*q,t,i as int,e)),
    }
}

spec fn nra_eval_cost(q:NraExecutableQuery, n:nat, m:nat) -> nat
    decreases q,
{
    match q {
        NraExecutableQuery::Neg(p) => 2+nra_eval_cost(*p,n,m),
        NraExecutableQuery::Conj(p,r) | NraExecutableQuery::Disj(p,r) =>
            2+nra_eval_cost(*p,n,m)+nra_eval_cost(*r,n,m),
        NraExecutableQuery::Prev(_,p) | NraExecutableQuery::Next(_,p) => 1+nra_eval_cost(*p,n,m),
        NraExecutableQuery::ExAdom(p) => 1+m*(1+nra_eval_cost(*p,n,m)),
        NraExecutableQuery::Once(_,p) | NraExecutableQuery::Eventually(_,p) =>
            1+n*(1+nra_eval_cost(*p,n,m)),
        NraExecutableQuery::Since(_,p,r) | NraExecutableQuery::Until(_,p,r) =>
            1+n*(1+nra_eval_cost(*r,n,m)+n*(1+nra_eval_cost(*p,n,m))),
        _=>1,
    }
}

spec fn nra_guard_eval_cost(b:NraTemporalBand,n:nat,m:nat) -> nat {
    match b.guard {
        None=>0,
        Some(p)=>1+nra_eval_cost(*p,n,m),
    }
}

spec fn nra_trial_cost(b:NraTemporalBand,n:nat,m:nat) -> nat {
    1+nra_eval_cost(*b.witness,n,m)+n*nra_guard_eval_cost(b,n,m)
}

spec fn nra_temporal_frame_cost(f:NraTemporalFrame,n:nat,m:nat) -> nat {
    match f {
        NraTemporalFrame::Witness(b,j)=>1+((b.end-j-1) as nat)*nra_trial_cost(b,n,m)+n*nra_guard_eval_cost(b,n,m),
        NraTemporalFrame::Guard(b,j,k)=>1+((b.end-j-1) as nat)*nra_trial_cost(b,n,m)
            +((nra_path_bounds(b,j as int).1-k) as nat)*nra_guard_eval_cost(b,n,m),
    }
}

spec fn nra_temporal_action_cost(a:NraTemporalAction,n:nat,m:nat) -> nat {
    match a {
        NraTemporalAction::Done(_)=>0,
        NraTemporalAction::Evaluate(q,i,f)=>nra_eval_cost(*q,n,m)+nra_temporal_frame_cost(f,n,m),
    }
}

proof fn lemma_nat_product_partition(a:nat,b:nat,c:nat)
    requires b<=a,
    ensures a*c == (b*c)+((a-b) as nat)*c,
{
    assert(a*c == (b*c)+((a-b) as nat)*c) by (nonlinear_arith) requires b<=a;
}

#[verifier::spinoff_prover]
fn nra_enter_band<'a>(b:NraTemporalBand<'a>, first:usize, _trace:&IndexedTrace, Ghost(m):Ghost<nat>)
    -> (a:NraTemporalAction<'a>)
    requires nra_band_valid(b,*_trace), !b.past ==> b.anchor<=first,
    ensures
        nra_temporal_action_valid(a,*_trace),
        nra_band_closed(b) ==> nra_temporal_action_closed(a),
        nra_temporal_action_cost(a,_trace.ts_spec().len(),m) <=
            ((b.end-first) as nat)*nra_trial_cost(b,_trace.ts_spec().len(),m),
        forall|e:Seq<ExactRat>| #[trigger] nra_temporal_action_value(a,*_trace,e)==nra_band_unexplored(b,*_trace,e,first as int),
{
    let ghost t=*_trace;
    if first < b.end {
        proof {
            let n=t.ts_spec().len();
            lemma_nat_product_partition((b.end-first) as nat,1,nra_trial_cost(b,n,m));
            assert forall|e:Seq<ExactRat>| #[trigger] nra_band_unexplored(b,t,e,first as int) ==
                ((nra_full_eval(*b.witness,t,first as int,e)
                    && nra_path_tail(b,t,e,nra_path_bounds(b,first as int).0,nra_path_bounds(b,first as int).1))
                    || nra_band_unexplored(b,t,e,first as int+1)) by {
                lemma_nra_band_first_transition(b,t,e,first as int);
            }
        }
        NraTemporalAction::Evaluate(b.witness,first,NraTemporalFrame::Witness(b,first))
    } else {
        NraTemporalAction::Done(false)
    }
}

#[verifier::spinoff_prover]
fn nra_resume_temporal<'a>(f:NraTemporalFrame<'a>, value:bool, trace:&IndexedTrace, Ghost(m):Ghost<nat>)
    -> (a:NraTemporalAction<'a>)
    requires nra_temporal_frame_valid(f,*trace),
    ensures
        nra_temporal_action_valid(a,*trace),
        nra_temporal_closed(f) ==> nra_temporal_action_closed(a),
        nra_temporal_action_cost(a,trace.ts_spec().len(),m) < nra_temporal_frame_cost(f,trace.ts_spec().len(),m),
        forall|e:Seq<ExactRat>| #[trigger] nra_temporal_action_value(a,*trace,e)==nra_temporal_frame_value(f,*trace,e,value),
{
    let ghost t=*trace;
    match f {
        NraTemporalFrame::Witness(b,j)=>{
            if !value {return nra_enter_band(b,j+1,trace,Ghost(m));}
            let Some(p)=b.guard else {return NraTemporalAction::Done(true);};
            let (lo,hi)=if b.past {(j+1,b.anchor+1)} else {(b.anchor,j)};
            if lo>=hi {return NraTemporalAction::Done(true);}
            proof {
                let n=t.ts_spec().len();
                let c=nra_guard_eval_cost(b,n,m);
                assert((hi-lo) as nat<=n);
                lemma_nat_product_partition((hi-lo) as nat,1,c);
                lemma_nat_product_partition(n,(hi-lo) as nat,c);
                assert forall|e:Seq<ExactRat>| #[trigger] nra_path_tail(b,t,e,lo as int,hi as int) ==
                    (nra_full_eval(*p,t,lo as int,e) && nra_path_tail(b,t,e,lo as int+1,hi as int)) by {
                    lemma_nra_path_first_transition(b,t,e,lo as int,hi as int);
                }
            }
            NraTemporalAction::Evaluate(p,lo,NraTemporalFrame::Guard(b,j,lo+1))
        },
        NraTemporalFrame::Guard(b,j,k)=>{
            if !value {return nra_enter_band(b,j+1,trace,Ghost(m));}
            let hi=if b.past {b.anchor+1} else {j};
            if k>=hi {return NraTemporalAction::Done(true);}
            let p=b.guard.unwrap();
            proof {
                let n=t.ts_spec().len();
                lemma_nat_product_partition((hi-k) as nat,1,nra_guard_eval_cost(b,n,m));
                assert forall|e:Seq<ExactRat>| #[trigger] nra_path_tail(b,t,e,k as int,hi as int) ==
                    (nra_full_eval(*p,t,k as int,e) && nra_path_tail(b,t,e,k as int+1,hi as int)) by {
                    lemma_nra_path_first_transition(b,t,e,k as int,hi as int);
                }
            }
            NraTemporalAction::Evaluate(p,k,NraTemporalFrame::Guard(b,j,k+1))
        },
    }
}

#[verifier::spinoff_prover]
fn nra_begin_temporal<'a>(node:&'a NraExecutableQuery, trace:&IndexedTrace, i:usize, Ghost(m):Ghost<nat>)
    -> (a:NraTemporalAction<'a>)
    requires
        trace.wf_spec(), i<trace.ts_spec().len(), nra_query_wf_spec(*node),
        *node is Once || *node is Eventually || *node is Since || *node is Until,
    ensures
        nra_temporal_action_valid(a,*trace),
        nra_no_real_projection(*node) ==> nra_temporal_action_closed(a),
        nra_temporal_action_cost(a,trace.ts_spec().len(),m) < nra_eval_cost(*node,trace.ts_spec().len(),m),
        forall|e:Seq<ExactRat>| #[trigger] nra_temporal_action_value(a,*trace,e)==nra_full_eval(*node,*trace,i as int,e),
{
    let (interval,guard,witness,past)=match node {
        NraExecutableQuery::Once(iv,p)=>(iv,None,&**p,true),
        NraExecutableQuery::Eventually(iv,p)=>(iv,None,&**p,false),
        NraExecutableQuery::Since(iv,p,r)=>(iv,Some(&**p),&**r,true),
        NraExecutableQuery::Until(iv,p,r)=>(iv,Some(&**p),&**r,false),
        _=>unreachable!(),
    };
    let ts=trace.ts();
    let range=if past {verified_past_window_range(ts,interval,i)}
        else {verified_future_window_range(ts,interval,i)};
    let band=NraTemporalBand{guard,witness,anchor:i,end:range.end,past};
    proof {
        assert(nra_no_real_projection(*node) ==> nra_band_closed(band));
        assert(nra_band_compatible(*node,band,*interval));
        assert(nra_band_contains(band,*interval,ts@,range.start as int));
        assert(nra_band_valid(band,*trace));
        assert forall|e:Seq<ExactRat>| #[trigger] nra_band_unexplored(band,*trace,e,range.start as int)==nra_full_eval(*node,*trace,i as int,e) by {
            lemma_nra_search_equivalence(*node,band,*interval,*trace,e,range.start as int);
        }
    }
    proof {
        let n=ts@.len();
        lemma_nat_product_partition(n,(range.end-range.start) as nat,nra_trial_cost(band,n,m));
    }
    nra_enter_band(band,range.start,trace,Ghost(m))
}

#[derive(Clone, Copy)]
enum NraContinuation<'a> {
    Neg,
    Boolean { right: &'a NraExecutableQuery, anchor: usize, decisive: bool },
    Domain { body: &'a NraExecutableQuery, anchor: usize, next: usize },
    Temporal(NraTemporalFrame<'a>),
}

#[derive(Clone, Copy)]
enum NraEvalStep<'a> {
    Evaluate(&'a NraExecutableQuery, usize),
    Value(bool),
}

spec fn nra_eval_step_truth(s:NraEvalStep,t:IndexedTrace,e:Seq<ExactRat>) -> bool {
    match s {
        NraEvalStep::Evaluate(q,i)=>nra_full_eval(*q,t,i as int,e),
        NraEvalStep::Value(v)=>v,
    }
}

spec fn nra_eval_step_ready(s:NraEvalStep,t:IndexedTrace) -> bool {
    match s {
        NraEvalStep::Evaluate(q,i)=>nra_query_wf_spec(*q) && i<t.ts_spec().len(),
        NraEvalStep::Value(_)=>true,
    }
}

spec fn nra_eval_step_cost(s:NraEvalStep,n:nat,m:nat) -> nat {
    match s {NraEvalStep::Evaluate(q,_)=>nra_eval_cost(*q,n,m), NraEvalStep::Value(_)=>0}
}

spec fn nra_cont_cost(f:NraContinuation,n:nat,m:nat) -> nat {
    match f {
        NraContinuation::Neg=>1,
        NraContinuation::Boolean{right,..}=>1+nra_eval_cost(*right,n,m),
        NraContinuation::Domain{body,next,..}=>1+((m-next) as nat)*(1+nra_eval_cost(*body,n,m)),
        NraContinuation::Temporal(f)=>nra_temporal_frame_cost(f,n,m),
    }
}

spec fn nra_cont_input(f:NraContinuation,e:Seq<ExactRat>) -> Seq<ExactRat> {
    if f is Domain {e.drop_first()} else {e}
}

spec fn nra_cont_truth(f:NraContinuation,value:bool,t:IndexedTrace,e:Seq<ExactRat>,adom:Seq<ExactRat>) -> bool {
    match f {
        NraContinuation::Neg=>!value,
        NraContinuation::Boolean{right,anchor,decisive}=>if value==decisive {value}
            else {nra_full_eval(*right,t,anchor as int,e)},
        NraContinuation::Domain{body,anchor,next}=>value || nra_adom_search(*body,t,anchor as int,e.drop_first(),adom,next as int),
        NraContinuation::Temporal(f)=>nra_temporal_frame_value(f,t,e,value),
    }
}

spec fn nra_cont_ready(f:NraContinuation,t:IndexedTrace,e:Seq<ExactRat>,adom:Seq<ExactRat>) -> bool {
    match f {
        NraContinuation::Neg=>true,
        NraContinuation::Boolean{right,anchor,..}=>nra_query_wf_spec(*right) && anchor<t.ts_spec().len(),
        NraContinuation::Domain{body,anchor,next}=>nra_query_wf_spec(*body) && anchor<t.ts_spec().len()
            && 0<next<=adom.len() && e.len()>0 && e[0]==adom[next as int - 1],
        NraContinuation::Temporal(f)=>nra_temporal_frame_valid(f,t),
    }
}

spec fn nra_stack_truth(stack:Seq<NraContinuation>,value:bool,t:IndexedTrace,e:Seq<ExactRat>,adom:Seq<ExactRat>) -> bool
    decreases stack.len(),
{
    if stack.len()==0 {value}
    else {
        let f=stack.last();
        nra_stack_truth(stack.drop_last(),nra_cont_truth(f,value,t,e,adom),t,nra_cont_input(f,e),adom)
    }
}

spec fn nra_stack_env(stack:Seq<NraContinuation>,e:Seq<ExactRat>) -> Seq<ExactRat>
    decreases stack.len(),
{
    if stack.len()==0 {e}
    else {nra_stack_env(stack.drop_last(),nra_cont_input(stack.last(),e))}
}

spec fn nra_stack_ready(stack:Seq<NraContinuation>,t:IndexedTrace,e:Seq<ExactRat>,adom:Seq<ExactRat>) -> bool
    decreases stack.len(),
{
    stack.len()==0 || (nra_cont_ready(stack.last(),t,e,adom)
        && nra_stack_ready(stack.drop_last(),t,nra_cont_input(stack.last(),e),adom))
}

spec fn nra_stack_cost(stack:Seq<NraContinuation>,n:nat,m:nat) -> nat
    decreases stack.len(),
{
    if stack.len()==0 {0}
    else {nra_stack_cost(stack.drop_last(),n,m)+nra_cont_cost(stack.last(),n,m)}
}

proof fn lemma_nra_resume_push(
    stack:Seq<NraContinuation>,f:NraContinuation,t:IndexedTrace,e:Seq<ExactRat>,domain:Seq<ExactRat>, value: bool,
)
    ensures
        nra_stack_ready(stack.push(f),t,e,domain) == (nra_cont_ready(f,t,e,domain)
            && nra_stack_ready(stack,t,nra_cont_input(f,e),domain)),
        nra_stack_env(stack.push(f),e) == nra_stack_env(stack,nra_cont_input(f,e)),
        nra_stack_cost(stack.push(f),t.ts_spec().len(),domain.len()) ==
            nra_stack_cost(stack,t.ts_spec().len(),domain.len())+nra_cont_cost(f,t.ts_spec().len(),domain.len()),
        nra_stack_truth(stack.push(f),value,t,e,domain) ==
            nra_stack_truth(stack,nra_cont_truth(f,value,t,e,domain),t,nra_cont_input(f,e),domain),
{
    assert(stack.push(f).drop_last() =~= stack);
    assert(stack.push(f).last()==f);
}

#[verifier::spinoff_prover]
proof fn lemma_nra_adom_first(q:NraExecutableQuery,t:IndexedTrace,i:int,e:Seq<ExactRat>,domain:Seq<ExactRat>,k:int)
    requires 0<=k<domain.len(),
    ensures nra_adom_search(q,t,i,e,domain,k) ==
        (nra_full_eval(q,t,i,Seq::empty().push(domain[k])+e) || nra_adom_search(q,t,i,e,domain,k+1)),
{
    if nra_adom_search(q,t,i,e,domain,k) {
        let j=choose|j:int| k<=j<domain.len() && #[trigger] nra_full_eval(q,t,i,Seq::empty().push(domain[j])+e);
        if k<j {assert(nra_adom_search(q,t,i,e,domain,k+1));}
    }
    if nra_adom_search(q,t,i,e,domain,k+1) {
        let j=choose|j:int| k+1<=j<domain.len() && #[trigger] nra_full_eval(q,t,i,Seq::empty().push(domain[j])+e);
        assert(nra_adom_search(q,t,i,e,domain,k));
    }
}

fn nra_prepend_env(env:&mut Vec<ExactRat>,x:ExactRat)
    requires env_rat_wf(old(env)@),x.wf(),
    ensures final(env)@ =~= Seq::empty().push(x)+old(env)@,env_rat_wf(final(env)@),final(env)@.drop_first() =~= old(env)@,
{
    let ghost e=env@;
    env.insert(0,x);
    assert(env@ =~= Seq::empty().push(x)+e);
    assert forall|k:int| 0<=k<env@.len() implies (#[trigger] env@[k]).wf() by {
        if k>0 {assert(env@[k]==e[k-1]);}
    }
}

fn nra_pop_env(env:&mut Vec<ExactRat>)
    requires env_rat_wf(old(env)@), old(env)@.len()>0,
    ensures final(env)@ =~= old(env)@.drop_first(), env_rat_wf(final(env)@),
{
    let ghost e=env@;
    env.remove(0);
    assert(env@ =~= e.drop_first());
    assert forall|k:int| 0<=k<env@.len() implies (#[trigger] env@[k]).wf() by {
        assert(env@[k]==e[k+1]);
    }
}

struct NraSchedule<'a> {
    step: NraEvalStep<'a>,
    cont: Option<NraContinuation<'a>>,
}

impl<'a> NraSchedule<'a> {
    fn value(v:bool) -> (s:Self)
        ensures s.step==NraEvalStep::Value(v), s.cont.is_none(),
    {
        Self{step:NraEvalStep::Value(v),cont:None}
    }

    fn from_temporal(a:NraTemporalAction<'a>) -> (s:Self)
        ensures nra_temporal_action_closed(a) ==> nra_schedule_closed(s),
            forall|t:IndexedTrace,e:Seq<ExactRat>,aDom:Seq<ExactRat>| #[trigger] schedule_truth(s,t,e,aDom)==nra_temporal_action_value(a,t,e),
            forall|t:IndexedTrace,e:Seq<ExactRat>,aDom:Seq<ExactRat>| nra_temporal_action_valid(a,t) ==>
                #[trigger] schedule_ready(s,t,e,aDom),
            forall|e:Seq<ExactRat>| #[trigger] schedule_env(s,e)==e,
            forall|n:nat,m:nat| #[trigger] schedule_cost(s,n,m)==nra_temporal_action_cost(a,n,m),
    {
        match a {
            NraTemporalAction::Done(v)=>Self::value(v),
            NraTemporalAction::Evaluate(q,i,f)=>{
                Self{step:NraEvalStep::Evaluate(q,i),cont:Some(NraContinuation::Temporal(f))}
            },
        }
    }
}

spec fn schedule_truth(s:NraSchedule,t:IndexedTrace,e:Seq<ExactRat>,adom:Seq<ExactRat>) -> bool {
    let v=nra_eval_step_truth(s.step,t,e);
    match s.cont {Some(f)=>nra_cont_truth(f,v,t,e,adom),None=>v}
}

spec fn schedule_ready(s:NraSchedule,t:IndexedTrace,e:Seq<ExactRat>,adom:Seq<ExactRat>) -> bool {
    nra_eval_step_ready(s.step,t) && match s.cont {Some(f)=>nra_cont_ready(f,t,e,adom),None=>true}
}

spec fn schedule_env(s:NraSchedule,e:Seq<ExactRat>) -> Seq<ExactRat> {
    match s.cont {Some(f)=>nra_cont_input(f,e),None=>e}
}

spec fn schedule_cost(s:NraSchedule,n:nat,m:nat) -> nat {
    nra_eval_step_cost(s.step,n,m)+match s.cont {Some(f)=>nra_cont_cost(f,n,m),None=>0nat}
}

spec fn nra_quantified_impl_valid<'a, F:Fn(&'a NraExecutableQuery,usize,&[ExactRat])->Result<bool,NraEvalError>>(
    solve:&F, t:IndexedTrace,
) -> bool {
    &&& forall|q:&'a NraExecutableQuery,i:usize,e:&[ExactRat]| i<t.ts_spec().len()
        && nra_query_wf_spec(*q) && env_rat_wf(e@) ==> #[trigger] solve.requires((q,i,e))
    &&& forall|q:&'a NraExecutableQuery,i:usize,e:&[ExactRat],out:Result<bool,NraEvalError>|
        #[trigger] solve.ensures((q,i,e),out) && i<t.ts_spec().len()
        && nra_query_wf_spec(*q) && env_rat_wf(e@) && out.is_ok() ==>
            nra_full_eval(NraExecutableQuery::ExR(Box::new(*q)),t,i as int,e@)==out.unwrap()
}

#[verifier::spinoff_prover]
fn nra_open_neighbors<'a>(
    iv:&Interval, p:&'a NraExecutableQuery, i:usize, trace:&IndexedTrace, past:bool,
) -> (s:NraEvalStep<'a>)
    requires i<trace.ts_spec().len(), trace.wf_spec(), iv.wf(),
        nra_query_wf_spec(*p),
    ensures
        nra_eval_step_ready(s,*trace),
        nra_no_real_projection(*p) ==> nra_step_closed(s),
        forall|n:nat,m:nat| #[trigger] nra_eval_step_cost(s,n,m)<=nra_eval_cost(*p,n,m),
        forall|e:Seq<ExactRat>| #[trigger] nra_eval_step_truth(s,*trace,e) ==
            nra_full_eval(if past {NraExecutableQuery::Prev(*iv,Box::new(*p))}
                else {NraExecutableQuery::Next(*iv,Box::new(*p))},*trace,i as int,e),
{
    let ts=trace.ts();
    let j=if past {
        if i==0 {return NraEvalStep::Value(false);}
        i-1
    } else {
        if i+1>=ts.len() {return NraEvalStep::Value(false);}
        i+1
    };
    let span=if past {ts[i].sub(&ts[j])} else {ts[j].sub(&ts[i])};
    let contains=iv.contains(&span);
    proof {
        use crate::num::rat_sub;
        let raw=if past {rat_sub(ts@[i as int].view_rat(),ts@[j as int].view_rat())}
            else {rat_sub(ts@[j as int].view_rat(),ts@[i as int].view_rat())};
        let a=if past {ts@[i as int].view_rat()} else {ts@[j as int].view_rat()};
        let b=if past {ts@[j as int].view_rat()} else {ts@[i as int].view_rat()};
        crate::locality::lemma_time_shift(a,b);
        crate::locality::lemma_real_fraction_order(span.view_rat(),raw);
        let d=crate::lra_rqc_philly::lra_rat_value(span.view_rat());
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),span.view_rat());
        if let crate::interval::RightBound::Finite(ref q)=iv.right {
            crate::locality::lemma_real_fraction_order(span.view_rat(),q.view_rat());
        }
        assert(contains==crate::compiler::lra_real_interval(*iv,d));
    }
    if contains {NraEvalStep::Evaluate(p,j)} else {NraEvalStep::Value(false)}
}

spec fn nra_band_closed(b:NraTemporalBand) -> bool {
    nra_no_real_projection(*b.witness)
        && match b.guard { Some(p)=>nra_no_real_projection(*p), None=>true }
}

spec fn nra_temporal_closed(f:NraTemporalFrame) -> bool {
    match f { NraTemporalFrame::Witness(b,_) | NraTemporalFrame::Guard(b,_,_)=>nra_band_closed(b) }
}

spec fn nra_temporal_action_closed(a:NraTemporalAction) -> bool {
    match a {
        NraTemporalAction::Evaluate(q,_,f)=>nra_no_real_projection(*q) && nra_temporal_closed(f),
        NraTemporalAction::Done(_)=>true,
    }
}

spec fn nra_step_closed(s:NraEvalStep) -> bool {
    match s { NraEvalStep::Evaluate(q,_)=>nra_no_real_projection(*q), NraEvalStep::Value(_)=>true }
}

spec fn nra_cont_closed(f:NraContinuation) -> bool {
    match f {
        NraContinuation::Boolean{right,..}=>nra_no_real_projection(*right),
        NraContinuation::Domain{body,..}=>nra_no_real_projection(*body),
        NraContinuation::Temporal(f)=>nra_temporal_closed(f),
        NraContinuation::Neg=>true,
    }
}

spec fn nra_stack_closed(stack:Seq<NraContinuation>) -> bool
    decreases stack.len(),
{
    stack.len()==0 || (nra_cont_closed(stack.last()) && nra_stack_closed(stack.drop_last()))
}

proof fn lemma_nra_stack_closed_push(stack:Seq<NraContinuation>,f:NraContinuation)
    ensures nra_stack_closed(stack.push(f)) == (nra_cont_closed(f) && nra_stack_closed(stack)),
{
    assert(stack.push(f).drop_last() =~= stack);
}

spec fn nra_schedule_closed(s:NraSchedule) -> bool {
    nra_step_closed(s.step) && match s.cont { Some(f)=>nra_cont_closed(f),None=>true }
}

proof fn lemma_nra_qf_mode_sem(
    q:QFPolyFormula,t:IndexedTrace,i:int,e:Seq<ExactRat>,closed:bool,
)
    ensures
        closed ==> nra_qf_eval_mode(q,e,closed).is_some(),
        nra_qf_eval_mode(q,e,closed).is_some() ==> nra_full_eval(NraExecutableQuery::PureQF(q),t,i,e)
            == nra_qf_eval_mode(q,e,closed).unwrap(),
    decreases q,
{
    if !closed {
        if nra_qf_eval_model(q,e).is_some() { lemma_nra_qf_present(q,t,i,e); }
    } else {
        match q {
            QFPolyFormula::Atom(_) => {},
            QFPolyFormula::Neg(p) => lemma_nra_qf_mode_sem(*p,t,i,e,closed),
            QFPolyFormula::Conj(p,r) | QFPolyFormula::Disj(p,r) => {
                lemma_nra_qf_mode_sem(*p,t,i,e,closed);
                lemma_nra_qf_mode_sem(*r,t,i,e,closed);
            },
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_rel_missing(rel:String,args:Vec<usize>,t:IndexedTrace,i:int,e:Seq<ExactRat>)
    requires !nra_eval_rel_bindings(args@,e),
    ensures !nra_full_eval(NraExecutableQuery::Rel{rel,args},t,i,e),
{
    let j=choose|j:int| 0<=j<args@.len() && (#[trigger] args@[j])>=e.len();
    let env=core_lra_real_env(e);
    let params=Seq::new(args@.len(),|k:int| LraPoly::Var(args@[k] as int));
    let cast=Seq::new(args@.len(),|k:int| args@[k] as int);
    assert(params =~= Seq::new(cast.len(),|k:int| LraPoly::Var(cast[k])));
    assert(nra_eval_tree(NraExecutableQuery::Rel{rel,args}) == crate::compiler::LraEvalTree::Rel(rel@,params));
    assert(params[j]==LraPoly::Var(args@[j] as int));
    if nra_full_eval(NraExecutableQuery::Rel{rel,args},t,i,e) {
        assert forall|k:int| 0<=k<params.len() implies #[trigger] crate::compiler::lra_real_poly_eval(params[k],env).is_some() by {};
        let value=crate::compiler::lra_real_poly_eval(params[j],env);
        assert(0<=j<params.len());
        assert(value.is_some());
        assert(value.is_none());
        assert(false);
    }
}

fn nra_leaf_outcome(choice:Option<bool>,closed:bool) -> (out:Result<bool,NraEvalError>)
    ensures out == match choice {
        Some(b)=>Ok(b),
        None=>if closed {Ok(false)} else {Err(NraEvalError::MalformedEnv)},
    },
{
    match choice {
        Some(b)=>Ok(b),
        None=>if closed {Ok(false)} else {Err(NraEvalError::MalformedEnv)},
    }
}

#[verifier::spinoff_prover]
fn nra_begin_domain<'a>(body:&'a NraExecutableQuery, _trace:&IndexedTrace, adom:&[ExactRat],
    i:usize,env:&mut Vec<ExactRat>) -> (out:NraSchedule<'a>)
    requires _trace.wf_spec(), i<_trace.ts_spec().len(), nra_query_wf_spec(*body),
        nra_domain_covers(adom@,*_trace), env_rat_wf(old(env)@),
    ensures nra_no_real_projection(*body) ==> nra_schedule_closed(out),
        schedule_ready(out,*_trace,final(env)@,adom@), env_rat_wf(final(env)@),
        schedule_env(out,final(env)@) =~= old(env)@,
        schedule_truth(out,*_trace,final(env)@,adom@)==
            nra_full_eval(NraExecutableQuery::ExAdom(Box::new(*body)),*_trace,i as int,old(env)@),
        schedule_cost(out,_trace.ts_spec().len(),adom@.len())
            < nra_eval_cost(NraExecutableQuery::ExAdom(Box::new(*body)),_trace.ts_spec().len(),adom@.len()),
{
    let ghost e=env@;
    proof { lemma_nra_adom_search(*body,*_trace,i as int,e,adom@); }
    if adom.len()==0 {return NraSchedule::value(false);}
    proof {
        lemma_nra_adom_first(*body,*_trace,i as int,e,adom@,0);
        lemma_nat_product_partition(adom@.len(),1,1+nra_eval_cost(*body,_trace.ts_spec().len(),adom@.len()));
    }
    nra_prepend_env(env,adom[0].clone_rat());
    NraSchedule{
        step:NraEvalStep::Evaluate(body,i),
        cont:Some(NraContinuation::Domain{body,anchor:i,next:1}),
    }
}

#[verifier::spinoff_prover]
fn nra_resume_step<'a>(f:NraContinuation<'a>, value:bool, trace:&IndexedTrace, adom:&[ExactRat],
    env:&mut Vec<ExactRat>) -> (out:NraSchedule<'a>)
    requires nra_cont_ready(f,*trace,old(env)@,adom@), env_rat_wf(old(env)@),
        nra_domain_covers(adom@,*trace),
    ensures nra_cont_closed(f) ==> nra_schedule_closed(out),
        schedule_ready(out,*trace,final(env)@,adom@), env_rat_wf(final(env)@),
        schedule_env(out,final(env)@) =~= nra_cont_input(f,old(env)@),
        schedule_truth(out,*trace,final(env)@,adom@)==nra_cont_truth(f,value,*trace,old(env)@,adom@),
        schedule_cost(out,trace.ts_spec().len(),adom@.len())
            < nra_cont_cost(f,trace.ts_spec().len(),adom@.len()),
{
    match f {
        NraContinuation::Neg=>NraSchedule::value(!value),
        NraContinuation::Boolean{right,anchor,decisive}=>{
            if value==decisive {NraSchedule::value(value)}
            else {NraSchedule{step:NraEvalStep::Evaluate(right,anchor),cont:None}}
        },
        NraContinuation::Temporal(inner)=>{
            let a=nra_resume_temporal(inner,value,trace,Ghost(adom@.len()));
            NraSchedule::from_temporal(a)
        },
        NraContinuation::Domain{body,anchor,next}=>{
            nra_pop_env(env);
            let ghost e=env@;
            if value || next>=adom.len() {return NraSchedule::value(value);}
            proof {
                lemma_nra_adom_first(*body,*trace,anchor as int,e,adom@,next as int);
                let m=adom@.len();
                lemma_nat_product_partition((m-next) as nat,1,1+nra_eval_cost(*body,trace.ts_spec().len(),m));
            }
            nra_prepend_env(env,adom[next].clone_rat());
            NraSchedule{
                step:NraEvalStep::Evaluate(body,anchor),
                cont:Some(NraContinuation::Domain{body,anchor,next:next+1}),
            }
        },
    }
}

#[verifier::spinoff_prover]
fn nra_enter_step<'a,F:Fn(&'a NraExecutableQuery,usize,&[ExactRat])->Result<bool,NraEvalError>>(
    q:&'a NraExecutableQuery,i:usize,trace:&IndexedTrace,adom:&[ExactRat],
    env:&mut Vec<ExactRat>,solve:&F,closed:bool,
) -> (out:Result<NraSchedule<'a>,NraEvalError>)
    requires nra_query_wf_spec(*q), trace.wf_spec(), i<trace.ts_spec().len(),
        nra_domain_covers(adom@,*trace), env_rat_wf(old(env)@),
        nra_quantified_impl_valid(solve,*trace), closed ==> nra_no_real_projection(*q),
    ensures closed ==> out.is_ok(),
        out.is_ok() ==> {
        &&& (closed ==> nra_schedule_closed(out.unwrap()))
        &&& schedule_ready(out.unwrap(),*trace,final(env)@,adom@)
        &&& env_rat_wf(final(env)@)
        &&& schedule_env(out.unwrap(),final(env)@) =~= old(env)@
        &&& schedule_truth(out.unwrap(),*trace,final(env)@,adom@)==nra_full_eval(*q,*trace,i as int,old(env)@)
        &&& schedule_cost(out.unwrap(),trace.ts_spec().len(),adom@.len()) <
            nra_eval_cost(*q,trace.ts_spec().len(),adom@.len())
    },
{
    let s=match q {
        NraExecutableQuery::PureQF(qf)=>{
            let result=qf.eval_rat_mode(env.as_slice(),closed);
            proof { lemma_nra_qf_mode_sem(*qf,*trace,i as int,env@,closed); }
            let value=result.ok_or(NraEvalError::MalformedEnv)?;
            NraSchedule::value(value)
        },
        NraExecutableQuery::Rel{rel,args}=>{
            let result=nra_eval_relation_at(trace,i,rel.as_str(),args.as_slice(),env.as_slice());
            let value=nra_leaf_outcome(result,closed)?;
            proof {
                if result.is_some() { lemma_nra_rel_value(*rel,*args,*trace,i as int,env@); }
                else { lemma_nra_rel_missing(*rel,*args,*trace,i as int,env@); }
            }
            NraSchedule::value(value)
        },
        NraExecutableQuery::Tp(v)=>{
            let result=nra_eval_tp_at(trace,i,*v,env.as_slice());
            let value=nra_leaf_outcome(result,closed)?;
            NraSchedule::value(value)
        },
        NraExecutableQuery::Neg(p)=>NraSchedule{step:NraEvalStep::Evaluate(p,i),cont:Some(NraContinuation::Neg)},
        NraExecutableQuery::Conj(p,r)|NraExecutableQuery::Disj(p,r)=>{
            let decisive=matches!(q,NraExecutableQuery::Disj(_,_));
            NraSchedule{
                step:NraEvalStep::Evaluate(p,i),
                cont:Some(NraContinuation::Boolean{right:r,anchor:i,decisive}),
            }
        },
        NraExecutableQuery::ExAdom(p)=>nra_begin_domain(p,trace,adom,i,env),
        NraExecutableQuery::ExR(p)=>{
            let view=env.as_slice();
            assert(solve.requires((&**p,i,view)));
            let answer=solve(p,i,view)?;
            assert(solve.ensures((&**p,i,view),Ok::<bool,NraEvalError>(answer)));
            NraSchedule::value(answer)
        },
        NraExecutableQuery::Prev(iv,p)|NraExecutableQuery::Next(iv,p)=>{
            let past=matches!(q,NraExecutableQuery::Prev(_,_));
            let step=nra_open_neighbors(iv,p,i,trace,past);
            NraSchedule{step,cont:None}
        },
        NraExecutableQuery::Once(_,_)|NraExecutableQuery::Eventually(_,_)|
        NraExecutableQuery::Since(_,_,_)|NraExecutableQuery::Until(_,_,_)=>{
            let a=nra_begin_temporal(q,trace,i,Ghost(adom@.len()));
            NraSchedule::from_temporal(a)
        },
    };
    Ok(s)
}

/// Evaluate the explicit stack with a supplied real-quantifier solver. The
/// solver contract is used only when an existential real binder is entered.
#[verifier::spinoff_prover]
fn nra_evaluate_from<'a,F:Fn(&'a NraExecutableQuery,usize,&[ExactRat])->Result<bool,NraEvalError>>(
    q:&'a NraExecutableQuery,trace:&IndexedTrace,adom:&[ExactRat],i:usize,
    initial:Vec<ExactRat>,solve:F, closed:bool,Ghost(start):Ghost<Seq<ExactRat>>,
) -> (out:Result<bool,NraEvalError>)
    requires nra_query_wf_spec(*q), trace.wf_spec(), i<trace.ts_spec().len(),
        nra_domain_covers(adom@,*trace), env_rat_wf(initial@), initial@ =~= start, nra_quantified_impl_valid(&solve,*trace),
        closed ==> nra_no_real_projection(*q),
    ensures closed ==> out.is_ok(),
        out.is_ok() ==> out.unwrap()==nra_full_eval(*q,*trace,i as int,start),
{
    let mut env=initial;
    let mut stack:Vec<NraContinuation>=Vec::new();
    let mut step=NraEvalStep::Evaluate(q,i);
    let ghost t=*trace;
    let ghost a=adom@;
    let ghost n=t.ts_spec().len();
    let ghost m=a.len();
    let ghost answer=nra_full_eval(*q,t,i as int,start);
    loop
        invariant
            t==*trace, a==adom@, n==t.ts_spec().len(),m==a.len(),
            answer==nra_full_eval(*q,*trace,i as int,start),
            t.wf_spec(), nra_domain_covers(a,t), env_rat_wf(env@), nra_quantified_impl_valid(&solve,t),
            nra_eval_step_ready(step,t),
            closed ==> nra_step_closed(step) && nra_stack_closed(stack@),
            nra_stack_ready(stack@,t,env@,a),
            nra_stack_env(stack@,env@) =~= start,
            nra_stack_truth(stack@,nra_eval_step_truth(step,t,env@),t,env@,a)==answer,
        decreases nra_stack_cost(stack@,n,m)+nra_eval_step_cost(step,n,m),
    {
        let ghost prior_stack=stack@;
        let ghost prior_env=env@;
        let ghost prior_step=step;
        let schedule=match step {
            NraEvalStep::Evaluate(q,i)=>nra_enter_step(q,i,trace,adom,&mut env,&solve,closed)?,
            NraEvalStep::Value(v)=>{
                if stack.len()==0 {
                    assert(stack@ =~= Seq::<NraContinuation>::empty());
                    assert(nra_eval_step_truth(step,t,env@)==v);
                    assert(nra_stack_truth(stack@,v,t,env@,a)==v);
                    assert(nra_stack_env(stack@,env@) =~= env@);
                    assert(v==nra_full_eval(*q,*trace,i as int,start));
                    assert(env@ =~= start);
                    let ret:Result<bool,NraEvalError>=Ok(v);
                    assert(ret.unwrap()==v);
                    assert(ret.unwrap()==nra_full_eval(*q,*trace,i as int,start));
                    return ret;
                }
                let f=stack.pop().unwrap();
                proof {
                    assert(prior_stack =~= stack@.push(f));
                    lemma_nra_resume_push(stack@,f,t,prior_env,a,v);
                    lemma_nra_stack_closed_push(stack@,f);
                }
                nra_resume_step(f,v,trace,adom,&mut env)
            }
        };
        proof {
            let from=schedule_env(schedule,env@);
            let value=schedule_truth(schedule,t,env@,a);
            assert(nra_stack_ready(stack@,t,from,a));
            assert(nra_stack_env(stack@,from) =~= start);
            assert(nra_stack_truth(stack@,value,t,from,a)==answer);
            assert(nra_stack_cost(stack@,n,m)+schedule_cost(schedule,n,m)
                < nra_stack_cost(prior_stack,n,m)+nra_eval_step_cost(prior_step,n,m));
        }
        step=schedule.step;
        if let Some(frame)=schedule.cont {
            proof {
                lemma_nra_resume_push(stack@,frame,t,env@,a,nra_eval_step_truth(step,t,env@));
                lemma_nra_stack_closed_push(stack@,frame);
            }
            stack.push(frame);
        }
    }
}

fn nra_evaluate_with<'a,F:Fn(&'a NraExecutableQuery,usize,&[ExactRat])->Result<bool,NraEvalError>>(
    q:&'a NraExecutableQuery,trace:&IndexedTrace,adom:&[ExactRat],i:usize,
    initial:Vec<ExactRat>,solve:F,
) -> (out:Result<bool,NraEvalError>)
    requires nra_query_wf_spec(*q), trace.wf_spec(), i<trace.ts_spec().len(),
        nra_domain_covers(adom@,*trace), env_rat_wf(initial@), nra_quantified_impl_valid(&solve,*trace),
    ensures out.is_ok() ==> out.unwrap()==nra_full_eval(*q,*trace,i as int,initial@),
{
    let ghost start=initial@;
    nra_evaluate_from(q,trace,adom,i,initial,solve,false,Ghost(start))
}

fn nra_without_projection(
    _q:&NraExecutableQuery,_i:usize,_env:&[ExactRat],
) -> (out:Result<bool,NraEvalError>)
    ensures out.is_err(),
{
    Err(NraEvalError::InvalidPlan)
}

#[verifier::spinoff_prover]
fn eval_nra_closed(
    q:&NraExecutableQuery,trace:&IndexedTrace,adom:&[ExactRat],i:usize,env:&[ExactRat],
) -> (out:Result<bool,NraEvalError>)
    requires
        nra_query_wf_spec(*q),trace.wf_spec(),i<trace.ts_spec().len(),nra_domain_covers(adom@,*trace),
        env_rat_wf(env@),nra_no_real_projection(*q),
    ensures out==Ok(nra_full_eval(*q,*trace,i as int,env@)),
{
    let mut initial=Vec::with_capacity(env.len());
    let mut k=0;
    while k<env.len()
        invariant k<=env@.len(),initial@ =~= env@.take(k as int),env_rat_wf(env@),
        decreases env@.len()-k,
    {
        initial.push(env[k].clone_rat());
        k+=1;
        assert(initial@ =~= env@.take(k as int));
    }
    assert(initial@ =~= env@);
    proof {
        assert forall|q:&NraExecutableQuery,i:usize,e:&[ExactRat]|
            #[trigger] call_requires(nra_without_projection,(q,i,e)) by {}
        assert forall|q:&NraExecutableQuery,i:usize,e:&[ExactRat],r:Result<bool,NraEvalError>|
            #[trigger] call_ensures(nra_without_projection,(q,i,e),r) implies r.is_err() by {}
        assert(nra_quantified_impl_valid(&nra_without_projection,*trace));
    }
    nra_evaluate_from(q,trace,adom,i,initial,nra_without_projection,true,Ghost(env@))
}

spec fn symbolic_count(e: Seq<Option<ExactRat>>) -> nat
    decreases e.len(),
{
    if e.len() == 0 { 0 }
    else { symbolic_count(e.drop_last()) + if e.last().is_none() { 1nat } else { 0nat } }
}

proof fn lemma_symbolic_prefix(e: Seq<Option<ExactRat>>, i: int)
    requires 0 <= i < e.len(),
    ensures symbolic_count(e.take(i + 1)) == symbolic_count(e.take(i))
        + if e[i].is_none() { 1nat } else { 0nat },
{
    assert(e.take(i + 1).drop_last() =~= e.take(i));
    assert(e.take(i + 1).last() == e[i]);
}

fn symbolic_prefix_count(env: &[Option<ExactRat>], end: usize) -> (count: usize)
    requires end <= env@.len(),
    ensures count == symbolic_count(env@.take(end as int)),
{
    let mut i = 0;
    let mut count = 0;
    while i < end
        invariant
            i <= end <= env@.len(), count <= i,
            count == symbolic_count(env@.take(i as int)),
        decreases end - i,
    {
        proof { lemma_symbolic_prefix(env@, i as int); }
        if env[i].is_none() { count += 1; }
        i += 1;
    }
    count
}

fn compress_sym_var(env: &[Option<ExactRat>], v: VarId) -> (out: Option<VarId>)
    ensures out == if v < env@.len() && env@[v as int].is_none() {
        Some(symbolic_count(env@.take(v as int)) as usize)
    } else { None },
{
    match env.get(v) {
        Some(None) => Some(symbolic_prefix_count(env, v)),
        Some(Some(_)) | None => None,
    }
}

spec fn symbolic_var_node(e: Seq<Option<ExactRat>>, v: int) -> Option<Poly> {
    if v < 0 || v >= e.len() { None }
    else {
        match e[v] {
            Some(x) => Some(Poly::Const(x)),
            None => Some(Poly::Var(symbolic_count(e.take(v)) as usize)),
        }
    }
}

fn resolve_var_poly(env: &[Option<ExactRat>], v: VarId) -> (out: Option<Poly>)
    ensures out == symbolic_var_node(env@, v as int),
{
    match env.get(v) {
        Some(Some(q)) => Some(Poly::Const(q.clone_rat())),
        Some(None) => Some(Poly::Var(symbolic_prefix_count(env, v))),
        None => None,
    }
}

spec fn symbolic_layout_wf(e: Seq<Option<ExactRat>>) -> bool {
    forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).is_some() ==> e[i].unwrap().wf()
}

spec fn symbolic_assignment(e: Seq<Option<ExactRat>>, s: Seq<real>) -> Seq<real> {
    Seq::new(e.len(), |i: int| match e[i] {
        Some(x) => lra_rat_value(x.view_rat()),
        None => s[symbolic_count(e.take(i)) as int],
    })
}

proof fn lemma_symbolic_count_prefix_bound(e: Seq<Option<ExactRat>>, i: int)
    requires 0 <= i <= e.len(),
    ensures symbolic_count(e.take(i)) <= i,
    decreases i,
{
    if i > 0 {
        lemma_symbolic_prefix(e, i - 1);
        lemma_symbolic_count_prefix_bound(e, i - 1);
    }
}

proof fn lemma_symbolic_count_monotone(e: Seq<Option<ExactRat>>, a: int, b: int)
    requires 0 <= a <= b <= e.len(),
    ensures symbolic_count(e.take(a)) <= symbolic_count(e.take(b)),
    decreases b - a,
{
    if a < b {
        lemma_symbolic_prefix(e, b - 1);
        lemma_symbolic_count_monotone(e, a, b - 1);
    }
}

proof fn lemma_symbolic_var_value(e: Seq<Option<ExactRat>>, s: Seq<real>, v: int)
    requires
        symbolic_layout_wf(e), 0 <= v < e.len(), v <= usize::MAX,
        symbolic_count(e) <= s.len(),
    ensures
        symbolic_var_node(e, v).is_some(),
        lra_poly_wf(lra_poly_view(symbolic_var_node(e, v).unwrap())),
        crate::compiler::lra_real_poly_eval(lra_poly_view(symbolic_var_node(e, v).unwrap()), s)
            == Some(symbolic_assignment(e, s)[v]),
{
    if e[v].is_none() {
        lemma_symbolic_prefix(e, v);
        lemma_symbolic_count_prefix_bound(e, v);
        lemma_symbolic_count_monotone(e, v+1, e.len() as int);
        assert(e.take(e.len() as int) =~= e);
        let idx = symbolic_count(e.take(v));
        assert(idx < s.len() && (idx as usize) as nat == idx);
    }
}

proof fn lemma_symbolic_prefix_binder(e: Seq<Option<ExactRat>>, value: Option<ExactRat>, i: int)
    requires 0 <= i <= e.len(),
    ensures symbolic_count((Seq::empty().push(value)+e).take(i+1)) ==
        symbolic_count(e.take(i)) + if value.is_none() { 1nat } else { 0nat },
    decreases i,
{
    let raised = Seq::empty().push(value)+e;
    if i == 0 {
        assert(raised.take(1) =~= Seq::empty().push(value));
        lemma_symbolic_prefix(raised,0);
        assert(raised.take(0).len()==0 && e.take(0).len()==0);
        assert(raised[0]==value);
        assert(symbolic_count(raised.take(0))==0);
        assert(symbolic_count(e.take(0))==0);
    } else {
        lemma_symbolic_prefix_binder(e, value, i-1);
        lemma_symbolic_prefix(raised, i);
        lemma_symbolic_prefix(e, i-1);
        assert(raised[i] == e[i-1]);
    }
}

proof fn lemma_symbolic_assignment_adom(e: Seq<Option<ExactRat>>, s: Seq<real>, x: ExactRat)
    requires symbolic_count(e) <= s.len(),
    ensures
        symbolic_count(Seq::empty().push(Some(x))+e) == symbolic_count(e),
        symbolic_assignment(Seq::empty().push(Some(x))+e, s)
            =~= Seq::empty().push(lra_rat_value(x.view_rat()))+symbolic_assignment(e,s),
{
    let raised=Seq::empty().push(Some(x))+e;
    let target=Seq::empty().push(lra_rat_value(x.view_rat()))+symbolic_assignment(e,s);
    lemma_symbolic_prefix_binder(e,Some(x),e.len() as int);
    assert(raised.take(raised.len() as int) =~= raised);
    assert(e.take(e.len() as int) =~= e);
    assert forall|i:int| 0<=i<raised.len() implies #[trigger] symbolic_assignment(raised,s)[i] == target[i] by {
        if i==0 { assert(raised[0]==Some(x)); }
        else {
            assert(raised[i]==e[i-1]);
            lemma_symbolic_prefix_binder(e,Some(x),i-1);
        }
    }
}

proof fn lemma_symbolic_assignment_exists(e: Seq<Option<ExactRat>>, s: Seq<real>, z: real)
    requires symbolic_count(e) <= s.len(),
    ensures
        symbolic_count(Seq::<Option<ExactRat>>::empty().push(None)+e) == symbolic_count(e)+1,
        symbolic_assignment(Seq::<Option<ExactRat>>::empty().push(None)+e, Seq::empty().push(z)+s)
            =~= Seq::empty().push(z)+symbolic_assignment(e,s),
{
    let raised=Seq::<Option<ExactRat>>::empty().push(None)+e;
    let symbols=Seq::empty().push(z)+s;
    let target=Seq::empty().push(z)+symbolic_assignment(e,s);
    lemma_symbolic_prefix_binder(e,None,e.len() as int);
    assert(raised.take(raised.len() as int) =~= raised);
    assert(e.take(e.len() as int) =~= e);
    assert forall|i:int| 0<=i<raised.len() implies #[trigger] symbolic_assignment(raised,symbols)[i] == target[i] by {
        if i==0 { assert(raised[0].is_none() && symbols[0]==z); }
        else {
            assert(raised[i]==e[i-1]);
            lemma_symbolic_prefix_binder(e,None,i-1);
            let idx=symbolic_count(e.take(i-1)) as int;
            lemma_symbolic_count_monotone(e,i-1,e.len() as int);
            if e[i-1].is_none() {
                lemma_symbolic_prefix(e,i-1);
                lemma_symbolic_count_monotone(e,i,e.len() as int);
                assert(idx<s.len() && symbols[idx+1]==s[idx]);
            }
        }
    }
}


spec fn polynomial_equations(work: Seq<(&Poly, &Poly)>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (lra_poly_view(*work.last().0) == lra_poly_view(*work.last().1)
        && polynomial_equations(work.drop_last()))
}

spec fn polynomial_equations_wf(work: Seq<(&Poly, &Poly)>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (lra_poly_wf(lra_poly_view(*work.last().0))
        && lra_poly_wf(lra_poly_view(*work.last().1)) && polynomial_equations_wf(work.drop_last()))
}

spec fn polynomial_equations_weight(work: Seq<(&Poly, &Poly)>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { polynomial_equations_weight(work.drop_last()) + poly_clone_weight(*work.last().0) }
}

proof fn lemma_polynomial_equation_push(work: Seq<(&Poly, &Poly)>, p:&Poly, q:&Poly)
    ensures
        polynomial_equations(work.push((p,q))) ==
            (polynomial_equations(work) && lra_poly_view(*p) == lra_poly_view(*q)),
        polynomial_equations_wf(work.push((p,q))) == (polynomial_equations_wf(work)
            && lra_poly_wf(lra_poly_view(*p)) && lra_poly_wf(lra_poly_view(*q))),
        polynomial_equations_weight(work.push((p,q))) ==
            polynomial_equations_weight(work) + poly_clone_weight(*p),
{
    assert(work.push((p,q)).drop_last() =~= work);
    assert(work.push((p,q)).last() == (p,q));
}

#[verifier::spinoff_prover]
fn polynomial_shape_eq(p:&Poly, q:&Poly) -> (equal:bool)
    requires lra_poly_wf(lra_poly_view(*p)), lra_poly_wf(lra_poly_view(*q)),
    ensures equal == (lra_poly_view(*p) == lra_poly_view(*q)),
{
    let mut work=Vec::new();
    proof { lemma_polynomial_equation_push(work@,p,q); }
    work.push((p,q));
    while work.len()>0
        invariant
            polynomial_equations_wf(work@),
            polynomial_equations(work@) == (lra_poly_view(*p) == lra_poly_view(*q)),
        decreases polynomial_equations_weight(work@),
    {
        let ghost prior=work@;
        let (a,b)=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push((a,b)));
            lemma_polynomial_equation_push(rest,a,b);
        }
        match (a,b) {
            (Poly::Const(x),Poly::Const(y))=>{
                proof { crate::locality::lemma_real_fraction_order(x.view_rat(),y.view_rat()); }
                if !x.eq_rat(y) { return false; }
            },
            (Poly::Var(x),Poly::Var(y))=>{
                if x!=y { return false; }
            },
            (Poly::Add(l,r),Poly::Add(s,t)) |
            (Poly::Sub(l,r),Poly::Sub(s,t)) |
            (Poly::Mul(l,r),Poly::Mul(s,t))=>{
                proof {
                    lemma_polynomial_equation_push(rest,&**r,&**t);
                    lemma_polynomial_equation_push(rest.push((&**r,&**t)),&**l,&**s);
                }
                work.push((&**r,&**t));
                work.push((&**l,&**s));
            },
            _=>return false,
        }
    }
    true
}

proof fn lemma_closed_polynomial(p:LraPoly,e:Seq<real>)
    requires crate::compiler::lra_real_poly_eval(p,Seq::empty()).is_some(),
    ensures crate::compiler::lra_real_poly_eval(p,e)==crate::compiler::lra_real_poly_eval(p,Seq::empty()),
    decreases p,
{
    use crate::compiler::lra_real_poly_eval;
    match p {
        LraPoly::Add(a,b) | LraPoly::Sub(a,b) | LraPoly::Mul(a,b)=>{
            assert(lra_real_poly_eval(*a,Seq::empty()).is_some() && lra_real_poly_eval(*b,Seq::empty()).is_some());
            lemma_closed_polynomial(*a,e);
            lemma_closed_polynomial(*b,e);
        },
        _=>{},
    }
}

spec fn folded_polynomial_source(a:Poly,b:Poly,op:PolyCloneOp,e:Seq<real>) -> Option<real> {
    crate::compiler::lra_real_poly_eval(lra_poly_view(poly_clone_node(op,a,b)),e)
}

spec fn folded_polynomial_ok(a:Poly,b:Poly,op:PolyCloneOp,p:Poly) -> bool {
    &&& (lra_poly_wf(lra_poly_view(a)) && lra_poly_wf(lra_poly_view(b)) ==> lra_poly_wf(lra_poly_view(p)))
    &&& forall|e:Seq<real>| #[trigger] folded_polynomial_source(a,b,op,e).is_some() ==>
        crate::compiler::lra_real_poly_eval(lra_poly_view(p),e) == folded_polynomial_source(a,b,op,e)
}

#[verifier::spinoff_prover]
fn polynomial_copy_root(op:PolyCloneOp,a:Poly,b:Poly) -> (out:Poly)
    ensures out == poly_clone_node(op,a,b),
{
    match op {
        PolyCloneOp::Add=>Poly::Add(Box::new(a),Box::new(b)),
        PolyCloneOp::Sub=>Poly::Sub(Box::new(a),Box::new(b)),
        PolyCloneOp::Mul=>Poly::Mul(Box::new(a),Box::new(b)),
    }
}

#[verifier::spinoff_prover]
fn compute_folded_polynomial_value(op:PolyCloneOp,a:&ExactRat,b:&ExactRat) -> (result:ExactRat)
    requires a.wf(),b.wf(),
    ensures result.wf(), lra_rat_value(result.view_rat()) == match op {
        PolyCloneOp::Add=>lra_rat_value(a.view_rat())+lra_rat_value(b.view_rat()),
        PolyCloneOp::Sub=>lra_rat_value(a.view_rat())-lra_rat_value(b.view_rat()),
        PolyCloneOp::Mul=>lra_rat_value(a.view_rat())*lra_rat_value(b.view_rat()),
    },
{
    let out=match op {
        PolyCloneOp::Add=>a.add(b),
        PolyCloneOp::Sub=>a.sub(b),
        PolyCloneOp::Mul=>a.mul(b),
    };
    proof {
        use crate::num::{rat_add,rat_sub,rat_mul};
        match op {
            PolyCloneOp::Add=>{
                crate::locality::lemma_time_shift(a.view_rat(),b.view_rat());
                crate::locality::lemma_real_fraction_order(out.view_rat(),rat_add(a.view_rat(),b.view_rat()));
            },
            PolyCloneOp::Sub=>{
                crate::locality::lemma_time_shift(a.view_rat(),b.view_rat());
                crate::locality::lemma_real_fraction_order(out.view_rat(),rat_sub(a.view_rat(),b.view_rat()));
            },
            PolyCloneOp::Mul=>{
                crate::nra_interval_filter::lemma_fraction_arith(a.view_rat(),b.view_rat());
                crate::locality::lemma_real_fraction_order(out.view_rat(),rat_mul(a.view_rat(),b.view_rat()));
            },
        }
    }
    out
}

spec fn nra_constant_value(p: Poly) -> Option<real> {
    crate::compiler::lra_real_poly_eval(lra_poly_view(p), Seq::empty())
}

proof fn lemma_folded_const_result(
    op:PolyCloneOp,a:Poly,b:Poly,x:real,y:real,p:Poly,
)
    requires nra_constant_value(a)==Some(x),nra_constant_value(b)==Some(y),
        lra_poly_wf(lra_poly_view(p)),
        forall|e:Seq<real>| #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(p),e)==
            Some(match op {
                PolyCloneOp::Add=>x+y,
                PolyCloneOp::Sub=>x-y,
                PolyCloneOp::Mul=>x*y,
            }),
    ensures folded_polynomial_ok(a,b,op,p),
{
    assert forall|e:Seq<real>| #[trigger] folded_polynomial_source(a,b,op,e).is_some() implies
        crate::compiler::lra_real_poly_eval(lra_poly_view(p),e)==folded_polynomial_source(a,b,op,e) by {
        lemma_closed_polynomial(lra_poly_view(a),e);
        lemma_closed_polynomial(lra_poly_view(b),e);
        match op { PolyCloneOp::Add=>{}, PolyCloneOp::Sub=>{}, PolyCloneOp::Mul=>{} }
    }
}

spec fn trivial_polynomial_rewrite(op:PolyCloneOp,a:Poly,b:Poly,p:Poly) -> bool {
    match op {
        PolyCloneOp::Add=> (nra_constant_value(a)==Some(0real) && p==b)
            || (nra_constant_value(b)==Some(0real) && p==a),
        PolyCloneOp::Sub=> (nra_constant_value(b)==Some(0real) && p==a)
            || (lra_poly_view(a)==lra_poly_view(b) && lra_poly_view(p)==LraPoly::Const(0real)),
        PolyCloneOp::Mul=> (nra_constant_value(a)==Some(1real) && p==b)
            || (nra_constant_value(b)==Some(1real) && p==a)
            || ((nra_constant_value(a)==Some(0real) || nra_constant_value(b)==Some(0real))
                && lra_poly_view(p)==LraPoly::Const(0real)),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_folded_trivial_result(op:PolyCloneOp,a:Poly,b:Poly,p:Poly)
    requires
        lra_poly_wf(lra_poly_view(a)),lra_poly_wf(lra_poly_view(b)),
        trivial_polynomial_rewrite(op,a,b,p),
    ensures folded_polynomial_ok(a,b,op,p),
{
    use crate::compiler::lra_real_poly_eval;
    assert forall|e:Seq<real>| #[trigger] folded_polynomial_source(a,b,op,e).is_some() implies
        lra_real_poly_eval(lra_poly_view(p),e)==folded_polynomial_source(a,b,op,e) by {
        if nra_constant_value(a).is_some() { lemma_closed_polynomial(lra_poly_view(a),e); }
        if nra_constant_value(b).is_some() { lemma_closed_polynomial(lra_poly_view(b),e); }
        let x=lra_real_poly_eval(lra_poly_view(a),e).unwrap();
        let y=lra_real_poly_eval(lra_poly_view(b),e).unwrap();
        assert(x*0real==0real && 0real*y==0real && x*1real==x && 1real*y==y) by (nonlinear_arith);
        match op { PolyCloneOp::Add=>{}, PolyCloneOp::Sub=>{}, PolyCloneOp::Mul=>{} }
    }
}

#[verifier::spinoff_prover]
fn checked_fold_polynomials(op:PolyCloneOp,a:Poly,b:Poly) -> (out:Poly)
    ensures folded_polynomial_ok(a,b,op,out),
{
    if !a.all_rats_wf() || !b.all_rats_wf() {
        let p=polynomial_copy_root(op,a,b);
        proof { match op { PolyCloneOp::Add=>{}, PolyCloneOp::Sub=>{}, PolyCloneOp::Mul=>{} } }
        return p;
    }
    let zero=ExactRat::zero();
    proof {
        assert(lra_rat_value(zero.view_rat())==0real) by (nonlinear_arith)
            requires zero.view_rat()==crate::num::rat_zero();
    }
    if matches!(op,PolyCloneOp::Sub) && polynomial_shape_eq(&a,&b) {
        let p=Poly::Const(zero);
        proof { lemma_folded_trivial_result(op,a,b,p); }
        return p;
    }
    let empty:Vec<ExactRat> =Vec::new();
    let env=empty.as_slice();
    assert(env@ =~= Seq::<ExactRat>::empty());
    assert(core_lra_real_env(env@) =~= Seq::<real>::empty());
    let ac=a.eval_rat_wf(env);
    let bc=b.eval_rat_wf(env);
    assert(crate::formula::poly_eval_model(a,env@)==nra_constant_value(a));
    assert(crate::formula::poly_eval_model(b,env@)==nra_constant_value(b));
    assert(nra_constant_value(a)==(match ac {Some(x)=>Some(lra_rat_value(x.view_rat())),None=>None}));
    assert(nra_constant_value(b)==(match bc {Some(x)=>Some(lra_rat_value(x.view_rat())),None=>None}));
    if let (Some(x),Some(y))=(&ac,&bc) {
        let c=compute_folded_polynomial_value(op,x,y);
        let p=Poly::Const(c);
        proof { lemma_folded_const_result(op,a,b,lra_rat_value(x.view_rat()),lra_rat_value(y.view_rat()),p); }
        return p;
    }
    let one=ExactRat::one();
    proof {
        assert(lra_rat_value(one.view_rat())==1real) by (nonlinear_arith)
            requires one.view_rat()==(1int,1int);
    }
    let mut left_zero=false;
    let mut right_zero=false;
    let mut left_one=false;
    let mut right_one=false;
    if let Some(ref x)=ac {
        proof {
            crate::locality::lemma_real_fraction_order(x.view_rat(),zero.view_rat());
            crate::locality::lemma_real_fraction_order(x.view_rat(),one.view_rat());
        }
        left_zero=x.is_zero();
        if matches!(op,PolyCloneOp::Mul) {left_one=x.eq_rat(&one);}
    }
    if let Some(ref y)=bc {
        proof {
            crate::locality::lemma_real_fraction_order(y.view_rat(),zero.view_rat());
            crate::locality::lemma_real_fraction_order(y.view_rat(),one.view_rat());
        }
        right_zero=y.is_zero();
        if matches!(op,PolyCloneOp::Mul) {right_one=y.eq_rat(&one);}
    }
    if matches!(op,PolyCloneOp::Mul) && (left_zero || right_zero) {
        let p=Poly::Const(zero);
        proof { lemma_folded_trivial_result(op,a,b,p); }
        return p;
    }
    if matches!(op,PolyCloneOp::Add) && left_zero || matches!(op,PolyCloneOp::Mul) && left_one {
        proof { lemma_folded_trivial_result(op,a,b,b); }
        return b;
    }
    if !matches!(op,PolyCloneOp::Mul) && right_zero || matches!(op,PolyCloneOp::Mul) && right_one {
        proof { lemma_folded_trivial_result(op,a,b,a); }
        return a;
    }
    let p=polynomial_copy_root(op,a,b);
    proof { match op { PolyCloneOp::Add=>{}, PolyCloneOp::Sub=>{}, PolyCloneOp::Mul=>{} } }
    p
}


#[derive(Clone, Copy)]
enum SymbolicPolyWork<'a> {
    Visit(&'a Poly),
    Join(PolyCloneOp),
}

spec fn symbolic_poly_refines(result:Poly, input:Poly, env:Seq<Option<ExactRat>>) -> bool {
    &&& lra_poly_wf(lra_poly_view(result))
    &&& forall|s:Seq<real>| symbolic_count(env)<=s.len() ==>
        #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(input),symbolic_assignment(env,s)).is_some()
    &&& forall|s:Seq<real>| symbolic_count(env)<=s.len() ==>
        #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(result),s) ==
            crate::compiler::lra_real_poly_eval(lra_poly_view(input),symbolic_assignment(env,s))
}

spec fn symbolic_stack_refines(vals:Seq<Poly>, shape:Seq<Poly>, env:Seq<Option<ExactRat>>) -> bool {
    &&& vals.len()==shape.len()
    &&& forall|i:int| 0<=i<vals.len() ==> #[trigger] symbolic_poly_refines(vals[i],shape[i],env)
}

spec fn symbolic_poly_work_wf(work:Seq<SymbolicPolyWork>) -> bool
    decreases work.len(),
{
    work.len()==0 || (match work.last() {
        SymbolicPolyWork::Visit(q)=> lra_poly_wf(lra_poly_view(*q)),
        SymbolicPolyWork::Join(_)=>true,
    } && symbolic_poly_work_wf(work.drop_last()))
}

spec fn symbolic_poly_work_cost(work:Seq<SymbolicPolyWork>) -> nat
    decreases work.len(),
{
    if work.len()==0 {0}
    else {symbolic_poly_work_cost(work.drop_last())+match work.last() {
        SymbolicPolyWork::Visit(q)=>poly_clone_weight(*q),
        SymbolicPolyWork::Join(_)=>1,
    }}
}

spec fn symbolic_poly_pending(work:Seq<SymbolicPolyWork>, shape:Seq<Poly>) -> Option<Seq<Poly>>
    decreases work.len(),
{
    if work.len()==0 {Some(shape)}
    else {
        let rest=work.drop_last();
        match work.last() {
            SymbolicPolyWork::Visit(p)=>symbolic_poly_pending(rest,shape.push(*p)),
            SymbolicPolyWork::Join(op)=>if shape.len()<2 {None} else {
                let out=poly_clone_node(op,shape[shape.len() as int-2],shape.last());
                symbolic_poly_pending(rest,shape.drop_last().drop_last().push(out))
            }
        }
    }
}

proof fn lemma_symbolic_poly_enqueue(work:Seq<SymbolicPolyWork>, w:SymbolicPolyWork, shape:Seq<Poly>)
    ensures
        symbolic_poly_work_wf(work.push(w))==(symbolic_poly_work_wf(work) && match w {
            SymbolicPolyWork::Visit(q)=> lra_poly_wf(lra_poly_view(*q)),
            SymbolicPolyWork::Join(_)=>true,
        }),
        symbolic_poly_work_cost(work.push(w))==symbolic_poly_work_cost(work)+match w {
            SymbolicPolyWork::Visit(q)=>poly_clone_weight(*q),
            SymbolicPolyWork::Join(_)=>1,
        },
        symbolic_poly_pending(work.push(w),shape)==match w {
            SymbolicPolyWork::Visit(p)=>symbolic_poly_pending(work,shape.push(*p)),
            SymbolicPolyWork::Join(op)=>if shape.len()<2 {None} else {
                let out=poly_clone_node(op,shape[shape.len() as int-2],shape.last());
                symbolic_poly_pending(work,shape.drop_last().drop_last().push(out))
            }
        },
{
    assert(work.push(w).drop_last() =~= work);
    assert(work.push(w).last()==w);
}

proof fn lemma_symbolic_result_push(vals:Seq<Poly>, shapes:Seq<Poly>, p:Poly,q:Poly, env:Seq<Option<ExactRat>>)
    requires symbolic_stack_refines(vals,shapes,env),symbolic_poly_refines(p,q,env),
    ensures symbolic_stack_refines(vals.push(p),shapes.push(q),env),
{
    assert forall|i:int| 0<=i<vals.len()+1 implies #[trigger] symbolic_poly_refines(vals.push(p)[i],shapes.push(q)[i],env) by {
        if i<vals.len() { assert(symbolic_poly_refines(vals[i],shapes[i],env)); }
    }
}

proof fn lemma_symbolic_result_pop(vals:Seq<Poly>, shapes:Seq<Poly>, env:Seq<Option<ExactRat>>)
    requires symbolic_stack_refines(vals,shapes,env), vals.len()>0,
    ensures symbolic_stack_refines(vals.drop_last(),shapes.drop_last(),env),
        symbolic_poly_refines(vals.last(),shapes.last(),env),
{
    let i=vals.len() as int-1;
    assert(symbolic_poly_refines(vals[i],shapes[i],env));
    assert forall|k:int| 0<=k<i implies #[trigger] symbolic_poly_refines(vals.drop_last()[k],shapes.drop_last()[k],env) by {
        assert(symbolic_poly_refines(vals[k],shapes[k],env));
    }
}

proof fn lemma_symbolic_var_result(out:Poly, v:VarId, env:Seq<Option<ExactRat>>)
    requires symbolic_layout_wf(env),symbolic_var_node(env,v as int)==Some(out),
    ensures symbolic_poly_refines(out,Poly::Var(v),env),
{
    assert(0<=v<env.len());
    lemma_symbolic_var_value(env,Seq::new(symbolic_count(env),|i:int|0real),v as int);
    assert forall|s:Seq<real>| symbolic_count(env)<=s.len() implies
        #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(out),s)==
            crate::compiler::lra_real_poly_eval(lra_poly_view(Poly::Var(v)),symbolic_assignment(env,s)) by {
        lemma_symbolic_var_value(env,s,v as int);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_symbolic_poly_join(op:PolyCloneOp,a:Poly,b:Poly,p:Poly,q:Poly,out:Poly,env:Seq<Option<ExactRat>>)
    requires symbolic_poly_refines(a,p,env),symbolic_poly_refines(b,q,env),folded_polynomial_ok(a,b,op,out),
    ensures symbolic_poly_refines(out,poly_clone_node(op,p,q),env),
{
    use crate::compiler::lra_real_poly_eval;
    let input=poly_clone_node(op,p,q);
    assert forall|s:Seq<real>| symbolic_count(env)<=s.len() implies
        #[trigger] lra_real_poly_eval(lra_poly_view(input),symbolic_assignment(env,s)).is_some() by {
        assert(lra_real_poly_eval(lra_poly_view(p),symbolic_assignment(env,s)).is_some());
        assert(lra_real_poly_eval(lra_poly_view(q),symbolic_assignment(env,s)).is_some());
        match op { PolyCloneOp::Add=>{}, PolyCloneOp::Sub=>{}, PolyCloneOp::Mul=>{} }
    }
    assert forall|s:Seq<real>| symbolic_count(env)<=s.len() implies
        #[trigger] lra_real_poly_eval(lra_poly_view(out),s)==lra_real_poly_eval(lra_poly_view(input),symbolic_assignment(env,s)) by {
        assert(lra_real_poly_eval(lra_poly_view(p),symbolic_assignment(env,s)).is_some());
        assert(lra_real_poly_eval(lra_poly_view(q),symbolic_assignment(env,s)).is_some());
        assert(lra_real_poly_eval(lra_poly_view(a),s)==lra_real_poly_eval(lra_poly_view(p),symbolic_assignment(env,s)));
        assert(lra_real_poly_eval(lra_poly_view(b),s)==lra_real_poly_eval(lra_poly_view(q),symbolic_assignment(env,s)));
        assert(folded_polynomial_source(a,b,op,s).is_some());
        match op { PolyCloneOp::Add=>{}, PolyCloneOp::Sub=>{}, PolyCloneOp::Mul=>{} }
    }
}

/// Instantiate arithmetic using the compressed symbolic environment while
/// preserving the meaning for all assignments to its symbolic slots.
#[verifier::spinoff_prover]
fn instantiate_symbolic_poly(p:&Poly, env:&[Option<ExactRat>]) -> (out:Option<Poly>)
    requires lra_poly_wf(lra_poly_view(*p)),symbolic_layout_wf(env@),
    ensures out.is_some() ==> symbolic_poly_refines(out.unwrap(),*p,env@),
{
    let mut work:Vec<SymbolicPolyWork> =Vec::new();
    let mut vals:Vec<Poly> =Vec::new();
    let ghost mut shape:Seq<Poly> =Seq::empty();
    let first=SymbolicPolyWork::Visit(p);
    let ghost source=Seq::empty().push(*p);
    proof { lemma_symbolic_poly_enqueue(work@,first,shape); }
    work.push(first);
    while work.len()>0
        invariant
            symbolic_layout_wf(env@),symbolic_stack_refines(vals@,shape,env@),
            symbolic_poly_work_wf(work@),symbolic_poly_pending(work@,shape)==Some(source),
            source==Seq::empty().push(*p),
        decreases symbolic_poly_work_cost(work@),
    {
        let ghost prior=work@;
        let item=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(item));
            lemma_symbolic_poly_enqueue(rest,item,shape);
        }
        let (val,Ghost(origin))=match item {
            SymbolicPolyWork::Visit(q)=>match q {
                Poly::Const(x)=>(Poly::Const(x.clone_rat()),Ghost(*q)),
                Poly::Var(v)=>{
                    let r=resolve_var_poly(env,*v)?;
                    proof { lemma_symbolic_var_result(r,*v,env@); }
                    (r,Ghost(*q))
                },
                Poly::Add(a,b) | Poly::Sub(a,b) | Poly::Mul(a,b)=>{
                    let op=match q {Poly::Add(_,_)=>PolyCloneOp::Add, Poly::Sub(_,_)=>PolyCloneOp::Sub, _=>PolyCloneOp::Mul};
                    let join=SymbolicPolyWork::Join(op);
                    let left=SymbolicPolyWork::Visit(&**a);
                    let right=SymbolicPolyWork::Visit(&**b);
                    proof {
                        let after_join=rest.push(join);
                        let after_right=after_join.push(right);
                        lemma_symbolic_poly_enqueue(rest,join,shape.push(**a).push(**b));
                        lemma_symbolic_poly_enqueue(after_join,right,shape.push(**a));
                        lemma_symbolic_poly_enqueue(after_right,left,shape);
                        assert(shape.push(**a).push(**b).drop_last().drop_last() =~= shape);
                        assert(shape.push(**a).push(**b)[shape.len() as int]==**a);
                        assert(poly_clone_node(op,**a,**b)==*q);
                    }
                    work.push(join);
                    work.push(right);
                    work.push(left);
                    continue;
                },
            },
            SymbolicPolyWork::Join(op)=>{
                let ghost old_vals=vals@;
                let ghost r=shape.last();
                let ghost l=shape[shape.len() as int-2];
                let right=vals.pop().unwrap();
                let left=vals.pop().unwrap();
                proof {
                    lemma_symbolic_result_pop(old_vals,shape,env@);
                    lemma_symbolic_result_pop(old_vals.drop_last(),shape.drop_last(),env@);
                    assert(shape.drop_last().last()==l);
                    shape=shape.drop_last().drop_last();
                }
                let ghost x=left;
                let ghost y=right;
                let out=checked_fold_polynomials(op,left,right);
                proof { lemma_symbolic_poly_join(op,x,y,l,r,out,env@); }
                (out,Ghost(poly_clone_node(op,l,r)))
            },
        };
        proof {
            lemma_symbolic_result_push(vals@,shape,val,origin,env@);
            shape=shape.push(origin);
        }
        vals.push(val);
    }
    assert(shape==source && vals@.len()==1);
    let out=vals.pop().unwrap();
    assert(symbolic_poly_refines(out,*p,env@));
    Some(out)
}
#[verifier::spinoff_prover]
fn instantiate_symbolic_atom(a:&ArithAtom, env:&[Option<ExactRat>]) -> (out:Option<ArithAtom>)
    requires
        lra_poly_wf(lra_poly_view(a.lhs)),lra_poly_wf(lra_poly_view(a.rhs)),symbolic_layout_wf(env@),
    ensures out.is_some() ==> {
        &&& out.unwrap().op==a.op
        &&& symbolic_poly_refines(out.unwrap().lhs,a.lhs,env@)
        &&& symbolic_poly_refines(out.unwrap().rhs,a.rhs,env@)
    },
{
    let lhs=instantiate_symbolic_poly(&a.lhs,env)?;
    let rhs=instantiate_symbolic_poly(&a.rhs,env)?;
    Some(ArithAtom{op:a.op,lhs,rhs})
}

spec fn qf_symbolic_eval(q: QFPolyFormula, s: Seq<real>) -> bool
    decreases q,
{
    use crate::compiler::{lra_real_poly_eval,lra_real_cmp};
    match q {
        QFPolyFormula::Atom(a) => match (lra_real_poly_eval(lra_poly_view(a.lhs),s),lra_real_poly_eval(lra_poly_view(a.rhs),s)) {
            (Some(l),Some(r))=>lra_real_cmp(a.op,l,r),
            _=>false,
        },
        QFPolyFormula::Neg(p)=>!qf_symbolic_eval(*p,s),
        QFPolyFormula::Conj(p,r)=>qf_symbolic_eval(*p,s) && qf_symbolic_eval(*r,s),
        QFPolyFormula::Disj(p,r)=>qf_symbolic_eval(*p,s) || qf_symbolic_eval(*r,s),
    }
}

fn symbolic_constant_formula(value:bool) -> (out:QFPolyFormula)
    ensures
        nra_qf_wf(out),
        forall|symbols:Seq<real>| #[trigger] qf_symbolic_eval(out,symbols)==value,
{
    let lhs=ExactRat::zero();
    let rhs=ExactRat::zero();
    proof {
        assert(lra_rat_value(crate::num::rat_zero())==0real) by (nonlinear_arith);
    }
    let op=if value {CmpOp::Eq}else{CmpOp::Lt};
    QFPolyFormula::Atom(ArithAtom{op,lhs:Poly::Const(lhs),rhs:Poly::Const(rhs)})
}

#[verifier::spinoff_prover]
fn instantiate_symbolic_tp(trace:&IndexedTrace,i:usize,v:VarId,env:&[Option<ExactRat>])
    -> (out:Result<(QFPolyFormula,Option<bool>),NraEvalError>)
    requires trace.wf_spec(),i<trace.ts_spec().len(),symbolic_layout_wf(env@),
    ensures
        out.is_ok() <==> v<env@.len(),
        out.is_ok() ==> nra_qf_wf(out.unwrap().0),
        out.is_ok() ==> forall|s:Seq<real>| symbolic_count(env@)<=s.len() ==>
            #[trigger] qf_symbolic_eval(out.unwrap().0,s) ==
                ((trace.base_idx_spec() as int+i as int) as real==symbolic_assignment(env@,s)[v as int]),
        out.is_ok() && out.unwrap().1.is_some() ==> forall|s:Seq<real>| #[trigger]
            qf_symbolic_eval(out.unwrap().0,s)==out.unwrap().1.unwrap(),
{
    let global=trace.base_idx()+i;
    let tp=ExactRat::from_i128(global as i128);
    proof {
        assert(lra_rat_value(tp.view_rat())==global as real) by (nonlinear_arith)
            requires tp.view_rat()==(global as int,1int);
    }
    match env.get(v) {
        Some(Some(x))=>{
            let value=x.eq_rat(&tp);
            proof { crate::locality::lemma_real_fraction_order(x.view_rat(),tp.view_rat()); }
            let p=symbolic_constant_formula(value);
            Ok((p,Some(value)))
        },
        Some(None)=>{
            let sym=compress_sym_var(env,v).unwrap();
            let p=QFPolyFormula::Atom(ArithAtom{op:CmpOp::Eq,lhs:Poly::Var(sym),rhs:Poly::Const(tp)});
            proof {
                assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger] qf_symbolic_eval(p,s) ==
                    ((trace.base_idx_spec() as int+i as int) as real==symbolic_assignment(env@,s)[v as int]) by {
                    lemma_symbolic_var_value(env@,s,v as int);
                    assert(symbolic_var_node(env@,v as int)==Some(Poly::Var(sym)));
                }
            }
            Ok((p,None))
        },
        None=>Err(NraEvalError::MalformedEnv),
    }
}

spec fn symbolic_qf_batch_wf(items:Seq<QFPolyFormula>) -> bool {
    forall|i:int| 0<=i<items.len() ==> #[trigger] nra_qf_wf(items[i])
}

spec fn symbolic_bool_join(conj:bool,l:bool,r:bool) -> bool {
    if conj {l && r} else {l || r}
}

spec fn symbolic_qf_batch(items:Seq<QFPolyFormula>,conj:bool,symbols:Seq<real>) -> bool
    decreases items.len(),
{
    if items.len()==0 {conj}
    else {symbolic_bool_join(conj,
        symbolic_qf_batch(items.drop_last(),conj,symbols),
        qf_symbolic_eval(items.last(),symbols))}
}

proof fn lemma_symbolic_batch_push(items:Seq<QFPolyFormula>,p:QFPolyFormula,conj:bool,s:Seq<real>)
    ensures
        symbolic_qf_batch(items.push(p),conj,s)==symbolic_bool_join(conj,symbolic_qf_batch(items,conj,s),qf_symbolic_eval(p,s)),
        symbolic_qf_batch_wf(items.push(p))==(symbolic_qf_batch_wf(items) && nra_qf_wf(p)),
{
    assert(items.push(p).drop_last() =~= items);
    assert(items.push(p).last()==p);
    if symbolic_qf_batch_wf(items.push(p)) {
        assert(nra_qf_wf(items.push(p)[items.len() as int]));
        assert forall|i:int| 0<=i<items.len() implies #[trigger] nra_qf_wf(items[i]) by {
            assert(items[i]==items.push(p)[i]);
        }
    }
    if symbolic_qf_batch_wf(items) && nra_qf_wf(p) {
        assert forall|i:int| 0<=i<items.len()+1 implies #[trigger] nra_qf_wf(items.push(p)[i]) by {
            if i<items.len() {assert(items[i]==items.push(p)[i]);}
        }
    }
}

proof fn lemma_symbolic_batch_pop_wf(items:Seq<QFPolyFormula>)
    requires symbolic_qf_batch_wf(items),items.len()>0,
    ensures symbolic_qf_batch_wf(items.drop_last()),nra_qf_wf(items.last()),
{
    assert(nra_qf_wf(items[items.len() as int-1]));
    assert forall|i:int| 0<=i<items.len()-1 implies #[trigger] nra_qf_wf(items.drop_last()[i]) by {
        assert(items.drop_last()[i]==items[i]);
    }
}

fn symbolic_boolean_pair(left:QFPolyFormula,right:QFPolyFormula,conj:bool) -> (p:QFPolyFormula)
    requires nra_qf_wf(left),nra_qf_wf(right),
    ensures nra_qf_wf(p), forall|s:Seq<real>| #[trigger] qf_symbolic_eval(p,s)==
        symbolic_bool_join(conj,qf_symbolic_eval(left,s),qf_symbolic_eval(right,s)),
{
    if conj {QFPolyFormula::Conj(Box::new(left),Box::new(right))}
    else {QFPolyFormula::Disj(Box::new(left),Box::new(right))}
}

#[verifier::spinoff_prover]
fn symbolic_reduce_round(initial:Vec<QFPolyFormula>,conj:bool,Ghost(source):Ghost<Seq<QFPolyFormula>>) -> (out:Vec<QFPolyFormula>)
    requires symbolic_qf_batch_wf(initial@),initial@ =~= source,source.len()>=2,
    ensures
        symbolic_qf_batch_wf(out@),1<=out@.len()<source.len(),
        forall|s:Seq<real>| #[trigger] symbolic_qf_batch(out@,conj,s)==symbolic_qf_batch(source,conj,s),
{
    let mut pending=initial;
    let mut values=Vec::new();
    while pending.len()>0
        invariant
            source.len()>=2,
            symbolic_qf_batch_wf(pending@),symbolic_qf_batch_wf(values@),
            2*values@.len()+pending@.len()==source.len(),
            forall|s:Seq<real>| #[trigger] symbolic_qf_batch(source,conj,s)==
                symbolic_bool_join(conj,symbolic_qf_batch(values@,conj,s),symbolic_qf_batch(pending@,conj,s)),
        decreases pending@.len(),
    {
        let ghost prior=pending@;
        let ghost processed=values@;
        let r=pending.pop().unwrap();
        proof { lemma_symbolic_batch_pop_wf(prior); }
        if pending.len()==0 {
            assert(prior.len()==1 && prior.last()==r);
            assert(prior.drop_last().len()==0);
            values.push(r);
            proof {
                assert(1<=values@.len()<source.len());
                assert(values@ =~= processed.push(r));
                assert forall|s:Seq<real>| #[trigger] symbolic_qf_batch(values@,conj,s)==symbolic_qf_batch(source,conj,s) by {
                    lemma_symbolic_batch_push(processed,r,conj,s);
                    assert(symbolic_qf_batch(prior.drop_last(),conj,s)==conj);
                    assert(symbolic_qf_batch(prior,conj,s)==qf_symbolic_eval(r,s));
                    assert(symbolic_qf_batch(source,conj,s)==symbolic_bool_join(conj,symbolic_qf_batch(processed,conj,s),symbolic_qf_batch(prior,conj,s)));
                }
                lemma_symbolic_batch_push(processed,r,conj,Seq::empty());
            }
            return values;
        }
        let ghost before_left=pending@;
        let l=pending.pop().unwrap();
        proof { lemma_symbolic_batch_pop_wf(before_left); }
        let ghost left=l;
        let ghost right=r;
        let p=symbolic_boolean_pair(l,r,conj);
        values.push(p);
        proof {
            lemma_symbolic_batch_push(processed,p,conj,Seq::empty());
            assert forall|s:Seq<real>| #[trigger] symbolic_qf_batch(source,conj,s)==
                symbolic_bool_join(conj,symbolic_qf_batch(values@,conj,s),symbolic_qf_batch(pending@,conj,s)) by {
                lemma_symbolic_batch_push(processed,p,conj,s);
                assert(symbolic_qf_batch(prior,conj,s)==
                    symbolic_bool_join(conj,symbolic_qf_batch(before_left,conj,s),qf_symbolic_eval(right,s)));
                assert(symbolic_qf_batch(before_left,conj,s)==
                    symbolic_bool_join(conj,symbolic_qf_batch(pending@,conj,s),qf_symbolic_eval(left,s)));
            }
        }
    }
    assert forall|s:Seq<real>| #[trigger] symbolic_qf_batch(values@,conj,s)==symbolic_qf_batch(source,conj,s) by {
        assert(symbolic_qf_batch(source,conj,s)==
            symbolic_bool_join(conj,symbolic_qf_batch(values@,conj,s),symbolic_qf_batch(pending@,conj,s)));
    }
    values
}

/// Build a balanced Boolean tree without re-evaluating the atom constants.
#[verifier::spinoff_prover]
fn assemble_symbolic_qf(initial:Vec<QFPolyFormula>,conj:bool) -> (out:QFPolyFormula)
    requires symbolic_qf_batch_wf(initial@),
    ensures nra_qf_wf(out),
        forall|s:Seq<real>| #[trigger] qf_symbolic_eval(out,s)==symbolic_qf_batch(initial@,conj,s),
{
    let ghost source=initial@;
    let mut items=initial;
    if items.len()==0 { return symbolic_constant_formula(conj); }
    while items.len()>1
        invariant symbolic_qf_batch_wf(items@),items@.len()>0,
            forall|s:Seq<real>| #[trigger] symbolic_qf_batch(items@,conj,s)==symbolic_qf_batch(source,conj,s),
        decreases items@.len(),
    {
        let ghost prior=items@;
        items=symbolic_reduce_round(items,conj,Ghost(prior));
    }
    let ghost ready=items@;
    assert(ready.len()==1);
    let p=items.pop().unwrap();
    proof {
        assert(ready.last()==p && ready.drop_last().len()==0);
        lemma_symbolic_batch_pop_wf(ready);
        assert forall|s:Seq<real>| #[trigger] qf_symbolic_eval(p,s)==symbolic_qf_batch(source,conj,s) by {
            assert(symbolic_qf_batch(ready.drop_last(),conj,s)==conj);
            assert(symbolic_qf_batch(ready,conj,s)==qf_symbolic_eval(p,s));
            assert(symbolic_qf_batch(ready,conj,s)==symbolic_qf_batch(source,conj,s));
        }
    }
    p
}

spec fn all_symbolic_args_bound(args:Seq<VarId>,env:Seq<Option<ExactRat>>) -> bool {
    forall|i:int| 0<=i<args.len() ==> #[trigger] args[i]<env.len()
}

spec fn symbolic_tuple_prefix(args:Seq<VarId>, row:Seq<ExactRat>, env:Seq<Option<ExactRat>>, end:int, s:Seq<real>) -> bool {
    forall|j:int| 0<=j<end ==> lra_rat_value((#[trigger] row[j]).view_rat()) ==
        symbolic_assignment(env,s)[args[j] as int]
}

spec fn symbolic_tuple_matches(args:Seq<VarId>, row:Seq<ExactRat>, env:Seq<Option<ExactRat>>, s:Seq<real>) -> bool {
    row.len()==args.len() && symbolic_tuple_prefix(args,row,env,args.len() as int,s)
}

proof fn lemma_symbolic_tuple_step(
    args:Seq<VarId>, row:Seq<ExactRat>, env:Seq<Option<ExactRat>>, j:int,s:Seq<real>,
)
    requires 0<=j<args.len()==row.len(),
    ensures symbolic_tuple_prefix(args,row,env,j+1,s) ==
        (symbolic_tuple_prefix(args,row,env,j,s)
            && lra_rat_value(row[j].view_rat())==symbolic_assignment(env,s)[args[j] as int]),
{
    if symbolic_tuple_prefix(args,row,env,j,s) && lra_rat_value(row[j].view_rat())==symbolic_assignment(env,s)[args[j] as int] {
        assert forall|k:int| 0<=k<j+1 implies lra_rat_value((#[trigger] row[k]).view_rat()) ==
            symbolic_assignment(env,s)[args[k] as int] by {
            if k<j { assert(lra_rat_value(row[k].view_rat())==symbolic_assignment(env,s)[args[k] as int]); }
        }
    }
}

#[verifier::spinoff_prover]
fn instantiate_symbolic_row(
    args:&[VarId],row:&[ExactRat],env:&[Option<ExactRat>],
) -> (out:Option<Vec<QFPolyFormula>>)
    requires args@.len()==row@.len(), all_symbolic_args_bound(args@,env@),
        symbolic_layout_wf(env@),env_rat_wf(row@),
    ensures out.is_some() ==> symbolic_qf_batch_wf(out.unwrap()@),
        forall|s:Seq<real>| symbolic_count(env@)<=s.len() ==> #[trigger] symbolic_tuple_matches(args@,row@,env@,s)
            == match out { Some(terms)=>symbolic_qf_batch(terms@,true,s), None=>false },
{
    let mut clauses=Vec::new();
    let mut j=0;
    while j<args.len()
        invariant
            j<=args@.len()==row@.len(),all_symbolic_args_bound(args@,env@),
            symbolic_layout_wf(env@),env_rat_wf(row@),symbolic_qf_batch_wf(clauses@),
            forall|s:Seq<real>| symbolic_count(env@)<=s.len() ==> #[trigger]
                symbolic_qf_batch(clauses@,true,s)==symbolic_tuple_prefix(args@,row@,env@,j as int,s),
        decreases args@.len()-j,
    {
        let v=args[j];
        let value=&row[j];
        let ghost prior=clauses@;
        match &env[v] {
            Some(bound)=>{
                let equal=bound.eq_rat(value);
                proof { crate::locality::lemma_real_fraction_order(bound.view_rat(),value.view_rat()); }
                if !equal {
                    proof {
                        assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies
                            !#[trigger] symbolic_tuple_matches(args@,row@,env@,s) by {
                            assert(symbolic_assignment(env@,s)[v as int]==lra_rat_value(bound.view_rat()));
                            assert(lra_rat_value(row@[j as int].view_rat()) != symbolic_assignment(env@,s)[args@[j as int] as int]);
                        }
                    }
                    return None;
                }
                proof {
                    assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                        symbolic_qf_batch(clauses@,true,s)==symbolic_tuple_prefix(args@,row@,env@,j as int+1,s) by {
                        lemma_symbolic_tuple_step(args@,row@,env@,j as int,s);
                        assert(symbolic_assignment(env@,s)[v as int]==lra_rat_value(bound.view_rat()));
                    }
                }
            },
            None=>{
                let sym=compress_sym_var(env,v).unwrap();
                let p=QFPolyFormula::Atom(ArithAtom{op:CmpOp::Eq,lhs:Poly::Var(sym),rhs:Poly::Const(value.clone_rat())});
                let ghost val=p;
                clauses.push(p);
                proof {
                    lemma_symbolic_batch_push(prior,val,true,Seq::empty());
                    assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                        symbolic_qf_batch(clauses@,true,s)==symbolic_tuple_prefix(args@,row@,env@,j as int+1,s) by {
                        lemma_symbolic_tuple_step(args@,row@,env@,j as int,s);
                        lemma_symbolic_var_value(env@,s,v as int);
                        assert(symbolic_var_node(env@,v as int)==Some(Poly::Var(sym)));
                        assert(qf_symbolic_eval(val,s)==
                            (lra_rat_value(value.view_rat())==symbolic_assignment(env@,s)[v as int]));
                        lemma_symbolic_batch_push(prior,val,true,s);
                    }
                }
            },
        }
        j+=1;
    }
    proof {
        assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
            symbolic_tuple_matches(args@,row@,env@,s)==symbolic_qf_batch(clauses@,true,s) by {
            assert(symbolic_qf_batch(clauses@,true,s)==symbolic_tuple_prefix(args@,row@,env@,j as int,s));
        }
    }
    Some(clauses)
}

spec fn symbolic_rows_prefix(
    args:Seq<VarId>,rows:Seq<Vec<ExactRat>>,env:Seq<Option<ExactRat>>,end:int,s:Seq<real>,
) -> bool {
    exists|j:int| 0<=j<end && #[trigger] symbolic_tuple_matches(args,rows[j]@,env,s)
}

proof fn lemma_symbolic_rows_step(
    args:Seq<VarId>,rows:Seq<Vec<ExactRat>>,env:Seq<Option<ExactRat>>,j:int,s:Seq<real>,
)
    requires 0<=j<rows.len(),
    ensures symbolic_rows_prefix(args,rows,env,j+1,s) ==
        (symbolic_rows_prefix(args,rows,env,j,s) || symbolic_tuple_matches(args,rows[j]@,env,s)),
{
    if symbolic_rows_prefix(args,rows,env,j+1,s) {
        let k=choose|k:int| 0<=k<j+1 && #[trigger] symbolic_tuple_matches(args,rows[k]@,env,s);
        if k<j { assert(symbolic_rows_prefix(args,rows,env,j,s)); }
    }
    if symbolic_rows_prefix(args,rows,env,j,s) {
        let k=choose|k:int| 0<=k<j && #[trigger] symbolic_tuple_matches(args,rows[k]@,env,s);
        assert(symbolic_rows_prefix(args,rows,env,j+1,s));
    }
}

#[verifier::spinoff_prover]
fn symbolic_args_bound(args:&[VarId],env:&[Option<ExactRat>]) -> (ok:bool)
    ensures ok==all_symbolic_args_bound(args@,env@),
{
    let mut k=0;
    while k<args.len()
        invariant k<=args@.len(),forall|j:int| 0<=j<k ==> #[trigger] args@[j]<env@.len(),
        decreases args@.len()-k,
    {
        if args[k]>=env.len() {return false;}
        k+=1;
    }
    true
}

spec fn snapshot_symbolic_rel(
    snap:crate::trace::Snapshot,name:Seq<char>,args:Seq<VarId>,env:Seq<Option<ExactRat>>,s:Seq<real>,
) -> bool {
    crate::trace::snapshot_holds_spec(snap,name,
        Seq::new(args.len(),|i:int| symbolic_assignment(env,s)[args[i] as int]))
}

spec fn symbolic_snapshot_rows(
    snap:crate::trace::Snapshot,name:Seq<char>,rows:Seq<Vec<ExactRat>>,
) -> bool {
    if exists|i:int| 0<=i<snap.relations_spec().len() && (#[trigger] snap.relations_spec()[i]).0@==name {
        exists|i:int| 0<=i<snap.relations_spec().len() && (#[trigger] snap.relations_spec()[i]).0@==name
            && (forall|j:int| 0<=j<i ==> (#[trigger] snap.relations_spec()[j]).0@!=name)
            && rows==snap.relations_spec()[i].1@
    } else {rows.len()==0}
}

#[verifier::spinoff_prover]
proof fn lemma_symbolic_snapshot_rows(
    snap:crate::trace::Snapshot,name:Seq<char>,rows:Seq<Vec<ExactRat>>,
    args:Seq<VarId>,env:Seq<Option<ExactRat>>,s:Seq<real>,
)
    requires symbolic_snapshot_rows(snap,name,rows),crate::trace::snapshot_wf_spec(snap),
    ensures snapshot_symbolic_rel(snap,name,args,env,s)==symbolic_rows_prefix(args,rows,env,rows.len() as int,s),
{
    let rels=snap.relations_spec();
    let asg=Seq::new(args.len(),|k:int| symbolic_assignment(env,s)[args[k] as int]);
    if exists|i:int| 0<=i<rels.len() && (#[trigger] rels[i]).0@==name {
        let first=choose|i:int| 0<=i<rels.len() && (#[trigger] rels[i]).0@==name
            && (forall|k:int| 0<=k<i ==> (#[trigger] rels[k]).0@!=name) && rows==rels[i].1@;
        if snapshot_symbolic_rel(snap,name,args,env,s) {
            let (i,j)=choose|i:int,j:int| 0<=i<rels.len() && 0<=j<rels[i].1@.len()
                && rels[i].0@==name && (forall|k:int| 0<=k<i ==> (#[trigger] rels[k]).0@!=name)
                && (#[trigger] rels[i].1@[j]@).len()==asg.len()
                && (forall|k:int| 0<=k<asg.len() ==> {
                    let v=#[trigger] rels[i].1@[j]@[k];
                    v.wf() && lra_rat_value(v.view_rat())==asg[k]
                });
            assert(i==first);
            assert forall|k:int| 0<=k<args.len() implies lra_rat_value((#[trigger] rows[j]@[k]).view_rat()) ==
                symbolic_assignment(env,s)[args[k] as int] by { assert(rows[j]==rels[i].1@[j]); }
            assert(symbolic_tuple_matches(args,rows[j]@,env,s));
        }
        if symbolic_rows_prefix(args,rows,env,rows.len() as int,s) {
            let j=choose|j:int| 0<=j<rows.len() && #[trigger] symbolic_tuple_matches(args,rows[j]@,env,s);
            assert(rels[first].1@[j]==rows[j]);
            assert forall|k:int| 0<=k<args.len() implies (#[trigger] rels[first].1@[j]@[k]).wf() &&
                lra_rat_value(rels[first].1@[j]@[k].view_rat())==asg[k] by {
                assert(rows[j]@[k]==rels[first].1@[j]@[k]);
            }
            assert(crate::trace::snapshot_holds_spec(snap,name,asg));
        }
    } else {
        assert(rows.len()==0);
        assert(!snapshot_symbolic_rel(snap,name,args,env,s));
    }
}

#[verifier::spinoff_prover]
fn instantiate_symbolic_relation(
    trace:&IndexedTrace,i:usize,name:&str,args:&[VarId],env:&[Option<ExactRat>],
) -> (out:Result<(QFPolyFormula,Option<bool>),NraEvalError>)
    requires trace.wf_spec(),i<trace.ts_spec().len(),symbolic_layout_wf(env@),
    ensures out.is_ok()==all_symbolic_args_bound(args@,env@),
        out.is_ok() ==> nra_qf_wf(out.unwrap().0),
        out.is_ok() ==> forall|s:Seq<real>| symbolic_count(env@)<=s.len() ==>
            #[trigger] qf_symbolic_eval(out.unwrap().0,s) ==
                snapshot_symbolic_rel(trace.snapshots_spec()[i as int],name@,args@,env@,s),
        out.is_ok() && out.unwrap().1.is_some() ==> forall|s:Seq<real>| #[trigger]
            qf_symbolic_eval(out.unwrap().0,s)==out.unwrap().1.unwrap(),
{
    if !symbolic_args_bound(args,env) { return Err(NraEvalError::MalformedEnv); }
    let snapshot=&trace.snapshots()[i];
    let rows=snapshot.tuples_for(name);
    let ghost snap=*snapshot;
    assert(snap==trace.snapshots_spec()[i as int]);
    proof {
        assert(crate::trace::snapshot_wf_spec(snap));
        assert(symbolic_snapshot_rows(snap,name@,rows@));
        assert forall|j:int| 0<=j<rows@.len() implies env_rat_wf((#[trigger] rows@[j])@) by {
            let at=choose|at:int| 0<=at<snap.relations_spec().len() &&
                (#[trigger] snap.relations_spec()[at]).0@==name@ && rows@==snap.relations_spec()[at].1@;
            assert forall|k:int| 0<=k<rows@[j]@.len() implies (#[trigger] rows@[j]@[k]).wf() by {
                assert(rows@[j]==snap.relations_spec()[at].1@[j]);
            }
        }
        assert forall|s:Seq<real>| #[trigger] snapshot_symbolic_rel(snap,name@,args@,env@,s) ==
            symbolic_rows_prefix(args@,rows@,env@,rows@.len() as int,s) by {
            lemma_symbolic_snapshot_rows(snap,name@,rows@,args@,env@,s);
        }
    }

    let mut clauses=Vec::new();
    let mut j=0;
    while j<rows.len()
        invariant
            snap==trace.snapshots_spec()[i as int],
            j<=rows@.len(), symbolic_qf_batch_wf(clauses@),
            all_symbolic_args_bound(args@,env@),symbolic_layout_wf(env@),
            forall|k:int| 0<=k<rows@.len() ==> env_rat_wf((#[trigger] rows@[k])@),
            forall|s:Seq<real>| #[trigger] snapshot_symbolic_rel(snap,name@,args@,env@,s) ==
                symbolic_rows_prefix(args@,rows@,env@,rows@.len() as int,s),
            forall|s:Seq<real>| symbolic_count(env@)<=s.len() ==> #[trigger]
                symbolic_qf_batch(clauses@,false,s)==symbolic_rows_prefix(args@,rows@,env@,j as int,s),
        decreases rows@.len()-j,
    {
        let row=rows[j].as_slice();
        let ghost prior=clauses@;
        if row.len()==args.len() {
            if let Some(terms)=instantiate_symbolic_row(args,row,env) {
                let ghost row_terms=terms@;
                if terms.len()==0 {
                    let p=symbolic_constant_formula(true);
                    proof {
                        assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                            snapshot_symbolic_rel(snap,name@,args@,env@,s) by {
                            assert(symbolic_tuple_matches(args@,rows@[j as int]@,env@,s));
                            assert(symbolic_rows_prefix(args@,rows@,env@,rows@.len() as int,s));
                        }
                    }
                    proof {
                        assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                            qf_symbolic_eval(p,s)==snapshot_symbolic_rel(trace.snapshots_spec()[i as int],name@,args@,env@,s) by {
                            assert(qf_symbolic_eval(p,s));
                            assert(snapshot_symbolic_rel(snap,name@,args@,env@,s));
                        }
                    }
                    return Ok((p,Some(true)));
                }
                let clause=assemble_symbolic_qf(terms,true);
                clauses.push(clause);
                proof {
                    lemma_symbolic_batch_push(prior,clause,false,Seq::empty());
                    assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                        symbolic_qf_batch(clauses@,false,s)==symbolic_rows_prefix(args@,rows@,env@,j as int+1,s) by {
                        lemma_symbolic_rows_step(args@,rows@,env@,j as int,s);
                        lemma_symbolic_batch_push(prior,clause,false,s);
                        assert(qf_symbolic_eval(clause,s)==symbolic_qf_batch(row_terms,true,s));
                    }
                }
            } else {
                proof {
                    assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                        symbolic_qf_batch(clauses@,false,s)==symbolic_rows_prefix(args@,rows@,env@,j as int+1,s) by {
                        lemma_symbolic_rows_step(args@,rows@,env@,j as int,s);
                    }
                }
            }
        } else {
            proof {
                assert forall|s:Seq<real>| symbolic_count(env@)<=s.len() implies #[trigger]
                    symbolic_qf_batch(clauses@,false,s)==symbolic_rows_prefix(args@,rows@,env@,j as int+1,s) by {
                    lemma_symbolic_rows_step(args@,rows@,env@,j as int,s);
                }
            }
        }
        j+=1;
    }
    let constant=if clauses.len()==0 {Some(false)} else {None};
    let p=assemble_symbolic_qf(clauses,false);
    Ok((p,constant))
}


spec fn qf_symbols_cover(q:QFPolyFormula, s:Seq<real>) -> bool
    decreases q,
{
    use crate::compiler::lra_real_poly_eval;
    match q {
        QFPolyFormula::Atom(a)=>lra_real_poly_eval(lra_poly_view(a.lhs),s).is_some()
            && lra_real_poly_eval(lra_poly_view(a.rhs),s).is_some(),
        QFPolyFormula::Neg(p)=>qf_symbols_cover(*p,s),
        QFPolyFormula::Conj(p,q)|QFPolyFormula::Disj(p,q)=>qf_symbols_cover(*p,s) && qf_symbols_cover(*q,s),
    }
}

spec fn arith_difference_model(a:ArithAtom, d:Poly) -> bool {
    &&& lra_poly_wf(lra_poly_view(d))
    &&& forall|s:Seq<real>| qf_symbols_cover(QFPolyFormula::Atom(a),s) ==>
        #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(d),s) ==
            match (crate::compiler::lra_real_poly_eval(lra_poly_view(a.lhs),s),
                crate::compiler::lra_real_poly_eval(lra_poly_view(a.rhs),s)) {
                (Some(l),Some(r))=>Some(l-r),
                _=>None,
            }
}

spec fn one_variable_refines(out:BoolNRA,source:QFPolyFormula) -> bool {
    &&& crate::nra_rqc::bool_nra_wf_spec(out)
    &&& forall|z:real| qf_symbols_cover(source,Seq::empty().push(z)) ==>
        #[trigger] crate::nra_rqc::bool_nra_eval_spec(out,z)==qf_symbolic_eval(source,Seq::empty().push(z))
}

spec fn nra_diff_is_valid<F:Fn(&ArithAtom)->Poly>(f:&F) -> bool {
    &&& forall|a:&ArithAtom| nra_qf_wf(QFPolyFormula::Atom(*a)) ==> #[trigger] f.requires((a,))
    &&& forall|a:&ArithAtom,d:Poly| nra_qf_wf(QFPolyFormula::Atom(*a)) && #[trigger] f.ensures((a,),d) ==>
        arith_difference_model(*a,d)
}

#[verifier::spinoff_prover]
fn checked_onevar_atom<F:Fn(&ArithAtom)->Poly>(a:&ArithAtom,f:&F) -> (out:Option<BoolNRA>)
    requires nra_qf_wf(QFPolyFormula::Atom(*a)),nra_diff_is_valid(f),
    ensures out.is_some() ==> one_variable_refines(out.unwrap(),QFPolyFormula::Atom(*a)),
{
    let d=f(a);
    assert(f.ensures((a,),d));
    let p=crate::nra_rqc::checked_univariate(&d)?;
    let atom=BoolNRA::Atom{poly:p,op:a.op};
    proof {
        use crate::nra_rqc::{bool_nra_eval_spec,nra_eval_poly_spec,cmp_holds_sign_spec};
        use crate::compiler::{lra_real_cmp,lra_real_poly_eval};
        assert forall|z:real| qf_symbols_cover(QFPolyFormula::Atom(*a),Seq::empty().push(z)) implies
            #[trigger] bool_nra_eval_spec(atom,z)==qf_symbolic_eval(QFPolyFormula::Atom(*a),Seq::empty().push(z)) by {
            let s=Seq::empty().push(z);
            let l=lra_real_poly_eval(lra_poly_view(a.lhs),s).unwrap();
            let r=lra_real_poly_eval(lra_poly_view(a.rhs),s).unwrap();
            let v=nra_eval_poly_spec(p.coeffs@,z);
            assert(lra_real_poly_eval(lra_poly_view(d),s)==Some(v));
            assert(lra_real_poly_eval(lra_poly_view(d),s)==Some(l-r));
            assert(v==l-r);
            let sign=if v<0real {Sign3::Neg} else if v==0real {Sign3::Zero} else {Sign3::Pos};
            match a.op {
                CmpOp::Eq=>{},CmpOp::Ne=>{},CmpOp::Lt=>{},CmpOp::Le=>{},CmpOp::Gt=>{},CmpOp::Ge=>{},
            }
            assert(cmp_holds_sign_spec(a.op,sign)==lra_real_cmp(a.op,l,r));
        }
    }
    Some(atom)
}

#[derive(Clone,Copy)]
enum OneVarCompileOp<'a> {
    Enter(&'a QFPolyFormula),
    Neg,
    Merge(bool),
}

spec fn onevar_link(conj:bool,p:QFPolyFormula,q:QFPolyFormula) -> QFPolyFormula {
    if conj { QFPolyFormula::Conj(Box::new(p),Box::new(q)) }
    else { QFPolyFormula::Disj(Box::new(p),Box::new(q)) }
}

spec fn onevar_pending(work:Seq<OneVarCompileOp>,values:Seq<QFPolyFormula>) -> Option<Seq<QFPolyFormula>>
    decreases work.len(),
{
    if work.len()==0 {Some(values)}
    else {
        let rest=work.drop_last();
        match work.last() {
            OneVarCompileOp::Enter(q)=>onevar_pending(rest,values.push(*q)),
            OneVarCompileOp::Neg=>if values.len()==0 {None}
                else {onevar_pending(rest,values.drop_last().push(QFPolyFormula::Neg(Box::new(values.last()))))},
            OneVarCompileOp::Merge(conj)=>if values.len()<2 {None}
                else {onevar_pending(rest,values.drop_last().drop_last().push(
                    onevar_link(conj,values[values.len() as int-2],values.last())))},
        }
    }
}

spec fn onevar_work_wf(work:Seq<OneVarCompileOp>) -> bool
    decreases work.len(),
{
    work.len()==0 || (match work.last() {
        OneVarCompileOp::Enter(q)=>nra_qf_wf(*q),_=>true,
    } && onevar_work_wf(work.drop_last()))
}

spec fn onevar_work_size(work:Seq<OneVarCompileOp>) -> nat
    decreases work.len(),
{
    if work.len()==0 {0}
    else {onevar_work_size(work.drop_last())+match work.last() {
        OneVarCompileOp::Enter(q)=>2*nra_qf_wf_size(*q),
        _=>1,
    }}
}

proof fn lemma_onevar_work_push(work:Seq<OneVarCompileOp>,item:OneVarCompileOp,values:Seq<QFPolyFormula>)
    ensures
        onevar_work_wf(work.push(item))==(onevar_work_wf(work) && match item {
            OneVarCompileOp::Enter(q)=>nra_qf_wf(*q), _=>true,
        }),
        onevar_work_size(work.push(item))==onevar_work_size(work)+match item {
            OneVarCompileOp::Enter(q)=>2*nra_qf_wf_size(*q),_=>1,
        },
        onevar_pending(work.push(item),values)==match item {
            OneVarCompileOp::Enter(q)=>onevar_pending(work,values.push(*q)),
            OneVarCompileOp::Neg=>if values.len()==0 {None}
                else {onevar_pending(work,values.drop_last().push(QFPolyFormula::Neg(Box::new(values.last()))))},
            OneVarCompileOp::Merge(c)=>if values.len()<2 {None}
                else {onevar_pending(work,values.drop_last().drop_last().push(
                    onevar_link(c,values[values.len() as int-2],values.last())))},
        },
{
    assert(work.push(item).drop_last() =~= work);
    assert(work.push(item).last()==item);
}

spec fn onevar_result_refines(physical:Seq<BoolNRA>,ghost_vals:Seq<QFPolyFormula>) -> bool {
    &&& physical.len()==ghost_vals.len()
    &&& forall|i:int| 0<=i<physical.len() ==> #[trigger] one_variable_refines(physical[i],ghost_vals[i])
}

proof fn lemma_onevar_result_push(vals:Seq<BoolNRA>,models:Seq<QFPolyFormula>,q:BoolNRA,p:QFPolyFormula)
    requires onevar_result_refines(vals,models),one_variable_refines(q,p),
    ensures onevar_result_refines(vals.push(q),models.push(p)),
{
    assert forall|i:int| 0<=i<vals.len()+1 implies #[trigger] one_variable_refines(vals.push(q)[i],models.push(p)[i]) by {
        if i<vals.len() {assert(one_variable_refines(vals[i],models[i]));}
    }
}

proof fn lemma_onevar_result_pop(vals:Seq<BoolNRA>,models:Seq<QFPolyFormula>)
    requires onevar_result_refines(vals,models),vals.len()>0,
    ensures onevar_result_refines(vals.drop_last(),models.drop_last()),
        one_variable_refines(vals.last(),models.last()),
{
    let i=vals.len() as int-1;
    assert(one_variable_refines(vals[i],models[i]));
    assert forall|j:int| 0<=j<i implies #[trigger] one_variable_refines(vals.drop_last()[j],models.drop_last()[j]) by {
        assert(one_variable_refines(vals[j],models[j]));
    }
}

proof fn lemma_onevar_neg(out:BoolNRA,p:QFPolyFormula)
    requires one_variable_refines(out,p),
    ensures one_variable_refines(BoolNRA::Neg(Box::new(out)),QFPolyFormula::Neg(Box::new(p))),
{
    assert forall|z:real| qf_symbols_cover(QFPolyFormula::Neg(Box::new(p)),Seq::empty().push(z)) implies
        #[trigger] crate::nra_rqc::bool_nra_eval_spec(BoolNRA::Neg(Box::new(out)),z)
            == qf_symbolic_eval(QFPolyFormula::Neg(Box::new(p)),Seq::empty().push(z)) by {
        assert(crate::nra_rqc::bool_nra_eval_spec(out,z)==qf_symbolic_eval(p,Seq::empty().push(z)));
    }
}

proof fn lemma_onevar_merge(left:BoolNRA,right:BoolNRA,p:QFPolyFormula,q:QFPolyFormula,c:bool)
    requires one_variable_refines(left,p),one_variable_refines(right,q),
    ensures one_variable_refines(
        if c {BoolNRA::Conj(Box::new(left),Box::new(right))}
        else {BoolNRA::Disj(Box::new(left),Box::new(right))},onevar_link(c,p,q)),
{
    let out=if c {BoolNRA::Conj(Box::new(left),Box::new(right))}
        else {BoolNRA::Disj(Box::new(left),Box::new(right))};
    assert forall|z:real| qf_symbols_cover(onevar_link(c,p,q),Seq::empty().push(z)) implies
        #[trigger] crate::nra_rqc::bool_nra_eval_spec(out,z)==qf_symbolic_eval(onevar_link(c,p,q),Seq::empty().push(z)) by {
        assert(crate::nra_rqc::bool_nra_eval_spec(left,z)==qf_symbolic_eval(p,Seq::empty().push(z)));
        assert(crate::nra_rqc::bool_nra_eval_spec(right,z)==qf_symbolic_eval(q,Seq::empty().push(z)));
    }
}

#[verifier::spinoff_prover]
fn checked_qf_to_onevar<F:Fn(&ArithAtom)->Poly>(q:&QFPolyFormula,difference:F) -> (out:Option<BoolNRA>)
    requires nra_qf_wf(*q),nra_diff_is_valid(&difference),
    ensures out.is_some() ==> one_variable_refines(out.unwrap(),*q),
{
    let mut work:Vec<OneVarCompileOp> = Vec::new();
    let mut values:Vec<BoolNRA> = Vec::new();
    let ghost mut models:Seq<QFPolyFormula> = Seq::empty();
    let ghost source = Seq::empty().push(*q);
    let enter=OneVarCompileOp::Enter(q);
    proof { lemma_onevar_work_push(work@,enter,models); }
    work.push(enter);
    while work.len()>0
        invariant
            onevar_work_wf(work@),onevar_result_refines(values@,models),
            onevar_pending(work@,models)==Some(source),source==Seq::empty().push(*q),
            nra_diff_is_valid(&difference),
        decreases onevar_work_size(work@),
    {
        let ghost prior=work@;
        let item=work.pop().unwrap();
        let ghost rest=work@;
        proof {
            assert(prior =~= rest.push(item));
            lemma_onevar_work_push(rest,item,models);
        }
        let (doc,Ghost(model))=match item {
            OneVarCompileOp::Enter(node)=>match node {
                QFPolyFormula::Atom(a)=>(checked_onevar_atom(a,&difference)?,Ghost(*node)),
                QFPolyFormula::Neg(p)=>{
                    let end=OneVarCompileOp::Neg;
                    let begin=OneVarCompileOp::Enter(&**p);
                    proof {
                        lemma_onevar_work_push(rest,end,models.push(**p));
                        lemma_onevar_work_push(rest.push(end),begin,models);
                        assert(models.push(**p).drop_last() =~= models);
                    }
                    work.push(end);
                    work.push(begin);
                    continue;
                },
                QFPolyFormula::Conj(p,q)|QFPolyFormula::Disj(p,q)=>{
                    let conj=matches!(node,QFPolyFormula::Conj(_,_));
                    let end=OneVarCompileOp::Merge(conj);
                    let left=OneVarCompileOp::Enter(&**p);
                    let right=OneVarCompileOp::Enter(&**q);
                    proof {
                        lemma_onevar_work_push(rest,end,models.push(**p).push(**q));
                        lemma_onevar_work_push(rest.push(end),right,models.push(**p));
                        lemma_onevar_work_push(rest.push(end).push(right),left,models);
                        assert(models.push(**p).push(**q).drop_last().drop_last() =~= models);
                        assert(models.push(**p).push(**q)[models.len() as int]==**p);
                        assert(onevar_link(conj,**p,**q)==*node);
                    }
                    work.push(end);
                    work.push(right);
                    work.push(left);
                    continue;
                },
            },
            OneVarCompileOp::Neg=>{
                let ghost old=values@;
                let p=values.pop().unwrap();
                let ghost last=models.last();
                proof {
                    lemma_onevar_result_pop(old,models);
                    lemma_onevar_neg(p,last);
                    models=models.drop_last();
                }
                (BoolNRA::Neg(Box::new(p)),Ghost(QFPolyFormula::Neg(Box::new(last))))
            },
            OneVarCompileOp::Merge(conj)=>{
                let ghost old=values@;
                let right=values.pop().unwrap();
                let left=values.pop().unwrap();
                let ghost q=models.last();
                let ghost p=models[models.len() as int-2];
                proof {
                    lemma_onevar_result_pop(old,models);
                    lemma_onevar_result_pop(old.drop_last(),models.drop_last());
                    assert(models.drop_last().last()==p);
                    lemma_onevar_merge(left,right,p,q,conj);
                    models=models.drop_last().drop_last();
                }
                let out=if conj {BoolNRA::Conj(Box::new(left),Box::new(right))}
                    else {BoolNRA::Disj(Box::new(left),Box::new(right))};
                (out,Ghost(onevar_link(conj,p,q)))
            },
        };
        proof {
            lemma_onevar_result_push(values@,models,doc,model);
            models=models.push(model);
        }
        values.push(doc);
    }
    assert(models==source && values@.len()==1);
    let out=values.pop().unwrap();
    assert(one_variable_refines(out,*q));
    Some(out)
}

proof fn lemma_qf_poly_symbols_cover(p:Poly,s:Seq<real>)
    requires
        lra_poly_wf(lra_poly_view(p)),
        s.len()<usize::MAX,
        lra_poly_need(lra_poly_view(p),0,usize::MAX as nat)<=s.len(),
    ensures crate::compiler::lra_real_poly_eval(lra_poly_view(p),s).is_some(),
    decreases p,
{
    match p {
        Poly::Add(a,b) | Poly::Sub(a,b) | Poly::Mul(a,b)=>{
            lemma_qf_poly_symbols_cover(*a,s);
            lemma_qf_poly_symbols_cover(*b,s);
        },
        _=>{},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_qf_symbols_cover(q:QFPolyFormula,s:Seq<real>)
    requires nra_qf_wf(q),s.len()<usize::MAX,nra_qf_need_at(q,0)<=s.len(),
    ensures qf_symbols_cover(q,s),
    decreases q,
{
    match q {
        QFPolyFormula::Atom(a)=>{
            lemma_qf_poly_symbols_cover(a.lhs,s);
            lemma_qf_poly_symbols_cover(a.rhs,s);
        },
        QFPolyFormula::Neg(p)=>lemma_qf_symbols_cover(*p,s),
        QFPolyFormula::Conj(p,r)|QFPolyFormula::Disj(p,r)=>{
            lemma_qf_symbols_cover(*p,s);
            lemma_qf_symbols_cover(*r,s);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_qf_symbolic_tree(q:QFPolyFormula,s:Seq<real>,t:IndexedTrace,i:int,lo:int,hi:int)
    ensures qf_symbolic_eval(q,s)==crate::compiler::lra_eval_tree(nra_eval_tree(NraExecutableQuery::PureQF(q)),t,i,s,lo,hi),
    decreases q,
{
    match q {
        QFPolyFormula::Atom(_)=>{},
        QFPolyFormula::Neg(p)=>lemma_qf_symbolic_tree(*p,s,t,i,lo,hi),
        QFPolyFormula::Conj(p,r)|QFPolyFormula::Disj(p,r)=>{
            lemma_qf_symbolic_tree(*p,s,t,i,lo,hi);
            lemma_qf_symbolic_tree(*r,s,t,i,lo,hi);
        },
    }
}

/// Run the univariate decision procedure on the lowered comparison formula.
#[verifier::spinoff_prover]
fn checked_decide_qf_onevar<F:Fn(&ArithAtom)->Poly>(q:&QFPolyFormula,difference:F)
    -> (out: Result<Option<bool>,NraEvalError>)
    requires nra_qf_wf(*q),nra_diff_is_valid(&difference),
    ensures out.is_ok(),
        out.is_ok() && out.unwrap().is_some() && nra_qf_need_at(*q,0)<=1 ==>
            out.unwrap().unwrap()==(exists|z:real| #![trigger Seq::<real>::empty().push(z)]
                qf_symbolic_eval(*q,Seq::empty().push(z))),
{
    let Some(poly)=checked_qf_to_onevar(q,difference) else {return Ok(None);};
    let answer=nra_decide_1(&poly)?;
    proof {
        use crate::nra_rqc::{nra_decide_1_spec,bool_nra_eval_spec};
        assert(answer==nra_decide_1_spec(poly));
        if nra_qf_need_at(*q,0)<=1 {
            assert forall|z:real| #![trigger Seq::<real>::empty().push(z)] bool_nra_eval_spec(poly,z)==
                qf_symbolic_eval(*q,Seq::empty().push(z)) by {
                let s=Seq::empty().push(z);
                lemma_qf_symbols_cover(*q,s);
                assert(bool_nra_eval_spec(poly,z)==qf_symbolic_eval(*q,s));
            }
            if answer {
                let z=choose|z:real| bool_nra_eval_spec(poly,z);
                assert(qf_symbolic_eval(*q,Seq::empty().push(z)));
            }
            if exists|z:real| #![trigger Seq::<real>::empty().push(z)] qf_symbolic_eval(*q,Seq::empty().push(z)) {
                let z=choose|z:real| #![trigger Seq::<real>::empty().push(z)] qf_symbolic_eval(*q,Seq::empty().push(z));
                assert(bool_nra_eval_spec(poly,z));
                assert(answer);
            }
        }
    }
    Ok(Some(answer))
}


spec fn nra_monomial_pow(x:real,n:nat) -> real
    decreases n,
{
    if n==0 {1real} else {x*nra_monomial_pow(x,(n-1) as nat)}
}

#[verifier::spinoff_prover]
#[verifier::rlimit(2)]
proof fn lemma_nra_monomial_pow_sum(x:real,a:nat,b:nat)
    ensures nra_monomial_pow(x,a+b)==nra_monomial_pow(x,a)*nra_monomial_pow(x,b),
    decreases a,
{
    if a>0 {
        let c=(a-1) as nat;
        lemma_nra_monomial_pow_sum(x,c,b);
        let y=nra_monomial_pow(x,c);
        let z=nra_monomial_pow(x,b);
        assert(x*(y*z)==(x*y)*z) by (nonlinear_arith);
    }
}

spec fn nra_monomial_factor(t:(VarId,u32),env:Seq<real>) -> real {
    let v=t.0 as int;
    nra_monomial_pow(if v<env.len() {env[v]} else {0real},t.1 as nat)
}

spec fn nra_monomial_value(parts:Seq<(VarId,u32)>,env:Seq<real>) -> real
    decreases parts.len(),
{
    if parts.len()==0 {1real}
    else {nra_monomial_factor(parts[0],env)*nra_monomial_value(parts.drop_first(),env)}
}

#[verifier::spinoff_prover]
#[verifier::rlimit(2)]
proof fn lemma_nra_monomial_append(m:Seq<(VarId,u32)>,factor:(VarId,u32),e:Seq<real>)
    ensures nra_monomial_value(m.push(factor),e)==nra_monomial_value(m,e)*nra_monomial_factor(factor,e),
    decreases m.len(),
{
    reveal_with_fuel(nra_monomial_value,2);
    let next=m.push(factor);
    if m.len()==0 {
        assert(next.len()==1 && next[0]==factor && next.drop_first().len()==0);
        assert(nra_monomial_value(next.drop_first(),e)==1real);
        assert(nra_monomial_value(m,e)==1real);
        let f=nra_monomial_factor(factor,e);
        assert(f*1real==f && 1real*f==f) by (nonlinear_arith);
    } else {
        let tail=m.drop_first();
        assert(next[0]==m[0]);
        assert(next.drop_first() =~= tail.push(factor));
        lemma_nra_monomial_append(tail,factor,e);
        let a=nra_monomial_factor(m[0],e);
        let b=nra_monomial_value(tail,e);
        let c=nra_monomial_factor(factor,e);
        assert(nra_monomial_value(next.drop_first(),e)==b*c);
        assert(nra_monomial_value(next,e)==a*(b*c));
        assert(nra_monomial_value(m,e)==a*b);
        assert(a*(b*c)==(a*b)*c) by (nonlinear_arith);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(2)]
proof fn lemma_nra_monomial_suffix(parts:Seq<(VarId,u32)>,i:int,e:Seq<real>)
    requires 0<=i<parts.len(),
    ensures nra_monomial_value(parts.skip(i),e)==nra_monomial_factor(parts[i],e)*nra_monomial_value(parts.skip(i+1),e),
{
    assert(parts.skip(i)[0]==parts[i]);
    assert(parts.skip(i).drop_first() =~= parts.skip(i+1));
}

spec fn canonical_monomial(parts:Seq<(VarId,u32)>) -> bool {
    &&& forall|i:int| 0<=i<parts.len() ==> (#[trigger] parts[i]).1>0
    &&& forall|i:int,j:int| 0<=i<j<parts.len() ==> (#[trigger] parts[i]).0 < (#[trigger] parts[j]).0
}

#[verifier::spinoff_prover]
#[verifier::rlimit(2)]
proof fn lemma_monomial_merge_real_value(
    left: Seq<(VarId,u32)>, right: Seq<(VarId,u32)>,
    i: int, j: int, ii: int, jj: int,
    prefix: Seq<(VarId,u32)>, factor: (VarId,u32), env: Seq<real>,
)
    requires
        0 <= i <= left.len(), 0 <= j <= right.len(),
        i <= ii <= left.len(), j <= jj <= right.len(),
        (ii == i+1 && jj == j && factor == left[i])
        || (ii == i && jj == j+1 && factor == right[j])
        || (ii == i+1 && jj == j+1 && factor.0 == left[i].0
            && factor.0 == right[j].0 && factor.1 == left[i].1 as int + right[j].1 as int),
    ensures
        nra_monomial_value(prefix.push(factor),env)
            * nra_monomial_value(left.skip(ii),env) * nra_monomial_value(right.skip(jj),env)
          == nra_monomial_value(prefix,env)
            * nra_monomial_value(left.skip(i),env) * nra_monomial_value(right.skip(j),env),
{
    lemma_nra_monomial_append(prefix,factor,env);
    let p=nra_monomial_value(prefix,env);
    let a=nra_monomial_value(left.skip(ii),env);
    let b=nra_monomial_value(right.skip(jj),env);
    let f=nra_monomial_factor(factor,env);
    if i<ii {
        lemma_nra_monomial_suffix(left,i,env);
        if j<jj {
            lemma_nra_monomial_suffix(right,j,env);
            let x=if (factor.0 as int)<env.len() { env[factor.0 as int] } else { 0real };
            let fa=nra_monomial_factor(left[i],env);
            let fb=nra_monomial_factor(right[j],env);
            lemma_nra_monomial_pow_sum(x,left[i].1 as nat,right[j].1 as nat);
            assert(f==fa*fb);
            assert(p*f*a*b==p*(fa*a)*(fb*b)) by (nonlinear_arith) requires f==fa*fb;
        } else {
            assert(p*f*a*b==p*(f*a)*b) by (nonlinear_arith);
        }
    } else {
        lemma_nra_monomial_suffix(right,j,env);
        assert(p*f*a*b==p*a*(f*b)) by (nonlinear_arith);
    }
}

/// Merge monomial keys without wrapping a stored exponent.
#[verifier::spinoff_prover]
#[verifier::rlimit(3)]
fn checked_mul_monomials(a:&Monomial,b:&Monomial) -> (out:Option<Monomial>)
    ensures
        out.is_some() && canonical_monomial(a@) && canonical_monomial(b@)
            ==> canonical_monomial(out.unwrap()@),
        out.is_some() ==> forall|e:Seq<real>| #[trigger] nra_monomial_value(out.unwrap()@,e) ==
            nra_monomial_value(a@,e)*nra_monomial_value(b@,e),
{
    let mut result=Vec::with_capacity(a.len().checked_add(b.len())?);
    let mut i=0;
    let mut j=0;
    assert(a@.skip(0) =~= a@);
    assert(b@.skip(0) =~= b@);
    while i<a.len() || j<b.len()
        invariant
            i<=a@.len(),j<=b@.len(),
            canonical_monomial(a@) && canonical_monomial(b@) ==> canonical_monomial(result@)
                && (result@.len()>0 && i<a@.len() ==> result@.last().0<a@[i as int].0)
                && (result@.len()>0 && j<b@.len() ==> result@.last().0<b@[j as int].0),
            forall|e:Seq<real>| #[trigger] nra_monomial_value(result@,e)
                * nra_monomial_value(a@.skip(i as int),e)
                * nra_monomial_value(b@.skip(j as int),e)
                    == nra_monomial_value(a@,e)*nra_monomial_value(b@,e),
        decreases a@.len()-i+b@.len()-j,
    {
        let ghost prior=result@;
        let ghost u=i;
        let ghost v=j;
        let factor=if i<a.len() && (j==b.len() || a[i].0<b[j].0) {
            let item=a[i];
            i+=1;
            item
        } else if j<b.len() && (i==a.len() || b[j].0<a[i].0) {
            let item=b[j];
            j+=1;
            item
        } else {
            assert(i<a@.len() && j<b@.len() && a@[i as int].0==b@[j as int].0);
            let item=(a[i].0,a[i].1.checked_add(b[j].1)?);
            i+=1;
            j+=1;
            item
        };
        result.push(factor);
        proof {
            assert(result@ =~= prior.push(factor));
            if canonical_monomial(a@) && canonical_monomial(b@) {
                assert forall|k:int| 0<=k<prior.len() implies #[trigger] prior[k].0<factor.0 by {
                    if k<prior.len()-1 { assert(prior[k].0<prior.last().0); }
                }
                assert forall|k:int| 0<=k<result@.len() implies (#[trigger] result@[k]).1>0 by {
                    if k<prior.len() {assert(result@[k]==prior[k]);}
                }
                assert forall|k:int,t:int| 0<=k<t<result@.len() implies
                    (#[trigger] result@[k]).0<(#[trigger] result@[t]).0 by {
                    if t<prior.len() {assert(result@[k]==prior[k] && result@[t]==prior[t]);}
                }
            }
            assert forall|e:Seq<real>| #[trigger] nra_monomial_value(result@,e)
                * nra_monomial_value(a@.skip(i as int),e)
                * nra_monomial_value(b@.skip(j as int),e)
                    == nra_monomial_value(a@,e)*nra_monomial_value(b@,e) by {
                lemma_monomial_merge_real_value(a@,b@,u as int,v as int,i as int,j as int,prior,factor,e);
                assert(nra_monomial_value(prior,e)*nra_monomial_value(a@.skip(u as int),e)*nra_monomial_value(b@.skip(v as int),e)
                    ==nra_monomial_value(a@,e)*nra_monomial_value(b@,e));
            }
        }
    }
    proof {
        assert(a@.skip(i as int).len()==0 && b@.skip(j as int).len()==0);
        assert forall|e:Seq<real>| #[trigger] nra_monomial_value(result@,e)==nra_monomial_value(a@,e)*nra_monomial_value(b@,e) by {
            assert(nra_monomial_value(result@,e)*nra_monomial_value(a@.skip(i as int),e)*nra_monomial_value(b@.skip(j as int),e)
                ==nra_monomial_value(a@,e)*nra_monomial_value(b@,e));
        }
    }
    Some(result)
}


spec fn nra_monomial_bounded(parts:Seq<(VarId,u32)>,e:Seq<real>) -> bool {
    forall|k:int| 0<=k<parts.len() && (#[trigger] parts[k]).1>0 ==> parts[k].0<e.len()
}

spec fn nra_monomial_expr_value(term:Option<Poly>,e:Seq<real>) -> Option<real> {
    match term {
        Some(p)=>crate::compiler::lra_real_poly_eval(lra_poly_view(p),e),
        None=>Some(1real),
    }
}

spec fn nra_optional_monomial_wf(term:Option<Poly>) -> bool {
    match term {Some(p)=>lra_poly_wf(lra_poly_view(p)),None=>true}
}

#[verifier::spinoff_prover]
fn append_monomial_var(term:Option<Poly>,v:VarId) -> (p:Poly)
    requires nra_optional_monomial_wf(term),
    ensures lra_poly_wf(lra_poly_view(p)),
        forall|e:Seq<real>| v<e.len() && nra_monomial_expr_value(term,e).is_some() ==>
            #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(p),e)==
                Some(nra_monomial_expr_value(term,e).unwrap()*e[v as int]),
{
    match term {
        Some(q)=>{
            let ghost lhs=q;
            let out=Poly::Mul(Box::new(q),Box::new(Poly::Var(v)));
            proof {
                reveal_with_fuel(lra_poly_view,2);
                reveal_with_fuel(lra_poly_wf,2);
                assert(lra_poly_view(out)==LraPoly::Mul(Box::new(lra_poly_view(lhs)),Box::new(LraPoly::Var(v as int))));
                assert(lra_poly_wf(lra_poly_view(lhs)));
                assert(lra_poly_wf(LraPoly::Var(v as int)));
                assert(lra_poly_wf(lra_poly_view(out)));
                assert forall|e:Seq<real>| v<e.len() && nra_monomial_expr_value(term,e).is_some() implies
                    #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(out),e)==Some(nra_monomial_expr_value(term,e).unwrap()*e[v as int]) by {
                    reveal_with_fuel(crate::compiler::lra_real_poly_eval,2);
                    assert(nra_monomial_expr_value(term,e)==crate::compiler::lra_real_poly_eval(lra_poly_view(lhs),e));
                    assert(crate::compiler::lra_real_poly_eval(LraPoly::Var(v as int),e)==Some(e[v as int]));
                }
            }
            out
        },
        None=>{
            let out=Poly::Var(v);
            proof {
                assert forall|e:Seq<real>| v<e.len() && nra_monomial_expr_value(term,e).is_some() implies
                    #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(out),e)==Some(nra_monomial_expr_value(term,e).unwrap()*e[v as int]) by {
                    let x=e[v as int];
                    assert(1real*x==x) by (nonlinear_arith);
                }
            }
            out
        },
    }
}

#[verifier::spinoff_prover]
fn scale_monomial_expr(term:Option<Poly>,c:&ExactRat) -> (p:Poly)
    requires nra_optional_monomial_wf(term),c.wf(),
    ensures lra_poly_wf(lra_poly_view(p)),
        forall|e:Seq<real>| nra_monomial_expr_value(term,e).is_some() ==>
            #[trigger] crate::compiler::lra_real_poly_eval(lra_poly_view(p),e)==
                Some(nra_monomial_expr_value(term,e).unwrap()*lra_rat_value(c.view_rat())),
{
    let one=ExactRat::one();
    proof {
        crate::locality::lemma_real_fraction_order(c.view_rat(),one.view_rat());
        assert(lra_rat_value(one.view_rat())==1real) by (nonlinear_arith)
            requires one.view_rat()==(1int,1int);
    }
    match term {
        None=>{
            let out=Poly::Const(c.clone_rat());
            proof {
                assert forall|e:Seq<real>| nra_monomial_expr_value(term,e).is_some() implies #[trigger]
                    crate::compiler::lra_real_poly_eval(lra_poly_view(out),e)==Some(nra_monomial_expr_value(term,e).unwrap()*lra_rat_value(c.view_rat())) by {
                    let y=lra_rat_value(c.view_rat());
                    assert(1real*y==y) by (nonlinear_arith);
                }
            }
            out
        },
        Some(p)=>{
            let ghost inner=p;
            let equal=c.eq_rat(&one);
            let out=if equal {p}
                else {Poly::Mul(Box::new(Poly::Const(c.clone_rat())),Box::new(p))};
            proof {
                reveal_with_fuel(lra_poly_view,2);
                reveal_with_fuel(lra_poly_wf,2);
                if equal {assert(out==inner);}
                else {assert(lra_poly_view(out)==LraPoly::Mul(
                    Box::new(LraPoly::Const(lra_rat_value(c.view_rat()))),Box::new(lra_poly_view(inner))));}
                assert(lra_poly_wf(lra_poly_view(inner)));
                assert(lra_poly_wf(lra_poly_view(out)));
                assert forall|e:Seq<real>| nra_monomial_expr_value(term,e).is_some() implies #[trigger]
                    crate::compiler::lra_real_poly_eval(lra_poly_view(out),e)==Some(nra_monomial_expr_value(term,e).unwrap()*lra_rat_value(c.view_rat())) by {
                    reveal_with_fuel(crate::compiler::lra_real_poly_eval,2);
                    assert(crate::compiler::lra_real_poly_eval(lra_poly_view(inner),e)==nra_monomial_expr_value(term,e));
                    let x=nra_monomial_expr_value(term,e).unwrap();
                    let y=lra_rat_value(c.view_rat());
                    assert(x*y==y*x && x*1real==x) by (nonlinear_arith);
                }
            }
            out
        },
    }
}

#[verifier::spinoff_prover]
fn checked_monomial_to_poly(m:&Monomial,c:&ExactRat) -> (p:Poly)
    requires c.wf(),
    ensures
        lra_poly_wf(lra_poly_view(p)),
        forall|e:Seq<real>| nra_monomial_bounded(m@,e) ==> #[trigger]
            crate::compiler::lra_real_poly_eval(lra_poly_view(p),e)==
                Some(nra_monomial_value(m@,e)*lra_rat_value(c.view_rat())),
{
    let mut term:Option<Poly> = None;
    let mut i=0;
    while i<m.len()
        invariant i<=m@.len(),nra_optional_monomial_wf(term),
            forall|e:Seq<real>| nra_monomial_bounded(m@,e) ==> #[trigger]
                nra_monomial_expr_value(term,e)==Some(nra_monomial_value(m@.take(i as int),e)),
        decreases m@.len()-i,
    {
        let factor=m[i];
        let ghost prior=term;
        let mut j=0u32;
        while j<factor.1
            invariant i<m@.len(),factor==m@[i as int],j<=factor.1,
                nra_optional_monomial_wf(term),
                forall|e:Seq<real>| nra_monomial_bounded(m@,e) ==> #[trigger]
                    nra_monomial_expr_value(prior,e)==Some(nra_monomial_value(m@.take(i as int),e)),
                forall|e:Seq<real>| nra_monomial_bounded(m@,e) ==> #[trigger]
                    nra_monomial_expr_value(term,e)==Some(nra_monomial_value(m@.take(i as int),e)
                        * nra_monomial_factor((factor.0,j),e)),
            decreases factor.1-j,
        {
            let ghost old=term;
            let q=append_monomial_var(term,factor.0);
            term=Some(q);
            proof {
                assert forall|e:Seq<real>| nra_monomial_bounded(m@,e) implies #[trigger]
                    nra_monomial_expr_value(term,e)==Some(nra_monomial_value(m@.take(i as int),e)
                        * nra_monomial_factor((factor.0,(j+1) as u32),e)) by {
                    assert(factor.0<e.len());
                    let x=e[factor.0 as int];
                    let y=nra_monomial_value(m@.take(i as int),e);
                    let z=nra_monomial_factor((factor.0,j),e);
                    assert(nra_monomial_expr_value(old,e)==Some(y*z));
                    assert(nra_monomial_factor((factor.0,(j+1) as u32),e)==x*z);
                    assert(y*(x*z)==(y*z)*x && 1real*x==x) by (nonlinear_arith);
                }
            }
            j+=1;
        }
        proof {
            assert(m@.take(i as int+1) =~= m@.take(i as int).push(factor));
            assert forall|e:Seq<real>| nra_monomial_bounded(m@,e) implies #[trigger]
                nra_monomial_expr_value(term,e)==Some(nra_monomial_value(m@.take(i as int+1),e)) by {
                lemma_nra_monomial_append(m@.take(i as int),factor,e);
                assert(nra_monomial_expr_value(term,e)==
                    Some(nra_monomial_value(m@.take(i as int),e)*nra_monomial_factor(factor,e)));
            }
        }
        i+=1;
    }
    assert(m@.take(i as int) =~= m@);
    let ghost plain=term;
    let p=scale_monomial_expr(term,c);
    proof {
        assert forall|e:Seq<real>| nra_monomial_bounded(m@,e) implies #[trigger]
            crate::compiler::lra_real_poly_eval(lra_poly_view(p),e)==
                Some(nra_monomial_value(m@,e)*lra_rat_value(c.view_rat())) by {
            assert(nra_monomial_expr_value(plain,e)==Some(nra_monomial_value(m@,e)));
            let x=nra_monomial_value(m@,e);
            let y=lra_rat_value(c.view_rat());
            assert(x*y==y*x && 1real*y==y && x*1real==x) by (nonlinear_arith);
        }
    }
    p
}

fn prepare_nra_plan_eval(
    plan: &NraCTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> (prepared: Result<(IndexedTrace, usize, bool), NraEvalError>)
    ensures
        match prepared {
            Ok((window, local, closed)) => {
                let lo = anchor as int - local as int;
                let hi = lo + window.ts_spec().len() as int;
                plan.wf()
                    && closed == nra_no_real_projection(plan.body_spec())
                    && trace.wf_spec()
                    && anchor < trace.ts_spec().len()
                    && env_rat_wf(env@)
                    && env@.len() >= nra_query_min_env_spec(plan.body_spec())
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
                        || (plan.wf() && env@.len() < nra_query_min_env_spec(plan.body_spec()))),
            Err(NraEvalError::InvalidPlan) =>
                trace.wf_spec() && anchor < trace.ts_spec().len() && env_rat_wf(env@) && !plan.wf(),
            Err(NraEvalError::Compile(_)) => false,
        },
{
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(NraEvalError::MalformedTrace);
    }
    if !nra_eval_env_wf(env) {
        return Err(NraEvalError::MalformedEnv);
    }
    let Some(closed) = nra_plan_wf_check(plan) else {
        return Err(NraEvalError::InvalidPlan);
    };
    if env.len() < plan.body.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    let (window, local) = trace.slice_trace(anchor, &plan.past, &plan.future);
    Ok((window, local, closed))
}

proof fn lemma_nra_window_unique(
    ts: Seq<ExactRat>, anchor: int, dm: ExactRat, dp: ExactRat,
    lo: int, hi: int, other_lo: int, other_hi: int,
)
    requires
        window_bounds(ts, anchor, dm, dp, lo, hi),
        window_bounds(ts, anchor, dm, dp, other_lo, other_hi),
    ensures lo == other_lo, hi == other_hi,
{
    use crate::num::{rat_le, rat_lt, rat_sub};
    if lo != other_lo {
        let k = if lo < other_lo { lo } else { other_lo };
        let delta = rat_sub(ts[anchor].view_rat(), ts[k].view_rat());
        assert(rat_le(delta, dm.view_rat()) && rat_lt(dm.view_rat(), delta));
        assert(false);
    }
    if hi != other_hi {
        let k = if hi < other_hi { hi } else { other_hi };
        let delta = rat_sub(ts[k].view_rat(), ts[anchor].view_rat());
        assert(rat_le(delta, dp.view_rat()) && rat_lt(dp.view_rat(), delta));
        assert(false);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_plan_window_semantics(
    plan: NraCTRAPlan, t: IndexedTrace, anchor: usize,
    w: IndexedTrace, local: usize, env: Seq<ExactRat>,
    lo: int, hi: int,
)
    requires
        t.wf_spec(), w.wf_spec(), anchor < t.ts_spec().len(), local < w.ts_spec().len(),
        local as int == anchor as int - lo,
        window_bounds(t.ts_spec(), anchor as int, plan.past_spec(), plan.future_spec(), lo, hi),
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
        w.base_idx_spec() as int == t.base_idx_spec() as int + lo,
    ensures nra_full_eval(plan.body_spec(), w, local as int, env) == eval_nra_plan_spec(plan, t, anchor, env),
{
    let f = nra_eval_tree(plan.body_spec());
    let e = core_lra_real_env(env);
    let at = anchor as int;
    let ts = t.ts_spec();
    let dm = plan.past_spec();
    let dp = plan.future_spec();
    crate::compiler::lemma_lra_tree_rebase(f, t, w, at, lo, hi, e);
    assert forall|a: int, b: int| #[trigger] window_bounds(ts, at, dm, dp, a, b)
        implies a == lo && b == hi by {
        lemma_nra_window_unique(ts, at, dm, dp, lo, hi, a, b);
    }
    if eval_nra_plan_spec(plan, t, anchor, env) {
        let view = lra_formula_view(nra_query_formula_spec(plan.body_spec()));
        let (a, b) = choose|a: int, b: int| #[trigger] window_bounds(ts, at, dm, dp, a, b)
            && eval_lra_formula_bounds(view, t, at, e, a, b);
        assert(a == lo && b == hi);
    }
    if nra_full_eval(plan.body_spec(), w, local as int, env) {
        let view = lra_formula_view(nra_query_formula_spec(plan.body_spec()));
        assert(eval_lra_formula_bounds(view, t, at, e, lo, hi));
        assert(eval_nra_plan_spec(plan, t, anchor, env));
    }
}

#[verifier::spinoff_prover]
fn prepare_nra_run(
    plan: &NraCTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat],
) -> (prepared: Result<(IndexedTrace, usize, Vec<ExactRat>, bool), NraEvalError>)
    ensures
        match prepared {
            Ok((window, local, adom, closed)) => {
                &&& plan.wf()
                &&& closed == nra_no_real_projection(plan.body_spec())
                &&& trace.wf_spec()
                &&& anchor < trace.ts_spec().len()
                &&& window.wf_spec()
                &&& local < window.ts_spec().len()
                &&& env_rat_wf(env@)
                &&& env@.len() >= nra_query_min_env_spec(plan.body_spec())
                &&& nra_domain_covers(adom@, window)
                &&& env_rat_wf(adom@)
                &&& (forall|k:int| 0<=k<adom@.len() ==>
                    crate::trace::trace_active_domain_contains(window,(#[trigger] adom@[k]).view_rat()))
                &&& (forall|r:(int,int)| crate::num::rat_wf(r) && #[trigger] crate::trace::trace_active_domain_contains(window,r) ==>
                    exists|k:int| 0<=k<adom@.len() && crate::num::rat_eq((#[trigger] adom@[k]).view_rat(),r))
                &&& nra_full_eval(plan.body_spec(), window, local as int, env@)
                    == eval_nra_plan_spec(*plan, *trace, anchor, env@)
            },
            Err(NraEvalError::MalformedTrace) =>
                !trace.wf_spec() || anchor >= trace.ts_spec().len(),
            Err(NraEvalError::MalformedEnv) =>
                trace.wf_spec() && anchor < trace.ts_spec().len()
                    && (!env_rat_wf(env@)
                        || (plan.wf() && env@.len() < nra_query_min_env_spec(plan.body_spec()))),
            Err(NraEvalError::InvalidPlan) =>
                trace.wf_spec() && anchor < trace.ts_spec().len() && env_rat_wf(env@) && !plan.wf(),
            Err(NraEvalError::Compile(_)) => false,
        },
{
    let (window, local, closed) = prepare_nra_plan_eval(plan, trace, anchor, env)?;
    let adom = window.active_domain_values();
    proof {
        let lo = anchor as int - local as int;
        let hi = lo + window.ts_spec().len() as int;
        lemma_nra_plan_window_semantics(*plan, *trace, anchor, window, local, env@, lo, hi);
        lemma_nra_domain_covers(adom@, window);
    }
    Ok((window, local, adom, closed))
}


} // verus!

impl fmt::Debug for NraCTRAPlan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NraCTRAPlan")
            .field("body", &self.body)
            .field("past", &self.past)
            .field("future", &self.future)
            .finish()
    }
}

impl Clone for NraCTRAPlan {
    fn clone(&self) -> Self {
        Self {
            body: self.body.clone(),
            past: self.past.clone(),
            future: self.future.clone(),
            projected: OnceLock::default(),
        }
    }
}

impl PartialEq for NraCTRAPlan {
    fn eq(&self, other: &Self) -> bool {
        self.body == other.body && self.past == other.past && self.future == other.future
    }
}

impl Eq for NraCTRAPlan {}

impl NraCTRAPlan {
    pub fn is_wf(&self) -> bool {
        nra_plan_wf_check(self).is_some()
    }
}

// ============================================================================
// Canonical Sparse Multivariate Polynomial Simplifier
// ============================================================================

const MAX_SPARSE_TERMS: usize = 512;

pub type Monomial = Vec<(VarId, u32)>;

#[derive(Debug, Clone, PartialEq, Eq)]
struct SparsePoly {
    terms: BTreeMap<Monomial, ExactRat>,
}

impl SparsePoly {
    fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    fn constant(q: ExactRat) -> Self {
        let mut terms = BTreeMap::new();
        if !q.is_zero() {
            terms.insert(Vec::new(), q);
        }
        Self { terms }
    }

    fn var(v: VarId) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(vec![(v, 1)], ExactRat::one());
        Self { terms }
    }

    fn add(&self, rhs: &Self) -> Option<Self> {
        let mut out = self.terms.clone();
        for (m, c) in &rhs.terms {
            if let Some(prev) = out.get(m).cloned() {
                let sum = prev.add(c);
                if sum.is_zero() {
                    out.remove(m);
                } else {
                    out.insert(m.clone(), sum);
                }
            } else {
                out.insert(m.clone(), c.clone());
                if out.len() > MAX_SPARSE_TERMS {
                    return None;
                }
            }
        }
        Some(Self { terms: out })
    }

    fn sub(&self, rhs: &Self) -> Option<Self> {
        let mut out = self.terms.clone();
        for (m, c) in &rhs.terms {
            if let Some(prev) = out.get(m).cloned() {
                let diff = prev.sub(c);
                if diff.is_zero() {
                    out.remove(m);
                } else {
                    out.insert(m.clone(), diff);
                }
            } else {
                out.insert(m.clone(), c.neg());
                if out.len() > MAX_SPARSE_TERMS {
                    return None;
                }
            }
        }
        Some(Self { terms: out })
    }

    fn mul(&self, rhs: &Self) -> Option<Self> {
        if self.terms.is_empty() || rhs.terms.is_empty() {
            return Some(Self::zero());
        }
        let mut out: BTreeMap<Monomial, ExactRat> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &rhs.terms {
                let m = checked_mul_monomials(m1, m2)?;
                let prod = c1.mul(c2);
                if let Some(prev) = out.get(&m).cloned() {
                    let sum = prev.add(&prod);
                    if sum.is_zero() {
                        out.remove(&m);
                    } else {
                        out.insert(m, sum);
                    }
                } else {
                    out.insert(m, prod);
                    if out.len() > MAX_SPARSE_TERMS {
                        return None;
                    }
                }
            }
        }
        Some(Self { terms: out })
    }

    fn from_poly(p: &Poly) -> Option<Self> {
        if !poly_all_consts_wf(p) {
            return None;
        }
        Self::from_poly_wf(p)
    }

    fn from_poly_wf(p: &Poly) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<SparsePoly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(Self::constant(q.clone())),
                    Poly::Var(v) => vals.push(Self::var(*v)),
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
                    vals.push(a.add(&b)?);
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.sub(&b)?);
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.mul(&b)?);
                }
            }
        }
        vals.pop()
    }

    fn to_poly(&self) -> Poly {
        if self.terms.is_empty() {
            return Poly::Const(ExactRat::zero());
        }
        let items: Vec<Poly> = self
            .terms
            .iter()
            .map(|(m, c)| checked_monomial_to_poly(m, c))
            .collect();
        reduce_balanced(items, |a, b| Poly::Add(Box::new(a), Box::new(b)))
    }

    fn max_abs_coeff(&self) -> ExactRat {
        let mut m = ExactRat::zero();
        for c in self.terms.values() {
            let ac = if c.is_positive() { c.clone() } else { c.neg() };
            if m.lt_rat(&ac) {
                m = ac;
            }
        }
        m
    }

    fn scale(&self, factor: &ExactRat) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let mut terms = BTreeMap::new();
        for (m, c) in &self.terms {
            terms.insert(m.clone(), c.mul(factor));
        }
        Self { terms }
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

fn poly_add_s(a: Poly, b: Poly) -> Poly {
    checked_fold_polynomials(PolyCloneOp::Add, a, b)
}

fn poly_sub_s(a: Poly, b: Poly) -> Poly {
    checked_fold_polynomials(PolyCloneOp::Sub, a, b)
}

fn poly_mul_s(a: Poly, b: Poly) -> Poly {
    checked_fold_polynomials(PolyCloneOp::Mul, a, b)
}

/// Recursively check that every rational constant in `p` is well-formed (`den > 0`).
pub fn poly_all_consts_wf(p: &Poly) -> bool {
    p.all_rats_wf()
}

fn simplify_poly_wf(p: &Poly) -> Poly {
    if let Some(sp) = SparsePoly::from_poly_wf(p) {
        return sp.to_poly();
    }
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<Poly> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(_) | Poly::Var(_) => vals.push(node.clone()),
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
                vals.push(poly_add_s(a, b));
            }
            Op::ExitSub => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(poly_sub_s(a, b));
            }
            Op::ExitMul => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(poly_mul_s(a, b));
            }
        }
    }
    vals.pop().unwrap()
}

fn simplify_poly(p: &Poly) -> Poly {
    if !poly_all_consts_wf(p) {
        return p.clone();
    }
    simplify_poly_wf(p)
}

fn subst_poly_opt(p: &Poly, sigma: &dyn Fn(VarId) -> Option<Poly>) -> Option<Poly> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<Poly> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push(Poly::Const(q.clone())),
                Poly::Var(v) => vals.push(sigma(*v)?),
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
                vals.push(poly_add_s(a, b));
            }
            Op::ExitSub => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(poly_sub_s(a, b));
            }
            Op::ExitMul => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(poly_mul_s(a, b));
            }
        }
    }
    vals.pop()
}

fn subst_arith_atom_opt(
    a: &ArithAtom,
    sigma: &dyn Fn(VarId) -> Option<Poly>,
) -> Option<ArithAtom> {
    Some(ArithAtom {
        op: a.op,
        lhs: simplify_poly(&subst_poly_opt(&a.lhs, sigma)?),
        rhs: simplify_poly(&subst_poly_opt(&a.rhs, sigma)?),
    })
}

fn arith_atom_diff(a: &ArithAtom) -> Poly {
    simplify_poly(&Poly::Sub(Box::new(a.lhs.clone()), Box::new(a.rhs.clone())))
}

fn arith_atom_try_eval_const(a: &ArithAtom) -> Option<bool> {
    if !poly_all_consts_wf(&a.lhs) || !poly_all_consts_wf(&a.rhs) {
        return None;
    }
    let diff = arith_atom_diff(a);
    let val = diff.poly_constant()?;
    Some(a.op.eval_rat(&val, &ExactRat::zero()))
}

fn poly_has_var(p: &Poly, target: VarId) -> bool {
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(_) => {}
            Poly::Var(v) => {
                if *v == target {
                    return true;
                }
            }
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    false
}

/// Normalized sign key for canonical outer polynomials up to nonzero rational scaling
/// (`p = (+/-) * positive * canonical_terms`).
pub type SignKey = Vec<(Monomial, ExactRat)>;

/// Explicit sign classification for an outer polynomial expression.
///
/// Crucially, when sparse expansion exceeds [`MAX_SPARSE_TERMS`], [`canonical_sign_key`]
/// returns [`CanonicalSignKey::Unexpanded`] rather than collapsing to [`Sign3::Zero`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalSignKey {
    Constant(Sign3),
    Normalized { key: SignKey, flipped: bool },
    Unexpanded(Poly),
}

fn poly_cmp(a: &Poly, b: &Poly) -> Ordering {
    let mut stack = vec![(a, b)];
    while let Some((lhs, rhs)) = stack.pop() {
        let ord = match (lhs, rhs) {
            (Poly::Const(x), Poly::Const(y)) => x.cmp(y),
            (Poly::Const(_), _) => Ordering::Less,
            (_, Poly::Const(_)) => Ordering::Greater,
            (Poly::Var(x), Poly::Var(y)) => x.cmp(y),
            (Poly::Var(_), _) => Ordering::Less,
            (_, Poly::Var(_)) => Ordering::Greater,
            (Poly::Add(a1, a2), Poly::Add(b1, b2))
            | (Poly::Sub(a1, a2), Poly::Sub(b1, b2))
            | (Poly::Mul(a1, a2), Poly::Mul(b1, b2)) => {
                stack.push((a2, b2));
                stack.push((a1, b1));
                Ordering::Equal
            }
            (Poly::Add(_, _), _) => Ordering::Less,
            (_, Poly::Add(_, _)) => Ordering::Greater,
            (Poly::Sub(_, _), _) => Ordering::Less,
            (_, Poly::Sub(_, _)) => Ordering::Greater,
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CanonicalAstKey(Poly);

impl PartialOrd for CanonicalAstKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CanonicalAstKey {
    fn cmp(&self, other: &Self) -> Ordering {
        poly_cmp(&self.0, &other.0)
    }
}

/// Checked canonical sign-key computation returning `None` if any rational constant in `p`
/// fails well-formedness (`den <= 0`).
pub fn try_canonical_sign_key(p: &Poly) -> Option<CanonicalSignKey> {
    if !poly_all_consts_wf(p) {
        return None;
    }
    if let Some(q) = p.poly_constant() {
        return Sign3::try_from_rat(&q).map(CanonicalSignKey::Constant);
    }
    let Some(sp) = SparsePoly::from_poly_wf(p) else {
        return Some(CanonicalSignKey::Unexpanded(simplify_poly_wf(p)));
    };
    if sp.terms.is_empty() {
        return Some(CanonicalSignKey::Constant(Sign3::Zero));
    }
    if sp.terms.len() == 1 && sp.terms.contains_key(&Vec::<(VarId, u32)>::new()) {
        let q = sp.terms.values().next().unwrap();
        return Sign3::try_from_rat(q).map(CanonicalSignKey::Constant);
    }
    let (_, first_c) = sp.terms.iter().next().unwrap();
    let flipped = !first_c.is_positive();
    let max_abs = sp.max_abs_coeff();
    let inv = ExactRat::one().div_checked(&max_abs).expect("max_abs > 0");
    let scale = if flipped { inv.neg() } else { inv };
    let key: SignKey = sp
        .terms
        .into_iter()
        .map(|(m, c)| (m, c.mul(&scale)))
        .collect();
    Some(CanonicalSignKey::Normalized { key, flipped })
}

/// Compute a canonical sign key for `p`, distinguishing constant polynomials, expanded sparse
/// polynomials (`<= MAX_SPARSE_TERMS`), and unexpanded oversized or malformed expressions.
pub fn canonical_sign_key(p: &Poly) -> CanonicalSignKey {
    try_canonical_sign_key(p).unwrap_or_else(|| CanonicalSignKey::Unexpanded(p.clone()))
}

// Sign lookups are handled by `KnownSigns::lookup_exact`.

// ============================================================================
// `QFPolyFormula` Implementation & `QFLinearFormula` Bridge
// ============================================================================

fn qf_poly_neg(mut p: QFPolyFormula) -> QFPolyFormula {
    if !p.all_rats_wf() {
        return QFPolyFormula::Neg(Box::new(p));
    }
    match p.try_eval_const() {
        Some(b) => QFPolyFormula::from_bool(!b),
        None => match &mut p {
            QFPolyFormula::Neg(inner) => {
                std::mem::replace(inner.as_mut(), trivial_qf_poly_leaf())
            }
            _ => QFPolyFormula::Neg(Box::new(p)),
        },
    }
}

fn qf_poly_conj_wf(p: QFPolyFormula, q: QFPolyFormula) -> QFPolyFormula {
    match p.try_eval_const_wf() {
        Some(false) => return QFPolyFormula::falsum(),
        Some(true) => {
            return match q.try_eval_const_wf() {
                Some(b) => QFPolyFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.try_eval_const_wf() {
        Some(false) => QFPolyFormula::falsum(),
        Some(true) => p,
        None => QFPolyFormula::Conj(Box::new(p), Box::new(q)),
    }
}

fn qf_poly_conj(p: QFPolyFormula, q: QFPolyFormula) -> QFPolyFormula {
    if !p.all_rats_wf() || !q.all_rats_wf() {
        return QFPolyFormula::Conj(Box::new(p), Box::new(q));
    }
    qf_poly_conj_wf(p, q)
}

fn qf_poly_disj_wf(p: QFPolyFormula, q: QFPolyFormula) -> QFPolyFormula {
    match p.try_eval_const_wf() {
        Some(true) => return QFPolyFormula::verum(),
        Some(false) => {
            return match q.try_eval_const_wf() {
                Some(b) => QFPolyFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.try_eval_const_wf() {
        Some(true) => QFPolyFormula::verum(),
        Some(false) => p,
        None => QFPolyFormula::Disj(Box::new(p), Box::new(q)),
    }
}

fn qf_poly_disj(p: QFPolyFormula, q: QFPolyFormula) -> QFPolyFormula {
    if !p.all_rats_wf() || !q.all_rats_wf() {
        return QFPolyFormula::Disj(Box::new(p), Box::new(q));
    }
    qf_poly_disj_wf(p, q)
}

pub fn poly_or_all<I: IntoIterator<Item = QFPolyFormula>>(it: I) -> QFPolyFormula {
    let raw_items: Vec<QFPolyFormula> = it.into_iter().collect();
    if raw_items.is_empty() {
        return QFPolyFormula::falsum();
    }
    if raw_items.iter().any(|f| !f.all_rats_wf()) {
        return reduce_balanced(raw_items, qf_poly_disj);
    }
    let mut items = Vec::new();
    for f in raw_items {
        match f.try_eval_const_wf() {
            Some(true) => return QFPolyFormula::verum(),
            Some(false) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFPolyFormula::falsum()
    } else {
        reduce_balanced(items, qf_poly_disj_wf)
    }
}

pub fn poly_and_all<I: IntoIterator<Item = QFPolyFormula>>(it: I) -> QFPolyFormula {
    let raw_items: Vec<QFPolyFormula> = it.into_iter().collect();
    if raw_items.is_empty() {
        return QFPolyFormula::verum();
    }
    if raw_items.iter().any(|f| !f.all_rats_wf()) {
        return reduce_balanced(raw_items, qf_poly_conj);
    }
    let mut items = Vec::new();
    for f in raw_items {
        match f.try_eval_const_wf() {
            Some(false) => return QFPolyFormula::falsum(),
            Some(true) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFPolyFormula::verum()
    } else {
        reduce_balanced(items, qf_poly_conj_wf)
    }
}

fn const_affine_to_poly(e: &ConstAffineExpr) -> Poly {
    enum Op<'a> {
        Enter(&'a ConstAffineExpr),
        ExitAdd,
        ExitSub,
        ExitSmul(ExactRat),
    }
    let mut ops = vec![Op::Enter(e)];
    let mut vals: Vec<Poly> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                ConstAffineExpr::Const(q) => vals.push(Poly::Const(q.clone())),
                ConstAffineExpr::Var(v) => vals.push(Poly::Var(*v)),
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
                vals.push(Poly::Add(Box::new(a), Box::new(b)));
            }
            Op::ExitSub => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(Poly::Sub(Box::new(a), Box::new(b)));
            }
            Op::ExitSmul(q) => {
                let a = vals.pop().unwrap();
                vals.push(Poly::Mul(Box::new(Poly::Const(q)), Box::new(a)));
            }
        }
    }
    vals.pop().unwrap()
}

verus! {

spec fn symbolic_node_ready(x: QfPolyNodeVal) -> bool {
    x.is_wf == nra_qf_wf(x.node)
    && (x.const_val.is_some() ==> x.is_wf && forall|s: Seq<real>|
        #[trigger] qf_symbolic_eval(x.node,s) == x.const_val.unwrap())
}

fn symbolic_neg_placeholder() -> (out: QFPolyFormula)
    ensures out == QFPolyFormula::Atom(ArithAtom { op: CmpOp::Eq, lhs: Poly::Var(0), rhs: Poly::Var(0) }),
{
    QFPolyFormula::Atom(ArithAtom { op: CmpOp::Eq, lhs: Poly::Var(0), rhs: Poly::Var(0) })
}

#[derive(Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
struct QfPolyNodeVal {
    node: QFPolyFormula,
    is_wf: bool,
    const_val: Option<bool>,
}

#[verifier::spinoff_prover]
fn qf_poly_combine_neg(mut inner: QfPolyNodeVal) -> (out: QfPolyNodeVal)
    requires symbolic_node_ready(inner),
    ensures symbolic_node_ready(out),
        forall|s: Seq<real>| #[trigger] qf_symbolic_eval(out.node,s) == !qf_symbolic_eval(inner.node,s),
{
    if !inner.is_wf {
        return QfPolyNodeVal {
            node: QFPolyFormula::Neg(Box::new(inner.node)),
            is_wf: false,
            const_val: None,
        };
    }
    if let Some(b) = inner.const_val {
        return QfPolyNodeVal {
            node: symbolic_constant_formula(!b),
            is_wf: true,
            const_val: Some(!b),
        };
    }
    let node = match &mut inner.node {
        QFPolyFormula::Neg(sub) => {
            let mut placeholder = symbolic_neg_placeholder();
            std::mem::swap(&mut **sub, &mut placeholder);
            placeholder
        },
        _ => QFPolyFormula::Neg(Box::new(inner.node)),
    };
    QfPolyNodeVal {
        node,
        is_wf: true,
        const_val: None,
    }
}

#[verifier::spinoff_prover]
fn qf_poly_combine_conj(left: QfPolyNodeVal, right: QfPolyNodeVal) -> (out: QfPolyNodeVal)
    requires symbolic_node_ready(left), symbolic_node_ready(right),
    ensures symbolic_node_ready(out),
        forall|s: Seq<real>| #[trigger] qf_symbolic_eval(out.node,s) ==
            (qf_symbolic_eval(left.node,s) && qf_symbolic_eval(right.node,s)),
{
    if !left.is_wf || !right.is_wf {
        return QfPolyNodeVal {
            node: QFPolyFormula::Conj(Box::new(left.node), Box::new(right.node)),
            is_wf: false,
            const_val: None,
        };
    }
    match left.const_val {
        Some(false) => QfPolyNodeVal {
            node: symbolic_constant_formula(false),
            is_wf: true,
            const_val: Some(false),
        },
        Some(true) => right,
        None => match right.const_val {
            Some(false) => QfPolyNodeVal {
                node: symbolic_constant_formula(false),
                is_wf: true,
                const_val: Some(false),
            },
            Some(true) => left,
            None => QfPolyNodeVal {
                node: QFPolyFormula::Conj(Box::new(left.node), Box::new(right.node)),
                is_wf: true,
                const_val: None,
            },
        },
    }
}

#[verifier::spinoff_prover]
fn qf_poly_combine_disj(left: QfPolyNodeVal, right: QfPolyNodeVal) -> (out: QfPolyNodeVal)
    requires symbolic_node_ready(left), symbolic_node_ready(right),
    ensures symbolic_node_ready(out),
        forall|s: Seq<real>| #[trigger] qf_symbolic_eval(out.node,s) ==
            (qf_symbolic_eval(left.node,s) || qf_symbolic_eval(right.node,s)),
{
    if !left.is_wf || !right.is_wf {
        return QfPolyNodeVal {
            node: QFPolyFormula::Disj(Box::new(left.node), Box::new(right.node)),
            is_wf: false,
            const_val: None,
        };
    }
    match left.const_val {
        Some(true) => QfPolyNodeVal {
            node: symbolic_constant_formula(true),
            is_wf: true,
            const_val: Some(true),
        },
        Some(false) => right,
        None => match right.const_val {
            Some(true) => QfPolyNodeVal {
                node: symbolic_constant_formula(true),
                is_wf: true,
                const_val: Some(true),
            },
            Some(false) => left,
            None => QfPolyNodeVal {
                node: QFPolyFormula::Disj(Box::new(left.node), Box::new(right.node)),
                is_wf: true,
                const_val: None,
            },
        },
    }
}

} // verus!

impl QFPolyFormula {
    pub fn verum() -> Self {
        QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Const(ExactRat::zero()),
            Poly::Const(ExactRat::zero()),
        ))
    }

    pub fn falsum() -> Self {
        QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Lt,
            Poly::Const(ExactRat::zero()),
            Poly::Const(ExactRat::zero()),
        ))
    }

    pub fn from_bool(b: bool) -> Self {
        if b {
            Self::verum()
        } else {
            Self::falsum()
        }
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

    pub fn try_eval_const(&self) -> Option<bool> {
        if !self.all_rats_wf() {
            return None;
        }
        self.try_eval_const_wf()
    }

    fn try_eval_const_wf(&self) -> Option<bool> {
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            AfterConjLeft(&'a QFPolyFormula),
            ExitConj,
            AfterDisjLeft(&'a QFPolyFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Option<bool>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => vals.push(arith_atom_try_eval_const(a)),
                    QFPolyFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Disj(p, q) => {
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

    pub fn try_rename(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, RqcCollapseError>,
    ) -> Result<Self, RqcCollapseError> {
        qf_poly_try_rename(self, f)
    }

    pub fn substitute_opt(&self, sigma: &dyn Fn(VarId) -> Option<Poly>) -> Option<Self> {
        self.substitute_atoms_opt(&|a| subst_arith_atom_opt(a, sigma))
    }

    fn substitute_atoms_opt(&self, instantiate: &dyn Fn(&ArithAtom) -> Option<ArithAtom>) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QfPolyNodeVal> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => {
                        let s = instantiate(a)?;
                        let wf = s.all_rats_wf();
                        if wf {
                            if let Some(b) = arith_atom_try_eval_const(&s) {
                                vals.push(QfPolyNodeVal {
                                    node: Self::from_bool(b),
                                    is_wf: true,
                                    const_val: Some(b),
                                });
                                continue;
                            }
                        }
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::Atom(s),
                            is_wf: wf,
                            const_val: None,
                        });
                    }
                    QFPolyFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(qf_poly_combine_neg(p));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_poly_combine_conj(p, q));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_poly_combine_disj(p, q));
                }
            }
        }
        Some(vals.pop().unwrap().node)
    }

    pub fn substitute(&self, sigma: &dyn Fn(VarId) -> Poly) -> Self {
        self.substitute_opt(&|v| Some(sigma(v))).unwrap()
    }

    /// Checked single-variable substitution returning `None` if `self` or `repl`
    /// contains any non-well-formed rational constant (`den <= 0`).
    pub fn try_substitute(&self, var: VarId, repl: &Poly) -> Option<Self> {
        if !self.all_rats_wf() || !poly_all_consts_wf(repl) {
            return None;
        }
        Some(self.substitute(&|v| {
            if v == var {
                repl.clone()
            } else {
                Poly::Var(v)
            }
        }))
    }

    pub fn subst_zero(&self, z_poly: &Poly) -> Self {
        self.substitute(&|v| {
            if v == 0 {
                z_poly.clone()
            } else {
                Poly::Var(v - 1)
            }
        })
    }

    /// Checked `Var(0)` substitution returning `None` if `self` or `z_poly`
    /// contains any non-well-formed rational constant (`den <= 0`).
    pub fn try_subst_zero(&self, z_poly: &Poly) -> Option<Self> {
        if !self.all_rats_wf() || !poly_all_consts_wf(z_poly) {
            return None;
        }
        Some(self.subst_zero(z_poly))
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFPolyFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => {
                        let diff = arith_atom_diff(a);
                        let lowered_diff = diff.lower_at(bound_idx)?;
                        vals.push(QFPolyFormula::Atom(ArithAtom::new(
                            a.op,
                            lowered_diff,
                            Poly::Const(ExactRat::zero()),
                        )));
                    }
                    QFPolyFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn to_qf_linear(&self) -> Option<QFLinearFormula> {
        if !self.all_rats_wf() {
            return None;
        }
        self.to_qf_linear_wf()
    }

    fn to_qf_linear_wf(&self) -> Option<QFLinearFormula> {
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => {
                        vals.push(QFLinearFormula::Atom(ConstAffineAtom::from_arith_atom(a)?));
                    }
                    QFPolyFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Disj(p, q) => {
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
        vals.pop()
    }

    pub fn from_qf_linear(f: &QFLinearFormula) -> Self {
        enum Op<'a> {
            Enter(&'a QFLinearFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<QfPolyNodeVal> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => {
                        let atom = ArithAtom {
                            op: a.op,
                            lhs: simplify_poly(&const_affine_to_poly(&a.lhs)),
                            rhs: simplify_poly(&const_affine_to_poly(&a.rhs)),
                        };
                        let wf = atom.all_rats_wf();
                        let cv = if wf { arith_atom_try_eval_const(&atom) } else { None };
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::Atom(atom),
                            is_wf: wf,
                            const_val: cv,
                        });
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
                    vals.push(qf_poly_combine_neg(p));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_poly_combine_conj(p, q));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(qf_poly_combine_disj(p, q));
                }
            }
        }
        vals.pop().unwrap().node
    }

    pub fn to_bool_nra_1d(&self) -> Option<BoolNRA> {
        if !self.all_rats_wf() {
            return None;
        }
        self.to_bool_nra_1d_wf()
    }

    fn to_bool_nra_1d_wf(&self) -> Option<BoolNRA> {
        checked_qf_to_onevar(self, arith_atom_diff)
    }

    fn atoms_of(&self) -> Vec<ArithAtom> {
        let mut out = Vec::new();
        self.collect_atoms(&mut out);
        out
    }

    fn collect_atoms(&self, out: &mut Vec<ArithAtom>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFPolyFormula::Atom(a) => out.push(a.clone()),
                QFPolyFormula::Neg(p) => stack.push(p),
                QFPolyFormula::Conj(p, q) | QFPolyFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    fn eval_from_offset(&self, signs: &[Sign3], off: &mut usize) -> bool {
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => {
                        let s = signs.get(*off).copied().unwrap_or(Sign3::Zero);
                        *off += 1;
                        vals.push(cmp_holds_sign(a.op, s));
                    }
                    QFPolyFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFPolyFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let b = vals.pop().unwrap();
                    vals.push(!b);
                }
                Op::ExitConj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a && b);
                }
                Op::ExitDisj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a || b);
                }
            }
        }
        vals.pop().unwrap()
    }

    pub fn all_rats_wf(&self) -> bool {
        nra_qf_wf_check(self)
    }

    /// Checked Stage B symbolic NRA elimination returning `Err` if any coefficient is non-well-formed.
    pub fn try_symbolic_elim_nra_1(&self) -> Result<Self, NraEvalError> {
        if !self.all_rats_wf() {
            return Err(NraEvalError::Compile(CompileError::MalformedInterval));
        }
        Ok(self.symbolic_elim_nra_1_checked())
    }

    /// Stage B symbolic NRA elimination of variable `0` (`CRV.QFPolyFormula.symbolicElimNra1`).
    /// Preserves non-well-formed formulas unchanged without panicking.
    pub fn symbolic_elim_nra_1(&self) -> Self {
        if !self.all_rats_wf() {
            return self.clone();
        }
        self.symbolic_elim_nra_1_checked()
    }

    fn symbolic_elim_nra_1_checked(&self) -> Self {
        if let Some(qf_lin) = self.to_qf_linear() {
            return Self::from_qf_linear(&qf_lin.symbolic_elim_1());
        }
        if let Some(b) = self.try_eval_const() {
            return Self::from_bool(b);
        }
        if let Some(bnra) = self.to_bool_nra_1d() {
            return Self::from_bool(
                nra_decide_1(&bnra).expect("bool_nra checked well-formed before symbolic QE"),
            );
        }
        elim_nra_node(self.clone(), &KnownSigns::default())
    }

    /// Multi-variable existential real quantifier elimination iterating `symbolic_elim_nra_1`.
    pub fn symbolic_elim_nra_many(&self, n: usize) -> Self {
        if !self.all_rats_wf() {
            return self.clone();
        }
        let mut cur = self.clone();
        for _ in 0..n {
            cur = cur.symbolic_elim_nra_1_checked();
        }
        cur
    }
}

// ============================================================================
// `ParamPoly` Operations & Guarded `(Active, Pending)` Cohen–Hörmander QE
// ============================================================================

impl ParamPoly {
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub fn from_coeffs(mut coeffs: Vec<Poly>) -> Self {
        for c in &mut coeffs {
            *c = simplify_poly(c);
        }
        while coeffs
            .last()
            .is_some_and(|c| c.poly_constant().is_some_and(|q| q.is_zero()))
        {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub fn all_rats_wf(&self) -> bool {
        self.coeffs.iter().all(poly_all_consts_wf)
    }

    fn preserve_all_malformed(&self, rhs: Option<&Self>) -> Option<Self> {
        let self_wf = self.all_rats_wf();
        let rhs_wf = rhs.is_none_or(Self::all_rats_wf);
        if self_wf && rhs_wf {
            return None;
        }
        let mut coeffs: Vec<Poly> = if !self_wf {
            self.coeffs.clone()
        } else {
            Vec::new()
        };
        if let Some(other) = rhs {
            for c in &other.coeffs {
                if !poly_all_consts_wf(c) {
                    let zero_wrapped =
                        Poly::Mul(Box::new(Poly::Const(ExactRat::zero())), Box::new(c.clone()));
                    if coeffs.is_empty() {
                        coeffs.push(zero_wrapped);
                    } else {
                        coeffs[0] = poly_add_s(coeffs[0].clone(), zero_wrapped);
                    }
                }
            }
        }
        if coeffs.is_empty() {
            return None;
        }
        Some(Self { coeffs })
    }

    /// Divide all outer polynomial coefficients by positive `max |coeff|` across terms.
    pub fn normalize_numeric_content(&self) -> Self {
        if self.coeffs.is_empty() || !self.all_rats_wf() {
            return if self.coeffs.is_empty() {
                Self::zero()
            } else {
                self.clone()
            };
        }
        enum NormEntry {
            Zero,
            Sparse(SparsePoly),
        }
        let mut sparse_coeffs = Vec::with_capacity(self.coeffs.len());
        let mut max_abs = ExactRat::zero();
        for c in &self.coeffs {
            if let Poly::Const(q) = c {
                if exact_rat_is_wf(q) && q.is_zero() {
                    sparse_coeffs.push(NormEntry::Zero);
                    continue;
                }
            }
            let Some(sp) = SparsePoly::from_poly(c) else {
                return self.clone();
            };
            let local_max = sp.max_abs_coeff();
            if max_abs.lt_rat(&local_max) {
                max_abs = local_max;
            }
            sparse_coeffs.push(NormEntry::Sparse(sp));
        }
        if max_abs.is_zero() || max_abs.eq_rat(&ExactRat::one()) {
            return self.clone();
        }
        let inv = ExactRat::one().div_checked(&max_abs).expect("max_abs > 0");
        let scaled = sparse_coeffs
            .into_iter()
            .map(|entry| match entry {
                NormEntry::Zero => Poly::Const(ExactRat::zero()),
                NormEntry::Sparse(sp) => sp.scale(&inv).to_poly(),
            })
            .collect();
        Self::from_coeffs(scaled)
    }

    pub fn to_poly_var0(&self) -> Result<Poly, RqcCollapseError> {
        let mut acc = Poly::Const(ExactRat::zero());
        let z = Poly::Var(0);
        for c in self.coeffs.iter().rev() {
            let c_lifted = simplify_poly(&poly_try_rename(c, &|v| checked_var_add(v, 1))?);
            acc = poly_add_s(poly_mul_s(acc, z.clone()), c_lifted);
        }
        Ok(simplify_poly(&acc))
    }

    fn rem_mod_const_lc(&self, divisor: &ParamPoly, lc_inv: &ExactRat) -> ParamPoly {
        let mut cur = self.clone();
        let inv_poly = Poly::Const(lc_inv.clone());
        while cur.coeffs.len() >= divisor.coeffs.len() && !cur.coeffs.is_empty() {
            let diff_deg = cur.coeffs.len() - divisor.coeffs.len();
            let q_coeff = simplify_poly(&poly_mul_s(
                inv_poly.clone(),
                cur.coeffs.last().unwrap().clone(),
            ));
            cur = cur
                .drop_last()
                .sub(&divisor.drop_last().smul(&q_coeff).mul_monomial(diff_deg))
                .normalize_numeric_content();
        }
        cur
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let a = self
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(|| Poly::Const(ExactRat::zero()));
            let b = rhs
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(|| Poly::Const(ExactRat::zero()));
            out.push(poly_add_s(a, b));
        }
        Self::from_coeffs(out)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let a = self
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(|| Poly::Const(ExactRat::zero()));
            let b = rhs
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(|| Poly::Const(ExactRat::zero()));
            out.push(poly_sub_s(a, b));
        }
        Self::from_coeffs(out)
    }

    pub fn smul(&self, c: &Poly) -> Self {
        if !self.all_rats_wf() || !poly_all_consts_wf(c) {
            return if self.coeffs.is_empty() {
                Self::from_coeffs(vec![c.clone()])
            } else {
                Self::from_coeffs(
                    self.coeffs
                        .iter()
                        .map(|a| poly_mul_s(c.clone(), a.clone()))
                        .collect(),
                )
            };
        }
        if c.poly_constant().is_some_and(|q| q.is_zero()) {
            return Self::zero();
        }
        Self::from_coeffs(
            self.coeffs
                .iter()
                .map(|a| poly_mul_s(c.clone(), a.clone()))
                .collect(),
        )
    }

    pub fn mul_monomial(&self, d: usize) -> Self {
        if self.coeffs.is_empty() || d == 0 {
            return self.clone();
        }
        let mut out = vec![Poly::Const(ExactRat::zero()); d];
        out.extend(self.coeffs.iter().cloned());
        Self { coeffs: out }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.coeffs.is_empty() {
            return if !rhs.all_rats_wf() {
                rhs.smul(&Poly::Const(ExactRat::zero()))
            } else {
                Self::zero()
            };
        }
        if rhs.coeffs.is_empty() {
            return if !self.all_rats_wf() {
                self.smul(&Poly::Const(ExactRat::zero()))
            } else {
                Self::zero()
            };
        }
        let mut out = vec![Poly::Const(ExactRat::zero()); self.coeffs.len() + rhs.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            for (j, b) in rhs.coeffs.iter().enumerate() {
                let prod = poly_mul_s(a.clone(), b.clone());
                out[i + j] = poly_add_s(out[i + j].clone(), prod);
            }
        }
        Self::from_coeffs(out)
    }

    /// Expand a multivariate `Poly` in `Var(0)` with outer variables shifted down by 1.
    pub fn from_poly_var0(p: &Poly) -> Self {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<ParamPoly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(ParamPoly::from_coeffs(vec![Poly::Const(q.clone())])),
                    Poly::Var(0) => vals.push(ParamPoly::from_coeffs(vec![
                        Poly::Const(ExactRat::zero()),
                        Poly::Const(ExactRat::one()),
                    ])),
                    Poly::Var(k) => vals.push(ParamPoly::from_coeffs(vec![Poly::Var(*k - 1)])),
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
        vals.pop().unwrap().normalize_numeric_content()
    }

    pub fn try_deriv(&self) -> Option<Self> {
        if !self.all_rats_wf() {
            return None;
        }
        Some(self.deriv())
    }

    pub fn deriv(&self) -> Self {
        let mut deriv_coeffs = if self.coeffs.len() > 1 {
            let mut v = Vec::with_capacity(self.coeffs.len() - 1);
            for (k, c) in self.coeffs.iter().enumerate().skip(1) {
                if k == 1 {
                    v.push(simplify_poly(c));
                } else {
                    v.push(poly_mul_s(
                        Poly::Const(ExactRat::from_i128(k as i128)),
                        c.clone(),
                    ));
                }
            }
            v
        } else {
            Vec::new()
        };
        let mut out = Self::from_coeffs(std::mem::take(&mut deriv_coeffs));
        if let Some(c0) = self.coeffs.first() {
            if !poly_all_consts_wf(c0) {
                let zero_c0 =
                    Poly::Mul(Box::new(Poly::Const(ExactRat::zero())), Box::new(c0.clone()));
                if out.coeffs.is_empty() {
                    out.coeffs.push(zero_c0);
                } else {
                    out.coeffs[0] = poly_add_s(out.coeffs[0].clone(), zero_c0);
                }
            }
        }
        out.normalize_numeric_content()
    }

    pub fn drop_last(&self) -> Self {
        if self.coeffs.is_empty() {
            return Self::zero();
        }
        let last = &self.coeffs[self.coeffs.len() - 1];
        let mut rem = Self::from_coeffs(self.coeffs[..self.coeffs.len() - 1].to_vec());
        if !poly_all_consts_wf(last) {
            let zero_last =
                Poly::Mul(Box::new(Poly::Const(ExactRat::zero())), Box::new(last.clone()));
            if rem.coeffs.is_empty() {
                rem.coeffs.push(zero_last);
            } else {
                rem.coeffs[0] = poly_add_s(rem.coeffs[0].clone(), zero_last);
            }
        }
        rem
    }

    pub fn pseudo_step(&self, divisor: &Self) -> Self {
        if let Some(malformed) = self.preserve_all_malformed(Some(divisor)) {
            return malformed;
        }
        if divisor.coeffs.is_empty() || divisor.coeffs.len() > self.coeffs.len() {
            return self.clone();
        }
        let a = self.coeffs.last().unwrap();
        let b = divisor.coeffs.last().unwrap();
        let d = self.coeffs.len() - divisor.coeffs.len();
        let lhs = self.drop_last().smul(b);
        let rhs = divisor.drop_last().smul(a).mul_monomial(d);
        lhs.sub(&rhs).normalize_numeric_content()
    }

    pub fn signed_pseudo_rem(&self, divisor: &Self) -> (Self, usize) {
        if let Some(malformed) = self.preserve_all_malformed(Some(divisor)) {
            return (malformed, 0);
        }
        if divisor.coeffs.is_empty() {
            return (self.clone(), 0);
        }
        let mut cur = self.clone();
        let mut k = 0usize;
        while cur.coeffs.len() >= divisor.coeffs.len() && !cur.coeffs.is_empty() {
            cur = cur.pseudo_step(divisor);
            k += 1;
        }
        (cur, k)
    }
}

#[derive(Debug, Clone)]
struct ParamEntry {
    poly: ParamPoly,
    lc_pos: bool,
}

#[derive(Debug, Clone, Copy)]
enum SlotLoc {
    Const(Sign3),
    Active(usize),
}

impl SlotLoc {
    fn eval(self, row: &[Sign3]) -> Sign3 {
        match self {
            SlotLoc::Const(s) => s,
            SlotLoc::Active(pos) => row.get(pos).copied().unwrap_or(Sign3::Zero),
        }
    }
}

fn sign_atom(p: Poly, s: Sign3) -> QFPolyFormula {
    let op = match s {
        Sign3::Neg => CmpOp::Lt,
        Sign3::Zero => CmpOp::Eq,
        Sign3::Pos => CmpOp::Gt,
    };
    QFPolyFormula::Atom(ArithAtom::new(op, p, Poly::Const(ExactRat::zero())))
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum SignCacheKey {
    Expanded(SignKey),
    Unexpanded(CanonicalAstKey),
}

#[derive(Debug, Clone, Default)]
struct KnownSigns {
    exact: BTreeMap<SignCacheKey, Sign3>,
    nonzero: BTreeSet<SignCacheKey>,
}

impl KnownSigns {
    fn lookup_exact(&self, p: &Poly) -> Option<Sign3> {
        match canonical_sign_key(p) {
            CanonicalSignKey::Constant(const_s) => Some(const_s),
            CanonicalSignKey::Normalized { key, flipped } => self
                .exact
                .get(&SignCacheKey::Expanded(key))
                .map(|&s| if flipped { s.neg_sign() } else { s }),
            CanonicalSignKey::Unexpanded(expr) => {
                self.exact.get(&SignCacheKey::Unexpanded(CanonicalAstKey(expr))).copied()
            }
        }
    }

    fn is_nonzero(&self, p: &Poly) -> bool {
        match canonical_sign_key(p) {
            CanonicalSignKey::Constant(s) => s != Sign3::Zero,
            CanonicalSignKey::Normalized { key, .. } => {
                let ck = SignCacheKey::Expanded(key);
                self.nonzero.contains(&ck)
                    || self.exact.get(&ck).is_some_and(|&s| s != Sign3::Zero)
            }
            CanonicalSignKey::Unexpanded(expr) => {
                let ck = SignCacheKey::Unexpanded(CanonicalAstKey(expr));
                self.nonzero.contains(&ck)
                    || self.exact.get(&ck).is_some_and(|&s| s != Sign3::Zero)
            }
        }
    }

    fn insert_exact(&mut self, p: &Poly, s: Sign3) -> bool {
        match canonical_sign_key(p) {
            CanonicalSignKey::Constant(cs) => cs == s,
            CanonicalSignKey::Normalized { key, flipped } => {
                let adj = if flipped { s.neg_sign() } else { s };
                let ck = SignCacheKey::Expanded(key);
                if let Some(&prev) = self.exact.get(&ck) {
                    if prev != adj {
                        return false;
                    }
                }
                if adj == Sign3::Zero && self.nonzero.contains(&ck) {
                    return false;
                }
                self.exact.insert(ck.clone(), adj);
                if adj != Sign3::Zero {
                    self.nonzero.insert(ck);
                }
                true
            }
            CanonicalSignKey::Unexpanded(expr) => {
                let ck = SignCacheKey::Unexpanded(CanonicalAstKey(expr));
                if let Some(&prev) = self.exact.get(&ck) {
                    if prev != s {
                        return false;
                    }
                }
                if s == Sign3::Zero && self.nonzero.contains(&ck) {
                    return false;
                }
                self.exact.insert(ck.clone(), s);
                if s != Sign3::Zero {
                    self.nonzero.insert(ck);
                }
                true
            }
        }
    }

    fn insert_nonzero(&mut self, p: &Poly) -> bool {
        match canonical_sign_key(p) {
            CanonicalSignKey::Constant(cs) => cs != Sign3::Zero,
            CanonicalSignKey::Normalized { key, .. } => {
                let ck = SignCacheKey::Expanded(key);
                if self.exact.get(&ck) == Some(&Sign3::Zero) {
                    return false;
                }
                self.nonzero.insert(ck);
                true
            }
            CanonicalSignKey::Unexpanded(expr) => {
                let ck = SignCacheKey::Unexpanded(CanonicalAstKey(expr));
                if self.exact.get(&ck) == Some(&Sign3::Zero) {
                    return false;
                }
                self.nonzero.insert(ck);
                true
            }
        }
    }
}

fn combine_two(
    c1: QFPolyFormula,
    c2: QFPolyFormula,
    v1: QFPolyFormula,
    v2: QFPolyFormula,
) -> QFPolyFormula {
    if v1 == v2 {
        return v1;
    }
    match (v1.try_eval_const(), v2.try_eval_const()) {
        (Some(false), _) => return qf_poly_conj(c2, v2),
        (_, Some(false)) => return qf_poly_conj(c1, v1),
        (Some(true), Some(true)) => return QFPolyFormula::verum(),
        (Some(true), _) => return qf_poly_disj(c1, v2),
        (_, Some(true)) => return qf_poly_disj(v1, c2),
        _ => {}
    }
    qf_poly_disj(qf_poly_conj(c1, v1), qf_poly_conj(c2, v2))
}

fn combine_sign_split(
    p: &Poly,
    p_nonzero: bool,
    f_neg: QFPolyFormula,
    f_zero: QFPolyFormula,
    f_pos: QFPolyFormula,
) -> QFPolyFormula {
    if p_nonzero {
        return combine_two(
            sign_atom(p.clone(), Sign3::Neg),
            sign_atom(p.clone(), Sign3::Pos),
            f_neg,
            f_pos,
        );
    }
    if f_neg == f_zero && f_zero == f_pos {
        return f_neg;
    }
    if f_neg == f_zero {
        return combine_two(
            poly_cmp_zero(CmpOp::Le, p.clone()),
            poly_cmp_zero(CmpOp::Gt, p.clone()),
            f_neg,
            f_pos,
        );
    }
    if f_zero == f_pos {
        return combine_two(
            poly_cmp_zero(CmpOp::Lt, p.clone()),
            poly_cmp_zero(CmpOp::Ge, p.clone()),
            f_neg,
            f_pos,
        );
    }
    if f_neg == f_pos {
        return combine_two(
            qf_poly_neg(poly_eq_zero(p.clone())),
            poly_eq_zero(p.clone()),
            f_neg,
            f_zero,
        );
    }
    poly_or_all([
        qf_poly_conj(sign_atom(p.clone(), Sign3::Neg), f_neg),
        qf_poly_conj(sign_atom(p.clone(), Sign3::Zero), f_zero),
        qf_poly_conj(sign_atom(p.clone(), Sign3::Pos), f_pos),
    ])
}

#[derive(Debug, Clone, Copy)]
enum RemSlotRef {
    ConstZero,
    SEntry(usize),
    UniqueRem(usize),
}

#[derive(Clone)]
struct HormanderLiftFrame {
    idx: usize,
    deg_p_even: bool,
    p_lc_pos: bool,
    q_len: usize,
    dp_len: usize,
    s_lc_pos: Vec<bool>,
    rem_refs: Vec<RemSlotRef>,
    rems_steps: Vec<usize>,
    br_locs: Vec<SlotLoc>,
}

impl HormanderLiftFrame {
    fn lift(&self, tbl_next: &[Vec<Sign3>]) -> Vec<Vec<Sign3>> {
        let s_len = self.s_lc_pos.len();
        let proj_q = |row: &[Sign3]| -> Vec<Sign3> { row[..self.q_len].to_vec() };
        let proj_dp = |row: &[Sign3]| -> Sign3 {
            if self.dp_len >= 2 {
                row.get(self.q_len).copied().unwrap_or(Sign3::Zero)
            } else if self.p_lc_pos {
                Sign3::Pos
            } else {
                Sign3::Neg
            }
        };
        let proj_s = |row: &[Sign3]| -> Vec<Sign3> { row[..s_len].to_vec() };
        let eval_p_at_root = |j: usize, row: &[Sign3]| -> Sign3 {
            let (Some(&lc_pos), Some(&r_ref), Some(&rem_steps)) = (
                self.s_lc_pos.get(j),
                self.rem_refs.get(j),
                self.rems_steps.get(j),
            ) else {
                return Sign3::Zero;
            };
            let rem_sign = match r_ref {
                RemSlotRef::ConstZero => Sign3::Zero,
                RemSlotRef::SEntry(m) => row.get(m).copied().unwrap_or(Sign3::Zero),
                RemSlotRef::UniqueRem(u) => self
                    .br_locs
                    .get(u)
                    .map_or(Sign3::Zero, |loc| loc.eval(row)),
            };
            let lc_sign = if lc_pos { Sign3::Pos } else { Sign3::Neg };
            lc_sign.pow_sign(rem_steps).mul_sign(rem_sign)
        };
        split_insert_table(
            self.idx,
            self.deg_p_even,
            self.p_lc_pos,
            tbl_next,
            &proj_q,
            &proj_dp,
            &proj_s,
            &eval_p_at_root,
        )
    }
}

struct LiftNode {
    frame: HormanderLiftFrame,
    prev: LiftChain,
}

#[derive(Clone)]
struct LiftChain(Option<std::rc::Rc<LiftNode>>);

impl Drop for LiftChain {
    fn drop(&mut self) {
        let mut cur = self.0.take();
        while let Some(rc) = cur {
            match std::rc::Rc::try_unwrap(rc) {
                Ok(mut node) => {
                    cur = node.prev.0.take();
                }
                Err(_) => break,
            }
        }
    }
}

fn eval_lifted_leaf(
    phi: &QFPolyFormula,
    top_locs: &[SlotLoc],
    lift_chain: &LiftChain,
    base_tbl: Vec<Vec<Sign3>>,
) -> QFPolyFormula {
    let mut tbl = base_tbl;
    let mut cur = lift_chain.0.as_deref();
    while let Some(node) = cur {
        tbl = node.frame.lift(&tbl);
        cur = node.prev.0.as_deref();
    }
    let holds = tbl.iter().any(|row| {
        let mapped_row: Vec<Sign3> = top_locs.iter().map(|loc| loc.eval(row)).collect();
        let mut off = 0usize;
        phi.eval_from_offset(&mapped_row, &mut off)
    });
    QFPolyFormula::from_bool(holds)
}

fn build_linear_root_table(blocks: &[Vec<usize>], active: &[ParamEntry]) -> Vec<Vec<Sign3>> {
    let mut root_block_of = vec![0usize; active.len()];
    for (b_idx, blk) in blocks.iter().enumerate() {
        for &entry_idx in blk {
            root_block_of[entry_idx] = b_idx;
        }
    }
    let t = blocks.len();
    let mut tbl = Vec::with_capacity(2 * t + 1);
    for cell in 0..(2 * t + 1) {
        let mut row = Vec::with_capacity(active.len());
        let is_point = cell % 2 == 1;
        let m = cell / 2;
        for j in 0..active.len() {
            let b = root_block_of[j];
            let s_pos = if active[j].lc_pos { Sign3::Pos } else { Sign3::Neg };
            let s = if is_point {
                if b == m {
                    Sign3::Zero
                } else if b < m {
                    s_pos
                } else {
                    s_pos.neg_sign()
                }
            } else if b < m {
                s_pos
            } else {
                s_pos.neg_sign()
            };
            row.push(s);
        }
        tbl.push(row);
    }
    tbl
}

#[derive(Clone)]
enum StratifyCont {
    RootTop,
    HormanderStep {
        idx: usize,
        deg_p_even: bool,
        p_lc_pos: bool,
        q_len: usize,
        dp_len: usize,
        s_entries: Vec<ParamEntry>,
        rem_refs: Vec<RemSlotRef>,
        rems_steps: Vec<usize>,
        top_locs: Vec<SlotLoc>,
        parent_chain: LiftChain,
    },
}

enum HormanderSatTask {
    ConstBool(bool),
    CombineSignSplit {
        split_poly: Poly,
        nonzero: bool,
    },
    Stratify {
        known: KnownSigns,
        base_len: usize,
        todo: Vec<ParamPoly>,
        todo_idx: usize,
        acc_active: Vec<ParamEntry>,
        acc_locs: Vec<SlotLoc>,
        cont: StratifyCont,
    },
    HormanderActive {
        known: KnownSigns,
        active: Vec<ParamEntry>,
        top_locs: Vec<SlotLoc>,
        lift_chain: LiftChain,
    },
    InsertLinear {
        idx: usize,
        pos: usize,
        blocks: Vec<Vec<usize>>,
        known: KnownSigns,
        active: Vec<ParamEntry>,
        top_locs: Vec<SlotLoc>,
        lift_chain: LiftChain,
    },
}

fn elim_nra_core_iter(
    phi: &QFPolyFormula,
    init_known: &KnownSigns,
    ps: Vec<ParamPoly>,
) -> QFPolyFormula {
    let mut tasks = vec![HormanderSatTask::Stratify {
        known: init_known.clone(),
        base_len: 0,
        todo: ps,
        todo_idx: 0,
        acc_active: Vec::new(),
        acc_locs: Vec::new(),
        cont: StratifyCont::RootTop,
    }];
    let mut vals: Vec<QFPolyFormula> = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            HormanderSatTask::ConstBool(b) => vals.push(QFPolyFormula::from_bool(b)),
            HormanderSatTask::CombineSignSplit {
                split_poly,
                nonzero,
            } => {
                if nonzero {
                    let r_pos = vals.pop().unwrap();
                    let r_neg = vals.pop().unwrap();
                    vals.push(combine_sign_split(
                        &split_poly,
                        true,
                        r_neg,
                        QFPolyFormula::falsum(),
                        r_pos,
                    ));
                } else {
                    let r_pos = vals.pop().unwrap();
                    let r_zero = vals.pop().unwrap();
                    let r_neg = vals.pop().unwrap();
                    vals.push(combine_sign_split(
                        &split_poly,
                        false,
                        r_neg,
                        r_zero,
                        r_pos,
                    ));
                }
            }
            HormanderSatTask::Stratify {
                known,
                mut base_len,
                mut todo,
                mut todo_idx,
                mut acc_active,
                mut acc_locs,
                cont,
            } => {
                loop {
                    if todo_idx >= todo.len() {
                        match cont {
                            StratifyCont::RootTop => {
                                tasks.push(HormanderSatTask::HormanderActive {
                                    known,
                                    active: acc_active,
                                    top_locs: acc_locs,
                                    lift_chain: LiftChain(None),
                                });
                            }
                            StratifyCont::HormanderStep {
                                idx,
                                deg_p_even,
                                p_lc_pos,
                                q_len,
                                dp_len,
                                s_entries,
                                rem_refs,
                                rems_steps,
                                top_locs,
                                parent_chain,
                            } => {
                                let s_lc_pos = s_entries.iter().map(|e| e.lc_pos).collect();
                                let mut l_next = s_entries;
                                l_next.extend(acc_active);
                                let frame = HormanderLiftFrame {
                                    idx,
                                    deg_p_even,
                                    p_lc_pos,
                                    q_len,
                                    dp_len,
                                    s_lc_pos,
                                    rem_refs,
                                    rems_steps,
                                    br_locs: acc_locs,
                                };
                                let lift_chain = LiftChain(Some(std::rc::Rc::new(LiftNode {
                                    frame,
                                    prev: parent_chain,
                                })));
                                tasks.push(HormanderSatTask::HormanderActive {
                                    known,
                                    active: l_next,
                                    top_locs,
                                    lift_chain,
                                });
                            }
                        }
                        break;
                    }

                    if todo[todo_idx].coeffs.is_empty() {
                        acc_locs.push(SlotLoc::Const(Sign3::Zero));
                        todo_idx += 1;
                        continue;
                    }

                    if todo[todo_idx].coeffs.len() == 1 {
                        let c = &todo[todo_idx].coeffs[0];
                        if let Some(s) = known.lookup_exact(c) {
                            acc_locs.push(SlotLoc::Const(s));
                            todo_idx += 1;
                            continue;
                        }
                        let c_nz = known.is_nonzero(c);
                        let c_owned = c.clone();
                        let tail = todo[todo_idx + 1..].to_vec();
                        tasks.push(HormanderSatTask::CombineSignSplit {
                            split_poly: c_owned.clone(),
                            nonzero: c_nz,
                        });
                        let push_const = |tasks: &mut Vec<HormanderSatTask>, s: Sign3| {
                            let mut nk = known.clone();
                            if !nk.insert_exact(&c_owned, s) {
                                tasks.push(HormanderSatTask::ConstBool(false));
                            } else {
                                let mut nl = acc_locs.clone();
                                nl.push(SlotLoc::Const(s));
                                tasks.push(HormanderSatTask::Stratify {
                                    known: nk,
                                    base_len,
                                    todo: tail.clone(),
                                    todo_idx: 0,
                                    acc_active: acc_active.clone(),
                                    acc_locs: nl,
                                    cont: cont.clone(),
                                });
                            }
                        };
                        push_const(&mut tasks, Sign3::Pos);
                        if !c_nz {
                            push_const(&mut tasks, Sign3::Zero);
                        }
                        push_const(&mut tasks, Sign3::Neg);
                        break;
                    }

                    let lc = todo[todo_idx].coeffs.last().unwrap();
                    if let Some(known_s) = known.lookup_exact(lc) {
                        match known_s {
                            Sign3::Zero => {
                                todo[todo_idx] = todo[todo_idx].drop_last();
                                continue;
                            }
                            Sign3::Neg | Sign3::Pos => {
                                acc_active.push(ParamEntry {
                                    poly: todo[todo_idx].clone(),
                                    lc_pos: known_s == Sign3::Pos,
                                });
                                acc_locs.push(SlotLoc::Active(base_len));
                                base_len += 1;
                                todo_idx += 1;
                                continue;
                            }
                        }
                    }

                    let lc_nz = known.is_nonzero(lc);
                    let lc_owned = lc.clone();
                    let head = todo[todo_idx].clone();
                    let tail = todo[todo_idx + 1..].to_vec();
                    tasks.push(HormanderSatTask::CombineSignSplit {
                        split_poly: lc_owned.clone(),
                        nonzero: lc_nz,
                    });

                    let push_nz = |tasks: &mut Vec<HormanderSatTask>, s: Sign3, lc_pos: bool| {
                        let mut ks = known.clone();
                        if !ks.insert_exact(&lc_owned, s) {
                            tasks.push(HormanderSatTask::ConstBool(false));
                        } else {
                            let mut na = acc_active.clone();
                            na.push(ParamEntry {
                                poly: head.clone(),
                                lc_pos,
                            });
                            let mut nl = acc_locs.clone();
                            nl.push(SlotLoc::Active(base_len));
                            tasks.push(HormanderSatTask::Stratify {
                                known: ks,
                                base_len: base_len + 1,
                                todo: tail.clone(),
                                todo_idx: 0,
                                acc_active: na,
                                acc_locs: nl,
                                cont: cont.clone(),
                            });
                        }
                    };
                    push_nz(&mut tasks, Sign3::Pos, true);
                    if !lc_nz {
                        let mut k0 = known.clone();
                        if !k0.insert_exact(&lc_owned, Sign3::Zero) {
                            tasks.push(HormanderSatTask::ConstBool(false));
                        } else {
                            let mut dropped = Vec::with_capacity(tail.len() + 1);
                            dropped.push(head.drop_last());
                            dropped.extend(tail.iter().cloned());
                            tasks.push(HormanderSatTask::Stratify {
                                known: k0,
                                base_len,
                                todo: dropped,
                                todo_idx: 0,
                                acc_active: acc_active.clone(),
                                acc_locs: acc_locs.clone(),
                                cont: cont.clone(),
                            });
                        }
                    }
                    push_nz(&mut tasks, Sign3::Neg, false);
                    break;
                }
            }
            HormanderSatTask::HormanderActive {
                known,
                active,
                top_locs,
                lift_chain,
            } => {
                if active.is_empty() {
                    vals.push(eval_lifted_leaf(
                        phi,
                        &top_locs,
                        &lift_chain,
                        vec![Vec::new()],
                    ));
                    continue;
                }
                let max_len = active.iter().map(|e| e.poly.coeffs.len()).max().unwrap_or(0);
                if max_len < 2 {
                    let tbl = vec![vec![Sign3::Zero; active.len()]];
                    vals.push(eval_lifted_leaf(phi, &top_locs, &lift_chain, tbl));
                    continue;
                }
                if max_len == 2 && active.iter().all(|e| e.poly.coeffs.len() == 2) {
                    if active.len() == 1 {
                        let s_pos = if active[0].lc_pos {
                            Sign3::Pos
                        } else {
                            Sign3::Neg
                        };
                        let tbl = vec![vec![s_pos.neg_sign()], vec![Sign3::Zero], vec![s_pos]];
                        vals.push(eval_lifted_leaf(phi, &top_locs, &lift_chain, tbl));
                    } else {
                        tasks.push(HormanderSatTask::InsertLinear {
                            idx: 1,
                            pos: 0,
                            blocks: vec![vec![0]],
                            known,
                            active,
                            top_locs,
                            lift_chain,
                        });
                    }
                    continue;
                }

                let idx = active
                    .iter()
                    .position(|e| e.poly.coeffs.len() == max_len)
                    .expect("max_len element exists");
                let p_entry = active[idx].clone();
                let mut q_entries = Vec::with_capacity(active.len() - 1);
                for (i, item) in active.into_iter().enumerate() {
                    if i != idx {
                        q_entries.push(item);
                    }
                }
                let q_len = q_entries.len();

                let dp = p_entry.poly.deriv();
                let dp_len = dp.coeffs.len();
                let mut s_entries = q_entries;
                if dp_len >= 2 {
                    s_entries.push(ParamEntry {
                        poly: dp,
                        lc_pos: p_entry.lc_pos,
                    });
                }

                let mut rems_steps = Vec::with_capacity(s_entries.len());
                let mut unique_rems: Vec<ParamPoly> = Vec::new();
                let mut rem_refs: Vec<RemSlotRef> = Vec::with_capacity(s_entries.len());
                for s_entry in &s_entries {
                    let (r, steps) = if s_entry.poly.coeffs.len() >= 2 {
                        p_entry.poly.signed_pseudo_rem(&s_entry.poly)
                    } else {
                        (ParamPoly::zero(), 0)
                    };
                    if r.coeffs.is_empty() {
                        rem_refs.push(RemSlotRef::ConstZero);
                    } else if let Some(s_pos) = s_entries.iter().position(|e| e.poly == r) {
                        rem_refs.push(RemSlotRef::SEntry(s_pos));
                    } else if let Some(u_pos) = unique_rems.iter().position(|u| *u == r) {
                        rem_refs.push(RemSlotRef::UniqueRem(u_pos));
                    } else {
                        let u_pos = unique_rems.len();
                        unique_rems.push(r);
                        rem_refs.push(RemSlotRef::UniqueRem(u_pos));
                    }
                    rems_steps.push(steps);
                }

                let deg_p_even = (p_entry.poly.coeffs.len() - 1) % 2 == 0;
                let base_len = s_entries.len();
                tasks.push(HormanderSatTask::Stratify {
                    known,
                    base_len,
                    todo: unique_rems,
                    todo_idx: 0,
                    acc_active: Vec::new(),
                    acc_locs: Vec::new(),
                    cont: StratifyCont::HormanderStep {
                        idx,
                        deg_p_even,
                        p_lc_pos: p_entry.lc_pos,
                        q_len,
                        dp_len,
                        s_entries,
                        rem_refs,
                        rems_steps,
                        top_locs,
                        parent_chain: lift_chain,
                    },
                });
            }
            HormanderSatTask::InsertLinear {
                mut idx,
                mut pos,
                mut blocks,
                known,
                active,
                top_locs,
                lift_chain,
            } => {
                loop {
                    if idx == active.len() {
                        let tbl = build_linear_root_table(&blocks, &active);
                        vals.push(eval_lifted_leaf(phi, &top_locs, &lift_chain, tbl));
                        break;
                    }
                    if pos == blocks.len() {
                        blocks.push(vec![idx]);
                        idx += 1;
                        pos = 0;
                        continue;
                    }

                    let rep = blocks[pos][0];
                    let b_i = &active[idx].poly.coeffs[0];
                    let a_i = &active[idx].poly.coeffs[1];
                    let b_r = &active[rep].poly.coeffs[0];
                    let a_r = &active[rep].poly.coeffs[1];
                    let diff = poly_sub_s(
                        poly_mul_s(a_i.clone(), b_r.clone()),
                        poly_mul_s(a_r.clone(), b_i.clone()),
                    );
                    let flip = active[idx].lc_pos != active[rep].lc_pos;

                    if let Some(known_s) = known.lookup_exact(&diff) {
                        let rel = if flip { known_s.neg_sign() } else { known_s };
                        match rel {
                            Sign3::Neg => {
                                blocks.insert(pos, vec![idx]);
                                idx += 1;
                                pos = 0;
                            }
                            Sign3::Zero => {
                                blocks[pos].push(idx);
                                idx += 1;
                                pos = 0;
                            }
                            Sign3::Pos => {
                                pos += 1;
                            }
                        }
                        continue;
                    }

                    let diff_nz = known.is_nonzero(&diff);
                    tasks.push(HormanderSatTask::CombineSignSplit {
                        split_poly: diff.clone(),
                        nonzero: diff_nz,
                    });
                    let push_lin = |tasks: &mut Vec<HormanderSatTask>, s_diff: Sign3| {
                        let mut nk = known.clone();
                        if !nk.insert_exact(&diff, s_diff) {
                            tasks.push(HormanderSatTask::ConstBool(false));
                            return;
                        }
                        let rel = if flip { s_diff.neg_sign() } else { s_diff };
                        match rel {
                            Sign3::Neg => {
                                let mut nb = blocks.clone();
                                nb.insert(pos, vec![idx]);
                                tasks.push(HormanderSatTask::InsertLinear {
                                    idx: idx + 1,
                                    pos: 0,
                                    blocks: nb,
                                    known: nk,
                                    active: active.clone(),
                                    top_locs: top_locs.clone(),
                                    lift_chain: lift_chain.clone(),
                                });
                            }
                            Sign3::Zero => {
                                let mut nb = blocks.clone();
                                nb[pos].push(idx);
                                tasks.push(HormanderSatTask::InsertLinear {
                                    idx: idx + 1,
                                    pos: 0,
                                    blocks: nb,
                                    known: nk,
                                    active: active.clone(),
                                    top_locs: top_locs.clone(),
                                    lift_chain: lift_chain.clone(),
                                });
                            }
                            Sign3::Pos => {
                                tasks.push(HormanderSatTask::InsertLinear {
                                    idx,
                                    pos: pos + 1,
                                    blocks: blocks.clone(),
                                    known: nk,
                                    active: active.clone(),
                                    top_locs: top_locs.clone(),
                                    lift_chain: lift_chain.clone(),
                                });
                            }
                        }
                    };
                    push_lin(&mut tasks, Sign3::Pos);
                    if !diff_nz {
                        push_lin(&mut tasks, Sign3::Zero);
                    }
                    push_lin(&mut tasks, Sign3::Neg);
                    break;
                }
            }
        }
    }

    debug_assert_eq!(vals.len(), 1);
    vals.pop().unwrap()
}

fn try_extract_var0_const_eq(f: &QFPolyFormula) -> Option<Poly> {
    let QFPolyFormula::Atom(a) = f else {
        return None;
    };
    if a.op != CmpOp::Eq {
        return None;
    }
    let diff = arith_atom_diff(a);
    let pp = ParamPoly::from_poly_var0(&diff);
    if pp.coeffs.len() != 2 {
        return None;
    }
    let c1 = pp.coeffs[1].poly_constant()?;
    if c1.is_zero() {
        return None;
    }
    let inv = ExactRat::one().div_checked(&c1)?;
    Some(simplify_poly(&poly_mul_s(
        Poly::Const(inv.neg()),
        pp.coeffs[0].clone(),
    )))
}

fn atom_subst_zero_fraction(a: &ArithAtom, num: &Poly, den: &Poly) -> ArithAtom {
    let diff = arith_atom_diff(a);
    let pp = ParamPoly::from_poly_var0(&diff);
    if pp.coeffs.is_empty() {
        return ArithAtom::new(
            a.op,
            Poly::Const(ExactRat::zero()),
            Poly::Const(ExactRat::zero()),
        );
    }
    if pp.coeffs.len() == 1 {
        return ArithAtom::new(a.op, pp.coeffs[0].clone(), Poly::Const(ExactRat::zero()));
    }
    let d = pp.coeffs.len() - 1;
    let m = if d % 2 == 0 { d } else { d + 1 };
    let mut num_pows = Vec::with_capacity(d + 1);
    num_pows.push(Poly::Const(ExactRat::one()));
    for k in 0..d {
        num_pows.push(simplify_poly(&poly_mul_s(num_pows[k].clone(), num.clone())));
    }
    let mut den_pows = Vec::with_capacity(m + 1);
    den_pows.push(Poly::Const(ExactRat::one()));
    for k in 0..m {
        den_pows.push(simplify_poly(&poly_mul_s(den_pows[k].clone(), den.clone())));
    }
    let mut acc = Poly::Const(ExactRat::zero());
    for k in 0..=d {
        let term = poly_mul_s(
            pp.coeffs[k].clone(),
            poly_mul_s(num_pows[k].clone(), den_pows[m - k].clone()),
        );
        acc = poly_add_s(acc, term);
    }
    ArithAtom::new(a.op, simplify_poly(&acc), Poly::Const(ExactRat::zero()))
}

fn qf_subst_zero_fraction(f: &QFPolyFormula, num: &Poly, den: &Poly) -> QFPolyFormula {
    enum Op<'a> {
        Enter(&'a QFPolyFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<QfPolyNodeVal> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                QFPolyFormula::Atom(a) => {
                    let sa = atom_subst_zero_fraction(a, num, den);
                    let wf = sa.all_rats_wf();
                    if wf {
                        if let Some(b) = arith_atom_try_eval_const(&sa) {
                            vals.push(QfPolyNodeVal {
                                node: QFPolyFormula::from_bool(b),
                                is_wf: true,
                                const_val: Some(b),
                            });
                            continue;
                        }
                    }
                    vals.push(QfPolyNodeVal {
                        node: QFPolyFormula::Atom(sa),
                        is_wf: wf,
                        const_val: None,
                    });
                }
                QFPolyFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_neg(p));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_conj(p, q));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_disj(p, q));
            }
        }
    }
    vals.pop().unwrap().node
}

fn try_extract_var0_known_nonzero_linear_eq(
    f: &QFPolyFormula,
    known: &KnownSigns,
) -> Option<(Poly, Poly)> {
    let QFPolyFormula::Atom(a) = f else {
        return None;
    };
    if a.op != CmpOp::Eq {
        return None;
    }
    let diff = arith_atom_diff(a);
    let pp = ParamPoly::from_poly_var0(&diff);
    if pp.coeffs.len() != 2 || !known.is_nonzero(&pp.coeffs[1]) {
        return None;
    }
    let neg_c0 = simplify_poly(&poly_mul_s(
        Poly::Const(ExactRat::from_i64(-1)),
        pp.coeffs[0].clone(),
    ));
    Some((neg_c0, pp.coeffs[1].clone()))
}

fn extract_known_signs_from_conj(f: &QFPolyFormula, known: &mut KnownSigns) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            QFPolyFormula::Conj(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            QFPolyFormula::Atom(a) => {
                let s = match a.op {
                    CmpOp::Eq => Sign3::Zero,
                    CmpOp::Lt => Sign3::Neg,
                    CmpOp::Gt => Sign3::Pos,
                    _ => continue,
                };
                if !known.insert_exact(&arith_atom_diff(a), s) {
                    return false;
                }
            }
            QFPolyFormula::Neg(inner) => {
                let QFPolyFormula::Atom(a) = inner.as_ref() else {
                    continue;
                };
                let diff = arith_atom_diff(a);
                let ok = match a.op {
                    CmpOp::Eq => known.insert_nonzero(&diff),
                    CmpOp::Le => known.insert_exact(&diff, Sign3::Pos),
                    CmpOp::Ge => known.insert_exact(&diff, Sign3::Neg),
                    _ => true,
                };
                if !ok {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn elim_nra_core(phi: &QFPolyFormula, init_known: &KnownSigns) -> QFPolyFormula {
    if let Some(b) = phi.try_eval_const() {
        return QFPolyFormula::from_bool(b);
    }
    if let Some(bnra) = phi.to_bool_nra_1d() {
        return QFPolyFormula::from_bool(
            nra_decide_1(&bnra).expect("bool_nra checked well-formed before elim_nra_core"),
        );
    }
    let atoms = phi.atoms_of();
    let ps: Vec<ParamPoly> = atoms
        .iter()
        .map(|a| ParamPoly::from_poly_var0(&arith_atom_diff(a)))
        .collect();
    elim_nra_core_iter(phi, init_known, ps)
}

fn find_const_lc_eq_divisor(factors: &[QFPolyFormula]) -> Option<(usize, ParamPoly, ExactRat)> {
    let mut best: Option<(usize, ParamPoly, ExactRat)> = None;
    for (idx, f) in factors.iter().enumerate() {
        let QFPolyFormula::Atom(a) = f else {
            continue;
        };
        if a.op != CmpOp::Eq {
            continue;
        }
        let pp = ParamPoly::from_poly_var0(&arith_atom_diff(a));
        if pp.coeffs.len() < 3 {
            continue;
        }
        let Some(lc) = pp.coeffs.last().unwrap().poly_constant() else {
            continue;
        };
        if lc.is_zero() {
            continue;
        }
        let inv = ExactRat::one().div_checked(&lc)?;
        let len = pp.coeffs.len();
        if best.as_ref().is_none_or(|(_, bp, _)| len < bp.coeffs.len()) {
            best = Some((idx, pp, inv));
        }
    }
    best
}

fn qf_reduce_mod_const_lc(
    f: &QFPolyFormula,
    divisor: &ParamPoly,
    lc_inv: &ExactRat,
) -> (QFPolyFormula, bool) {
    enum Op<'a> {
        Enter(&'a QFPolyFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<(QfPolyNodeVal, bool)> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                QFPolyFormula::Atom(a) => {
                    let pp = ParamPoly::from_poly_var0(&arith_atom_diff(a));
                    if pp.coeffs.len() < divisor.coeffs.len() {
                        let wf = a.all_rats_wf();
                        let cv = if wf { arith_atom_try_eval_const(a) } else { None };
                        vals.push((
                            QfPolyNodeVal {
                                node: QFPolyFormula::Atom(a.clone()),
                                is_wf: wf,
                                const_val: cv,
                            },
                            false,
                        ));
                        continue;
                    }
                    let rem = pp.rem_mod_const_lc(divisor, lc_inv);
                    let Ok(rem_poly) = rem.to_poly_var0() else {
                        let wf = a.all_rats_wf();
                        let cv = if wf { arith_atom_try_eval_const(a) } else { None };
                        vals.push((
                            QfPolyNodeVal {
                                node: QFPolyFormula::Atom(a.clone()),
                                is_wf: wf,
                                const_val: cv,
                            },
                            false,
                        ));
                        continue;
                    };
                    let red = ArithAtom::new(a.op, rem_poly, Poly::Const(ExactRat::zero()));
                    let wf = red.all_rats_wf();
                    let cv = if wf { arith_atom_try_eval_const(&red) } else { None };
                    let out = match cv {
                        Some(b) => QFPolyFormula::from_bool(b),
                        None => QFPolyFormula::Atom(red),
                    };
                    vals.push((
                        QfPolyNodeVal {
                            node: out,
                            is_wf: wf,
                            const_val: cv,
                        },
                        true,
                    ));
                }
                QFPolyFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let (p, ch) = vals.pop().unwrap();
                vals.push((qf_poly_combine_neg(p), ch));
            }
            Op::ExitConj => {
                let (q, cq) = vals.pop().unwrap();
                let (p, cp) = vals.pop().unwrap();
                vals.push((qf_poly_combine_conj(p, q), cp || cq));
            }
            Op::ExitDisj => {
                let (q, cq) = vals.pop().unwrap();
                let (p, cp) = vals.pop().unwrap();
                vals.push((qf_poly_combine_disj(p, q), cp || cq));
            }
        }
    }
    let (v, ch) = vals.pop().unwrap();
    (v.node, ch)
}

fn wrap_qf_node_val(node: QFPolyFormula) -> QfPolyNodeVal {
    let is_wf = node.all_rats_wf();
    let const_val = if is_wf { node.try_eval_const_wf() } else { None };
    QfPolyNodeVal {
        node,
        is_wf,
        const_val,
    }
}

struct ElimMetaNode {
    is_wf: bool,
    is_lin: bool,
    const_val: Option<bool>,
    is_1d: bool,
    kind: ElimMetaKind,
}

enum ElimMetaKind {
    Conj(Box<ElimMetaNode>, Box<ElimMetaNode>),
    Disj(Box<ElimMetaNode>, Box<ElimMetaNode>),
    Other(QFPolyFormula),
}

impl_iter_elim_node! {
    node: ElimMetaNode,
    kind: ElimMetaKind,
    leaf_ty: QFPolyFormula,
    dummy: ElimMetaNode {
        is_wf: true,
        is_lin: true,
        const_val: None,
        is_1d: true,
        kind: ElimMetaKind::Other(trivial_qf_poly_leaf()),
    },
    fields: [is_wf, is_lin, const_val, is_1d],
}

impl ElimMetaNode {
    fn from_qf(node: QFPolyFormula) -> Self {
        enum Op {
            Enter(QFPolyFormula),
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(node)];
        let mut vals: Vec<ElimMetaNode> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(mut cur) => match &mut cur {
                    QFPolyFormula::Conj(p, q) => {
                        let lhs = std::mem::replace(p.as_mut(), trivial_qf_poly_leaf());
                        let rhs = std::mem::replace(q.as_mut(), trivial_qf_poly_leaf());
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    QFPolyFormula::Disj(p, q) => {
                        let lhs = std::mem::replace(p.as_mut(), trivial_qf_poly_leaf());
                        let rhs = std::mem::replace(q.as_mut(), trivial_qf_poly_leaf());
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    QFPolyFormula::Atom(_) | QFPolyFormula::Neg(_) => {
                        let is_wf = cur.all_rats_wf();
                        let is_lin = is_wf && cur.to_qf_linear_wf().is_some();
                        let const_val = if is_wf { cur.try_eval_const_wf() } else { None };
                        let is_1d = is_wf && cur.to_bool_nra_1d_wf().is_some();
                        vals.push(ElimMetaNode {
                            is_wf,
                            is_lin,
                            const_val,
                            is_1d,
                            kind: ElimMetaKind::Other(cur),
                        });
                    }
                },
                Op::ExitConj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    let is_wf = a.is_wf && b.is_wf;
                    let is_lin = is_wf && a.is_lin && b.is_lin;
                    let const_val = if is_wf {
                        match (a.const_val, b.const_val) {
                            (Some(false), _) | (_, Some(false)) => Some(false),
                            (Some(true), Some(true)) => Some(true),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    let is_1d = is_wf && a.is_1d && b.is_1d;
                    vals.push(ElimMetaNode {
                        is_wf,
                        is_lin,
                        const_val,
                        is_1d,
                        kind: ElimMetaKind::Conj(Box::new(a), Box::new(b)),
                    });
                }
                Op::ExitDisj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    let is_wf = a.is_wf && b.is_wf;
                    let is_lin = is_wf && a.is_lin && b.is_lin;
                    let const_val = if is_wf {
                        match (a.const_val, b.const_val) {
                            (Some(true), _) | (_, Some(true)) => Some(true),
                            (Some(false), Some(false)) => Some(false),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    let is_1d = is_wf && a.is_1d && b.is_1d;
                    vals.push(ElimMetaNode {
                        is_wf,
                        is_lin,
                        const_val,
                        is_1d,
                        kind: ElimMetaKind::Disj(Box::new(a), Box::new(b)),
                    });
                }
            }
        }
        vals.pop().unwrap()
    }

    fn into_qf(self) -> QFPolyFormula {
        enum Op {
            Enter(ElimMetaNode),
            ExitConj,
            ExitDisj,
        }
        let dummy = || ElimMetaNode {
            is_wf: true,
            is_lin: true,
            const_val: None,
            is_1d: true,
            kind: ElimMetaKind::Other(trivial_qf_poly_leaf()),
        };
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFPolyFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(mut cur) => match &mut cur.kind {
                    ElimMetaKind::Other(raw) => {
                        vals.push(std::mem::replace(raw, trivial_qf_poly_leaf()));
                    }
                    ElimMetaKind::Conj(p, q) => {
                        let lhs = std::mem::replace(p.as_mut(), dummy());
                        let rhs = std::mem::replace(q.as_mut(), dummy());
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    ElimMetaKind::Disj(p, q) => {
                        let lhs = std::mem::replace(p.as_mut(), dummy());
                        let rhs = std::mem::replace(q.as_mut(), dummy());
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn collect_conj_spine(node: Self, out: &mut Vec<Self>) {
        let dummy = || ElimMetaNode {
            is_wf: true,
            is_lin: true,
            const_val: None,
            is_1d: true,
            kind: ElimMetaKind::Other(trivial_qf_poly_leaf()),
        };
        let mut stack = vec![node];
        while let Some(mut cur) = stack.pop() {
            match &mut cur.kind {
                ElimMetaKind::Conj(a, b) => {
                    let right = std::mem::replace(b.as_mut(), dummy());
                    let left = std::mem::replace(a.as_mut(), dummy());
                    stack.push(right);
                    stack.push(left);
                }
                _ => out.push(cur),
            }
        }
    }
}

fn elim_nra_node(node: QFPolyFormula, init_known: &KnownSigns) -> QFPolyFormula {
    enum Op {
        Enter(ElimMetaNode, KnownSigns),
        AfterDisjLeft(ElimMetaNode, KnownSigns),
        ExitDisj,
        ExitConjWithFree(QfPolyNodeVal),
    }
    let dummy_meta = || ElimMetaNode {
        is_wf: true,
        is_lin: true,
        const_val: None,
        is_1d: true,
        kind: ElimMetaKind::Other(trivial_qf_poly_leaf()),
    };
    let mut ops = vec![Op::Enter(ElimMetaNode::from_qf(node), init_known.clone())];
    let mut vals: Vec<QfPolyNodeVal> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(mut mnode, known) => {
                if mnode.is_lin {
                    let qf = mnode.into_qf();
                    let qf_lin = qf.to_qf_linear_wf().expect("checked is_lin");
                    vals.push(wrap_qf_node_val(QFPolyFormula::from_qf_linear(
                        &qf_lin.symbolic_elim_1(),
                    )));
                    continue;
                }
                if let Some(b) = mnode.const_val {
                    vals.push(QfPolyNodeVal {
                        node: QFPolyFormula::from_bool(b),
                        is_wf: true,
                        const_val: Some(b),
                    });
                    continue;
                }
                if mnode.is_1d {
                    let qf = mnode.into_qf();
                    let bnra = qf.to_bool_nra_1d_wf().expect("checked is_1d");
                    let b = nra_decide_1(&bnra)
                        .expect("bool_nra checked well-formed before elim_nra_node");
                    vals.push(QfPolyNodeVal {
                        node: QFPolyFormula::from_bool(b),
                        is_wf: true,
                        const_val: Some(b),
                    });
                    continue;
                }
                match &mut mnode.kind {
                    ElimMetaKind::Disj(p, q) => {
                        let lhs = std::mem::replace(p.as_mut(), dummy_meta());
                        let rhs = std::mem::replace(q.as_mut(), dummy_meta());
                        ops.push(Op::AfterDisjLeft(rhs, known.clone()));
                        ops.push(Op::Enter(lhs, known));
                    }
                    ElimMetaKind::Conj(_, _) => {
                        let mut factors = Vec::new();
                        ElimMetaNode::collect_conj_spine(mnode, &mut factors);

                        if let Some(eq_idx) = factors.iter().position(|f| {
                            if let ElimMetaKind::Other(raw) = &f.kind {
                                try_extract_var0_const_eq(raw).is_some()
                            } else {
                                false
                            }
                        }) {
                            let mut rest = Vec::with_capacity(factors.len().saturating_sub(1));
                            let mut subst_expr = None;
                            for (i, f) in factors.into_iter().enumerate() {
                                let qf = f.into_qf();
                                if i == eq_idx {
                                    subst_expr = try_extract_var0_const_eq(&qf);
                                } else {
                                    rest.push(qf);
                                }
                            }
                            let elim = poly_and_all(rest)
                                .subst_zero(&subst_expr.expect("checked by position"));
                            vals.push(wrap_qf_node_val(elim));
                            continue;
                        }

                        let mut free_factors = Vec::new();
                        let mut dep_factors: Vec<ElimMetaNode> = Vec::new();
                        let mut short_circuit_false = false;
                        for f in factors {
                            if let Some(b) = f.const_val {
                                if !b {
                                    short_circuit_false = true;
                                    break;
                                }
                                continue;
                            }
                            let qf = f.into_qf();
                            if let Some(f_low) = qf.lower_zero() {
                                free_factors.push(f_low);
                            } else {
                                dep_factors.push(ElimMetaNode::from_qf(qf));
                            }
                        }
                        if short_circuit_false {
                            vals.push(QfPolyNodeVal {
                                node: QFPolyFormula::falsum(),
                                is_wf: true,
                                const_val: Some(false),
                            });
                            continue;
                        }
                        let free_guard = poly_and_all(free_factors);
                        if free_guard.try_eval_const() == Some(false) {
                            vals.push(QfPolyNodeVal {
                                node: QFPolyFormula::falsum(),
                                is_wf: true,
                                const_val: Some(false),
                            });
                            continue;
                        }
                        let mut local_known = known.clone();
                        if !extract_known_signs_from_conj(&free_guard, &mut local_known) {
                            vals.push(QfPolyNodeVal {
                                node: QFPolyFormula::falsum(),
                                is_wf: true,
                                const_val: Some(false),
                            });
                            continue;
                        }
                        if dep_factors.is_empty() {
                            vals.push(wrap_qf_node_val(free_guard));
                            continue;
                        }

                        // Fast fraction-free elimination when `c1 != 0 ∧ c1 * Var(0) + c0 == 0` is in scope.
                        if let Some((eq_idx, (num, den))) =
                            dep_factors.iter().enumerate().find_map(|(i, f)| {
                                if let ElimMetaKind::Other(raw) = &f.kind {
                                    try_extract_var0_known_nonzero_linear_eq(raw, &local_known)
                                        .map(|p| (i, p))
                                } else {
                                    None
                                }
                            })
                        {
                            let rest: Vec<QFPolyFormula> = dep_factors
                                .into_iter()
                                .enumerate()
                                .filter_map(|(i, f)| if i == eq_idx { None } else { Some(f.into_qf()) })
                                .collect();
                            let elim_rest =
                                qf_subst_zero_fraction(&poly_and_all(rest), &num, &den);
                            vals.push(qf_poly_combine_conj(
                                wrap_qf_node_val(free_guard),
                                wrap_qf_node_val(elim_rest),
                            ));
                            continue;
                        }

                        // Reduce remaining polynomials modulo any `deg >= 2` constant-LC equality `P(Var(0)) == 0`.
                        if dep_factors.len() >= 2 {
                            let dep_qfs: Vec<QFPolyFormula> =
                                dep_factors.iter().map(|f| f.clone_to_qf()).collect();
                            if let Some((eq_idx, divisor, lc_inv)) =
                                find_const_lc_eq_divisor(&dep_qfs)
                            {
                                let mut changed = false;
                                let mut reduced_deps = Vec::with_capacity(dep_qfs.len());
                                for (i, df) in dep_qfs.into_iter().enumerate() {
                                    if i == eq_idx {
                                        reduced_deps.push(df);
                                    } else {
                                        let (rdf, ch) =
                                            qf_reduce_mod_const_lc(&df, &divisor, &lc_inv);
                                        changed |= ch;
                                        reduced_deps.push(rdf);
                                    }
                                }
                                if changed {
                                    let rebuilt = poly_and_all(reduced_deps);
                                    ops.push(Op::ExitConjWithFree(wrap_qf_node_val(free_guard)));
                                    ops.push(Op::Enter(
                                        ElimMetaNode::from_qf(rebuilt),
                                        local_known,
                                    ));
                                    continue;
                                }
                            }
                        }

                        // Distribute exposed `Disj` factors cleanly when bounded to expose RQC root/slope guards.
                        if dep_factors.len() >= 2
                            && dep_factors
                                .iter()
                                .filter(|f| matches!(f.kind, ElimMetaKind::Disj(_, _)))
                                .count()
                                <= 4
                        {
                            if let Some(d_idx) = dep_factors
                                .iter()
                                .position(|f| matches!(f.kind, ElimMetaKind::Disj(_, _)))
                            {
                                let mut disj = dep_factors.remove(d_idx);
                                let ElimMetaKind::Disj(da, db) = &mut disj.kind else {
                                    unreachable!("checked by position");
                                };
                                let da_qf =
                                    std::mem::replace(da.as_mut(), dummy_meta()).into_qf();
                                let db_qf =
                                    std::mem::replace(db.as_mut(), dummy_meta()).into_qf();
                                let rest_qfs: Vec<QFPolyFormula> =
                                    dep_factors.into_iter().map(ElimMetaNode::into_qf).collect();
                                let rest = poly_and_all(rest_qfs);
                                ops.push(Op::ExitConjWithFree(wrap_qf_node_val(free_guard)));
                                ops.push(Op::ExitDisj);
                                ops.push(Op::Enter(
                                    ElimMetaNode::from_qf(qf_poly_conj(db_qf, rest.clone())),
                                    local_known.clone(),
                                ));
                                ops.push(Op::Enter(
                                    ElimMetaNode::from_qf(qf_poly_conj(da_qf, rest)),
                                    local_known,
                                ));
                                continue;
                            }
                        }

                        if dep_factors.len() == 1 {
                            let only = dep_factors.pop().unwrap();
                            if matches!(only.kind, ElimMetaKind::Disj(_, _)) {
                                ops.push(Op::ExitConjWithFree(wrap_qf_node_val(free_guard)));
                                ops.push(Op::Enter(only, local_known));
                                continue;
                            }
                            let dep_elim = elim_nra_core(&only.into_qf(), &local_known);
                            vals.push(qf_poly_combine_conj(
                                wrap_qf_node_val(free_guard),
                                wrap_qf_node_val(dep_elim),
                            ));
                        } else {
                            let dep_qfs: Vec<QFPolyFormula> =
                                dep_factors.into_iter().map(ElimMetaNode::into_qf).collect();
                            let core = poly_and_all(dep_qfs);
                            let dep_elim = elim_nra_core(&core, &local_known);
                            vals.push(qf_poly_combine_conj(
                                wrap_qf_node_val(free_guard),
                                wrap_qf_node_val(dep_elim),
                            ));
                        }
                    }
                    ElimMetaKind::Other(raw) => {
                        let taken = std::mem::replace(raw, trivial_qf_poly_leaf());
                        vals.push(wrap_qf_node_val(elim_nra_core(&taken, &known)));
                    }
                }
            }
            Op::AfterDisjLeft(rhs, known) => {
                if vals.last().unwrap().const_val == Some(true) {
                    *vals.last_mut().unwrap() = QfPolyNodeVal {
                        node: QFPolyFormula::verum(),
                        is_wf: true,
                        const_val: Some(true),
                    };
                } else {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(rhs, known));
                }
            }
            Op::ExitDisj => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(qf_poly_combine_disj(a, b));
            }
            Op::ExitConjWithFree(free_guard) => {
                let dep_elim = vals.pop().unwrap();
                vals.push(qf_poly_combine_conj(free_guard, dep_elim));
            }
        }
    }
    vals.pop().unwrap().node
}

impl ElimMetaNode {
    fn clone_to_qf(&self) -> QFPolyFormula {
        enum Op<'a> {
            Enter(&'a ElimMetaNode),
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFPolyFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(cur) => match &cur.kind {
                    ElimMetaKind::Other(raw) => vals.push(raw.clone()),
                    ElimMetaKind::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ElimMetaKind::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

// ============================================================================
// `PureNRA` & Ordered `j`-th Root Graph (`fmt.pdf` p. 262)
// ============================================================================

impl PureNRA {
    pub fn try_rename(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, RqcCollapseError>,
    ) -> Result<Self, RqcCollapseError> {
        enum Op<'a> {
            Enter(&'a PureNRA, usize),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitEx,
        }
        let map_at_depth = |v: VarId, depth: usize| -> Result<VarId, RqcCollapseError> {
            if v < depth {
                Ok(v)
            } else {
                checked_var_add(f(v - depth)?, depth)
            }
        };
        let mut ops = vec![Op::Enter(self, 0)];
        let mut vals: Vec<PureNRA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, depth) => match node {
                    PureNRA::Atom(a) => vals.push(PureNRA::Atom(ArithAtom::new(
                        a.op,
                        poly_try_rename(&a.lhs, &|v| map_at_depth(v, depth))?,
                        poly_try_rename(&a.rhs, &|v| map_at_depth(v, depth))?,
                    ))),
                    PureNRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, depth));
                    }
                    PureNRA::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    PureNRA::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    PureNRA::Ex(p) => {
                        let next_depth = checked_var_add(depth, 1)?;
                        ops.push(Op::ExitEx);
                        ops.push(Op::Enter(p, next_depth));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(PureNRA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(PureNRA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(PureNRA::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitEx => {
                    let p = vals.pop().unwrap();
                    vals.push(PureNRA::Ex(Box::new(p)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }
}

impl PureNRA {
    pub fn all_rats_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                PureNRA::Atom(a) => {
                    if !a.all_rats_wf() {
                        return false;
                    }
                }
                PureNRA::Neg(p) | PureNRA::Ex(p) => stack.push(p),
                PureNRA::Conj(p, q) | PureNRA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    fn to_raw_qf(&self) -> QFPolyFormula {
        enum Op<'a> {
            Enter(&'a PureNRA),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFPolyFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    PureNRA::Atom(a) => vals.push(QFPolyFormula::Atom(a.clone())),
                    PureNRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    PureNRA::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PureNRA::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    PureNRA::Ex(p) => ops.push(Op::Enter(p)),
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFPolyFormula::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

pub fn elim_pure_nra(phi: &PureNRA) -> QFPolyFormula {
    if !phi.all_rats_wf() {
        return phi.to_raw_qf();
    }
    elim_pure_nra_wf(phi)
}

fn elim_pure_nra_wf(phi: &PureNRA) -> QFPolyFormula {
    enum Op<'a> {
        Enter(&'a PureNRA),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitEx,
    }
    let mut ops = vec![Op::Enter(phi)];
    let mut vals: Vec<QfPolyNodeVal> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                PureNRA::Atom(a) => {
                    let cv = arith_atom_try_eval_const(a);
                    vals.push(QfPolyNodeVal {
                        node: QFPolyFormula::Atom(a.clone()),
                        is_wf: true,
                        const_val: cv,
                    });
                }
                PureNRA::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                PureNRA::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                PureNRA::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                PureNRA::Ex(p) => {
                    ops.push(Op::ExitEx);
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_neg(p));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_conj(p, q));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_disj(p, q));
            }
            Op::ExitEx => {
                let p = vals.pop().unwrap();
                let elim = p.node.symbolic_elim_nra_1_checked();
                let wf = elim.all_rats_wf();
                let cv = if wf { elim.try_eval_const_wf() } else { None };
                vals.push(QfPolyNodeVal {
                    node: elim,
                    is_wf: wf,
                    const_val: cv,
                });
            }
        }
    }
    vals.pop().unwrap().node
}

/// Checked pure NRA elimination returning `None` if `phi` contains any non-well-formed
/// rational constant (`den <= 0`).
pub fn try_elim_pure_nra(phi: &PureNRA) -> Option<QFPolyFormula> {
    if !phi.all_rats_wf() {
        return None;
    }
    Some(elim_pure_nra_wf(phi))
}

fn checked_var_add(a: VarId, b: usize) -> Result<VarId, RqcCollapseError> {
    a.checked_add(b)
        .ok_or(RqcCollapseError::BinderIndexOverflow)
}

fn poly_try_rename(
    p: &Poly,
    f: &dyn Fn(VarId) -> Result<VarId, RqcCollapseError>,
) -> Result<Poly, RqcCollapseError> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<Poly> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(c) => vals.push(Poly::Const(c.clone())),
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

fn arith_atom_try_subst(
    a: &ArithAtom,
    subst: &dyn Fn(VarId) -> Result<Poly, RqcCollapseError>,
) -> Result<ArithAtom, RqcCollapseError> {
    fn poly_try_subst(
        p: &Poly,
        subst: &dyn Fn(VarId) -> Result<Poly, RqcCollapseError>,
    ) -> Result<Poly, RqcCollapseError> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<Poly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(c) => vals.push(Poly::Const(c.clone())),
                    Poly::Var(v) => vals.push(subst(*v)?),
                    Poly::Add(x, y) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(y));
                        ops.push(Op::Enter(x));
                    }
                    Poly::Sub(x, y) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(y));
                        ops.push(Op::Enter(x));
                    }
                    Poly::Mul(x, y) => {
                        ops.push(Op::ExitMul);
                        ops.push(Op::Enter(y));
                        ops.push(Op::Enter(x));
                    }
                },
                Op::ExitAdd => {
                    let y = vals.pop().unwrap();
                    let x = vals.pop().unwrap();
                    vals.push(Poly::Add(Box::new(x), Box::new(y)));
                }
                Op::ExitSub => {
                    let y = vals.pop().unwrap();
                    let x = vals.pop().unwrap();
                    vals.push(Poly::Sub(Box::new(x), Box::new(y)));
                }
                Op::ExitMul => {
                    let y = vals.pop().unwrap();
                    let x = vals.pop().unwrap();
                    vals.push(Poly::Mul(Box::new(x), Box::new(y)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    Ok(ArithAtom::new(
        a.op,
        simplify_poly(&poly_try_subst(&a.lhs, subst)?),
        simplify_poly(&poly_try_subst(&a.rhs, subst)?),
    ))
}

fn qf_poly_try_rename(
    q: &QFPolyFormula,
    f: &dyn Fn(VarId) -> Result<VarId, RqcCollapseError>,
) -> Result<QFPolyFormula, RqcCollapseError> {
    enum Op<'a> {
        Enter(&'a QFPolyFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
    }
    let mut ops = vec![Op::Enter(q)];
    let mut vals: Vec<QFPolyFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                QFPolyFormula::Atom(a) => vals.push(QFPolyFormula::Atom(ArithAtom::new(
                    a.op,
                    simplify_poly(&poly_try_rename(&a.lhs, f)?),
                    simplify_poly(&poly_try_rename(&a.rhs, f)?),
                ))),
                QFPolyFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Conj(p, r) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(r));
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Disj(p, r) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(r));
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(QFPolyFormula::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let r = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(QFPolyFormula::Conj(Box::new(p), Box::new(r)));
            }
            Op::ExitDisj => {
                let r = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(QFPolyFormula::Disj(Box::new(p), Box::new(r)));
            }
        }
    }
    Ok(vals.pop().unwrap())
}

fn try_lift_distinguished_poly(p: &Poly) -> Result<Poly, RqcCollapseError> {
    poly_try_rename(p, &|v| {
        if v == 0 {
            Ok(0)
        } else {
            checked_var_add(v, 1)
        }
    })
}

fn try_at_least_roots_below_pure(p: &Poly, n: usize) -> Result<PureNRA, RqcCollapseError> {
    let mut acc = PureNRA::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Const(ExactRat::zero()),
        Poly::Const(ExactRat::zero()),
    ));
    if n == 0 {
        return Ok(acc);
    }
    let mut lifted_polys: Vec<Poly> = Vec::new();
    if lifted_polys.try_reserve_exact(n).is_err() {
        return Err(RqcCollapseError::BinderIndexOverflow);
    }
    let mut cur = p.clone();
    for _ in 0..n {
        let next = try_lift_distinguished_poly(&cur)?;
        lifted_polys.push(next.clone());
        cur = next;
    }
    for lifted in lifted_polys.into_iter().rev() {
        acc = PureNRA::Ex(Box::new(PureNRA::Conj(
            Box::new(PureNRA::Atom(ArithAtom::new(
                CmpOp::Lt,
                Poly::Var(0),
                Poly::Var(1),
            ))),
            Box::new(PureNRA::Conj(
                Box::new(PureNRA::Atom(ArithAtom::new(
                    CmpOp::Eq,
                    lifted,
                    Poly::Const(ExactRat::zero()),
                ))),
                Box::new(acc),
            )),
        )));
    }
    Ok(acc)
}

fn try_is_jth_root_pure(p: &Poly, j: usize) -> Result<PureNRA, RqcCollapseError> {
    let j_plus_1 = checked_var_add(j, 1)?;
    Ok(PureNRA::Conj(
        Box::new(PureNRA::Atom(ArithAtom::new(
            CmpOp::Eq,
            p.clone(),
            Poly::Const(ExactRat::zero()),
        ))),
        Box::new(PureNRA::Conj(
            Box::new(try_at_least_roots_below_pure(p, j)?),
            Box::new(PureNRA::Neg(Box::new(try_at_least_roots_below_pure(
                p, j_plus_1,
            )?))),
        )),
    ))
}

fn poly_cmp_zero(op: CmpOp, p: Poly) -> QFPolyFormula {
    QFPolyFormula::Atom(ArithAtom::new(op, p, Poly::Const(ExactRat::zero())))
}

fn poly_eq_zero(p: Poly) -> QFPolyFormula {
    poly_cmp_zero(CmpOp::Eq, p)
}

fn linear_j0_graph_qf(c0: Poly, c1: Poly) -> QFPolyFormula {
    let z = Poly::Var(0);
    let z_zero = poly_eq_zero(z.clone());
    let lin_zero = poly_eq_zero(poly_add_s(poly_mul_s(c1.clone(), z), c0));
    let c1_ne = qf_poly_neg(poly_eq_zero(c1.clone()));
    let c1_eq = poly_eq_zero(c1);
    qf_poly_disj(qf_poly_conj(c1_ne, lin_zero), qf_poly_conj(c1_eq, z_zero))
}

/// Checked pure NRA formula characterising the `j`-th ordered real root (0-based), defaulting
/// to `0` (`CRV.isDefaultJthRootPure`, `fmt.pdf` p. 262).
fn try_default_jth_root_graph_qf(
    p: &Poly,
    j: usize,
) -> Result<QFPolyFormula, RqcCollapseError> {
    let pp = ParamPoly::from_poly_var0(p);
    let lift = |c: &Poly| -> Result<Poly, RqcCollapseError> {
        Ok(simplify_poly(&poly_try_rename(c, &|v| {
            checked_var_add(v, 1)
        })?))
    };
    match pp.coeffs.len() {
        0 | 1 => return Ok(poly_eq_zero(Poly::Var(0))),
        2 => {
            if j >= 1 {
                return Ok(poly_eq_zero(Poly::Var(0)));
            }
            return Ok(linear_j0_graph_qf(lift(&pp.coeffs[0])?, lift(&pp.coeffs[1])?));
        }
        3 => {
            if j >= 2 {
                return Ok(poly_eq_zero(Poly::Var(0)));
            }
            let z = Poly::Var(0);
            let z_zero = poly_eq_zero(z.clone());
            let c0 = lift(&pp.coeffs[0])?;
            let c1 = lift(&pp.coeffs[1])?;
            let c2 = lift(&pp.coeffs[2])?;
            let p_expr = poly_add_s(
                poly_mul_s(c2.clone(), poly_mul_s(z.clone(), z.clone())),
                poly_add_s(poly_mul_s(c1.clone(), z), c0.clone()),
            );
            let deriv = poly_add_s(
                poly_mul_s(
                    Poly::Const(ExactRat::from_i64(2)),
                    poly_mul_s(c2.clone(), Poly::Var(0)),
                ),
                c1.clone(),
            );
            let c2_deriv = poly_mul_s(c2.clone(), deriv.clone());
            let disc = poly_sub_s(
                poly_mul_s(c1.clone(), c1.clone()),
                poly_mul_s(
                    Poly::Const(ExactRat::from_i64(4)),
                    poly_mul_s(c2.clone(), c0.clone()),
                ),
            );
            let c2_ne = qf_poly_neg(poly_eq_zero(c2.clone()));
            let c2_eq = poly_eq_zero(c2);
            let deg2_branch = if j == 0 {
                let b_pos = qf_poly_conj(
                    poly_cmp_zero(CmpOp::Gt, disc.clone()),
                    qf_poly_conj(poly_eq_zero(p_expr), poly_cmp_zero(CmpOp::Lt, c2_deriv)),
                );
                let b_eq = qf_poly_conj(poly_eq_zero(disc.clone()), poly_eq_zero(deriv));
                let b_neg = qf_poly_conj(poly_cmp_zero(CmpOp::Lt, disc), z_zero);
                qf_poly_disj(b_pos, qf_poly_disj(b_eq, b_neg))
            } else {
                let b_pos = qf_poly_conj(
                    poly_cmp_zero(CmpOp::Gt, disc.clone()),
                    qf_poly_conj(poly_eq_zero(p_expr), poly_cmp_zero(CmpOp::Gt, c2_deriv)),
                );
                let b_le = qf_poly_conj(poly_cmp_zero(CmpOp::Le, disc), z_zero);
                qf_poly_disj(b_pos, b_le)
            };
            let deg1_branch = if j == 0 {
                linear_j0_graph_qf(c0, c1)
            } else {
                poly_eq_zero(Poly::Var(0))
            };
            return Ok(qf_poly_disj(
                qf_poly_conj(c2_ne, deg2_branch),
                qf_poly_conj(c2_eq, deg1_branch),
            ));
        }
        _ => {}
    }

    let jth_qf = elim_pure_nra(&try_is_jth_root_pure(p, j)?);
    let missing_qf = qf_poly_neg(jth_qf.symbolic_elim_nra_1());
    let missing_lifted = qf_poly_try_rename(&missing_qf, &|v| checked_var_add(v, 1))?;
    let default_zero = qf_poly_conj(
        QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(0),
            Poly::Const(ExactRat::zero()),
        )),
        missing_lifted,
    );
    Ok(qf_poly_disj(jth_qf, default_zero))
}

// ============================================================================
// Lemma 13.12 DB-Term Separation & `fmt.pdf` Theorem 13.19 `rqc_collapse_core`
// ============================================================================

fn core_falsum() -> CoreFormula {
    CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Const(ExactRat::zero()),
        Poly::Const(ExactRat::one()),
    ))
}

fn qf_poly_to_core(f: &QFPolyFormula) -> CoreFormula {
    enum Op<'a> {
        Enter(&'a QFPolyFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                QFPolyFormula::Atom(a) => vals.push(CoreFormula::Atom(a.clone())),
                QFPolyFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                QFPolyFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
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
        }
    }
    vals.pop().unwrap()
}

fn disjoin_core(xs: Vec<CoreFormula>) -> CoreFormula {
    if xs.is_empty() {
        return core_falsum();
    }
    reduce_balanced(xs, |a, b| CoreFormula::Disj(Box::new(a), Box::new(b)))
}

fn core_no_ex_r(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(node) = stack.pop() {
        match node {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::ExR(_) => return false,
        }
    }
    true
}

pub fn is_no_ex_r(f: &CoreFormula) -> bool {
    core_no_ex_r(f)
}

/// Lemma 13.12 (`fmt.pdf`): separate `target_var` out of relational tuples (and optionally `Tp`)
/// by introducing `.exAdom` binders (`y = target ∧ R(..., y, ...)`), returning `Err` on `VarId`
/// overflow.
pub fn separate_db_with(
    sep_tp: bool,
    target_var: VarId,
    f: &CoreFormula,
) -> Result<CoreFormula, RqcCollapseError> {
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
    let mut ops = vec![Op::Enter(f, target_var)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, tv) => match node {
                CoreFormula::Atom(a) => vals.push(CoreFormula::Atom(a.clone())),
                CoreFormula::Rel { rel, args } => {
                    if args.contains(&tv) {
                        let mut new_args = Vec::with_capacity(args.len());
                        for &v in args {
                            if v == tv {
                                new_args.push(0);
                            } else {
                                new_args.push(checked_var_add(v, 1)?);
                            }
                        }
                        let shifted_target = checked_var_add(tv, 1)?;
                        vals.push(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                            Box::new(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::Var(0),
                                Poly::Var(shifted_target),
                            ))),
                            Box::new(CoreFormula::Rel {
                                rel: rel.clone(),
                                args: new_args,
                            }),
                        ))));
                    } else {
                        vals.push(CoreFormula::Rel {
                            rel: rel.clone(),
                            args: args.clone(),
                        });
                    }
                }
                CoreFormula::Tp(v) => {
                    if sep_tp && *v == tv {
                        let shifted_target = checked_var_add(tv, 1)?;
                        vals.push(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                            Box::new(CoreFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::Var(0),
                                Poly::Var(shifted_target),
                            ))),
                            Box::new(CoreFormula::Tp(0)),
                        ))));
                    } else {
                        vals.push(CoreFormula::Tp(*v));
                    }
                }
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q, tv));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q, tv));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Prev(i, p) => {
                    ops.push(Op::ExitPrev(i.clone()));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Once(i, p) => {
                    ops.push(Op::ExitOnce(i.clone()));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Since(i, p, q) => {
                    ops.push(Op::ExitSince(i.clone()));
                    ops.push(Op::Enter(q, tv));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Next(i, p) => {
                    ops.push(Op::ExitNext(i.clone()));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Eventually(i, p) => {
                    ops.push(Op::ExitEventually(i.clone()));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::Until(i, p, q) => {
                    ops.push(Op::ExitUntil(i.clone()));
                    ops.push(Op::Enter(q, tv));
                    ops.push(Op::Enter(p, tv));
                }
                CoreFormula::ExAdom(p) => {
                    let next_tv = checked_var_add(tv, 1)?;
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(p, next_tv));
                }
                CoreFormula::ExR(p) => {
                    let next_tv = checked_var_add(tv, 1)?;
                    ops.push(Op::ExitExR);
                    ops.push(Op::Enter(p, next_tv));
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

fn poly_degree_in(target: VarId, p: &Poly) -> usize {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitMax,
        ExitAdd,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<usize> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(_) => vals.push(0),
                Poly::Var(v) => vals.push(usize::from(*v == target)),
                Poly::Add(a, b) | Poly::Sub(a, b) => {
                    ops.push(Op::ExitMax);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
                Poly::Mul(a, b) => {
                    ops.push(Op::ExitAdd);
                    ops.push(Op::Enter(b));
                    ops.push(Op::Enter(a));
                }
            },
            Op::ExitMax => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(a.max(b));
            }
            Op::ExitAdd => {
                let b = vals.pop().unwrap();
                let a = vals.pop().unwrap();
                vals.push(a.saturating_add(b));
            }
        }
    }
    vals.pop().unwrap()
}

impl ObservationTemplate {
    pub fn try_slots(&self) -> Result<usize, RqcCollapseError> {
        let mut count = 0usize;
        let mut cur = self;
        while let ObservationTemplate::Bind(inner) = cur {
            count = checked_var_add(count, 1)?;
            cur = inner;
        }
        Ok(count)
    }

    pub fn slots(&self) -> usize {
        self.try_slots().expect("observation template slot depth overflow")
    }

    /// Checked `flatten_body`: `Bind` slots into `Var(1..=slots)`, preserving `Var(0)` as target
    /// and shifting outer variables `Var(k + 1)` to `Var(k + 1 + slots)`.
    pub fn try_flatten_body(&self) -> Result<Poly, RqcCollapseError> {
        let total_slots = self.try_slots()?;
        let mut depth = 0usize;
        let mut cur = self;
        while let ObservationTemplate::Bind(inner) = cur {
            depth = checked_var_add(depth, 1)?;
            cur = inner;
        }
        let ObservationTemplate::Atom(p) = cur else {
            unreachable!("ObservationTemplate ends at Atom");
        };
        Ok(simplify_poly(&poly_try_rename(p, &|v| {
            if v == 0 {
                Ok(0)
            } else if v <= depth {
                checked_var_add(depth - v, 1)
            } else {
                checked_var_add(v, total_slots - depth)
            }
        })?))
    }

    /// Flatten `Bind` slots into `Var(1..=slots)`, preserving `Var(0)` as the target real variable
    /// and shifting outer variables `Var(k + 1)` to `Var(k + 1 + slots)`.
    pub fn flatten_body(&self) -> Poly {
        self.try_flatten_body()
            .expect("observation template flatten_body variable overflow")
    }

    pub fn try_degree_bound(&self) -> Result<usize, RqcCollapseError> {
        Ok(poly_degree_in(0, &self.try_flatten_body()?))
    }

    pub fn degree_bound(&self) -> usize {
        self.try_degree_bound()
            .expect("observation template degree_bound overflow")
    }
}

fn try_collect_templates(
    target_var: VarId,
    f: &CoreFormula,
    out: &mut Vec<ObservationTemplate>,
) -> Result<(), RqcCollapseError> {
    enum Op<'a> {
        Enter(&'a CoreFormula, VarId, usize),
    }
    let mut ops = vec![Op::Enter(f, target_var, 0)];
    while let Some(Op::Enter(node, tv, bind_depth)) = ops.pop() {
        match node {
            CoreFormula::Atom(a) => {
                let diff = arith_atom_diff(a);
                if !poly_has_var(&diff, tv) {
                    continue;
                }
                let normalized = simplify_poly(&poly_try_rename(&diff, &|v| {
                    if v == tv {
                        Ok(0)
                    } else if v < tv {
                        checked_var_add(v, 1)
                    } else {
                        Ok(v)
                    }
                })?);
                let mut tmpl = ObservationTemplate::Atom(normalized);
                for _ in 0..bind_depth {
                    tmpl = ObservationTemplate::Bind(Box::new(tmpl));
                }
                if !out.contains(&tmpl) {
                    out.push(tmpl);
                }
            }
            CoreFormula::Rel { .. } | CoreFormula::Tp(_) | CoreFormula::ExR(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => {
                ops.push(Op::Enter(p, tv, bind_depth));
            }
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                ops.push(Op::Enter(q, tv, bind_depth));
                ops.push(Op::Enter(p, tv, bind_depth));
            }
            CoreFormula::ExAdom(p) => {
                ops.push(Op::Enter(
                    p,
                    checked_var_add(tv, 1)?,
                    checked_var_add(bind_depth, 1)?,
                ));
            }
        }
    }
    Ok(())
}

fn bind_active_slots(slots: usize, body: CoreFormula) -> CoreFormula {
    let mut cur = body;
    for _ in 0..slots {
        cur = CoreFormula::ExAdom(Box::new(cur));
    }
    cur
}

/// Error returned by RQC template collapse or collapsed formula evaluation when Lean
/// soundness hypotheses (`NoBoundRealTp`, `TimesInDataDomain`, binder safety) fail.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RqcCollapseError {
    /// `Tp(v)` references an `ExR`-bound real variable without `TimesInDataDomain` separation.
    BoundRealTpRequiresTimesInDomain,
    /// Binder erasure encountered an unseparated `Tp` referencing `target_var`.
    UnsupportedBoundRealTp,
    /// `sep_tp = true` collapse/evaluation requires all global trace indices `base_idx + i` to lie
    /// in `trace.active_domain_values()` (`CRV.TimesInDataDomain`).
    TimesNotInDataDomain,
    /// De Bruijn variable erasure encountered index underflow (`0 - 1`).
    BinderIndexUnderflow,
    /// De Bruijn variable lifting or offset shift encountered index overflow (`usize::MAX`).
    BinderIndexOverflow,
    /// Input trace failed well-formedness (`IndexedTrace::is_wf`) or anchor bounds.
    MalformedTrace,
    /// Environment slice contains a non-well-formed rational (`den <= 0`).
    MalformedEnv,
    /// Invalid formula passed to `eval_collapsed_core`.
    InvalidFormula(CompileError),
}

impl fmt::Display for RqcCollapseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RqcCollapseError::BoundRealTpRequiresTimesInDomain => write!(
                f,
                "formula binds Tp(v) under ExR; requires sep_tp=true with TimesInDataDomain trace"
            ),
            RqcCollapseError::UnsupportedBoundRealTp => {
                write!(f, "cannot erase unseparated Tp referencing ExR target variable")
            }
            RqcCollapseError::TimesNotInDataDomain => {
                write!(f, "trace global timepoints missing from active data domain")
            }
            RqcCollapseError::BinderIndexUnderflow => {
                write!(f, "de Bruijn variable index underflow during binder erasure")
            }
            RqcCollapseError::BinderIndexOverflow => {
                write!(f, "de Bruijn variable index overflow during RQC binder lifting")
            }
            RqcCollapseError::MalformedTrace => {
                write!(f, "malformed trace or out-of-bounds anchor")
            }
            RqcCollapseError::MalformedEnv => {
                write!(f, "environment contains non-well-formed rational (den <= 0)")
            }
            RqcCollapseError::InvalidFormula(err) => write!(f, "invalid formula: {err:?}"),
        }
    }
}

impl std::error::Error for RqcCollapseError {}

/// Certified `ExR`-free result of `rqc_collapse_core` / `rqc_collapse_core_with`.
///
/// Inner fields remain private so callers cannot drop the `TimesInDataDomain` soundness premise
/// (`try_formula` / `try_into_formula` fail whenever `requires_times_in_data_domain` is `true`, and
/// conditional certificates can only be evaluated via [`eval_collapsed_core`], which verifies
/// `trace_times_in_data_domain` against the supplied trace on every call).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollapsedCoreFormula {
    formula: CoreFormula,
    requires_times_in_data_domain: bool,
    min_env_len: usize,
}

impl CollapsedCoreFormula {
    /// Borrow the collapsed AST iff it has NO `TimesInDataDomain` dependency.
    pub fn try_formula(&self) -> Result<&CoreFormula, RqcCollapseError> {
        if self.requires_times_in_data_domain {
            return Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain);
        }
        Ok(&self.formula)
    }

    /// Consume into the collapsed AST iff it has NO `TimesInDataDomain` dependency.
    pub fn try_into_formula(self) -> Result<CoreFormula, RqcCollapseError> {
        if self.requires_times_in_data_domain {
            return Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain);
        }
        Ok(self.formula)
    }

    pub fn requires_times_in_data_domain(&self) -> bool {
        self.requires_times_in_data_domain
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len
    }

    pub fn is_ex_r_free(&self) -> bool {
        is_no_ex_r(&self.formula)
    }
}

/// Check `CRV.CoreFormula.NoBoundRealTp` (`CrvBlock6/RqcNRA.lean:245`): no `Tp(v)` refers to an
/// `ExR`-bound real variable.
pub fn has_no_bound_real_tp(f: &CoreFormula) -> bool {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitBinder,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut binders: Vec<bool> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } => {}
                CoreFormula::Tp(v) => {
                    if *v < binders.len() && binders[binders.len() - 1 - *v] {
                        return false;
                    }
                }
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p) => ops.push(Op::Enter(p)),
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => {
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExAdom(p) => {
                    binders.push(false);
                    ops.push(Op::ExitBinder);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExR(p) => {
                    binders.push(true);
                    ops.push(Op::ExitBinder);
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitBinder => {
                binders.pop();
            }
        }
    }
    true
}

/// Check `CRV.TimesInDataDomain` (`CrvBlock6/RqcNRA.lean:476`): `trace.is_wf()` holds and every
/// global index `base_idx + i` in `trace` belongs to `trace.active_domain_values()`.
pub fn trace_times_in_data_domain(trace: &IndexedTrace) -> bool {
    if !trace.is_wf() {
        return false;
    }
    let adom = trace.active_domain_values();
    (0..trace.snapshots().len()).all(|i| {
        let Some(global_idx) = trace.base_idx.checked_add(i) else {
            return false;
        };
        let tp_rat = ExactRat::from_i128(global_idx as i128);
        adom.iter().any(|a| a.eq_rat(&tp_rat))
    })
}

fn erase_with_poly_target(
    f: &CoreFormula,
    target_var: VarId,
    outer_offset: usize,
    compile_atom: &dyn Fn(&ArithAtom, VarId, usize) -> Result<CoreFormula, RqcCollapseError>,
) -> Result<CoreFormula, RqcCollapseError> {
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
    }
    let mut ops = vec![Op::Enter(f, target_var)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, tv) => {
                let shift_non_target = |v: VarId| -> Result<VarId, RqcCollapseError> {
                    if v < tv {
                        Ok(v)
                    } else if v == tv {
                        Err(RqcCollapseError::UnsupportedBoundRealTp)
                    } else {
                        let prev = v
                            .checked_sub(1)
                            .ok_or(RqcCollapseError::BinderIndexUnderflow)?;
                        checked_var_add(prev, outer_offset)
                    }
                };
                match node {
                    CoreFormula::Atom(a) => vals.push(compile_atom(a, tv, outer_offset)?),
                    CoreFormula::Rel { rel, args } => {
                        let mut shifted = Vec::with_capacity(args.len());
                        for &v in args {
                            shifted.push(shift_non_target(v)?);
                        }
                        vals.push(CoreFormula::Rel {
                            rel: rel.clone(),
                            args: shifted,
                        });
                    }
                    CoreFormula::Tp(v) => vals.push(CoreFormula::Tp(shift_non_target(*v)?)),
                    CoreFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, tv));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, tv));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q, tv));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q, tv));
                        ops.push(Op::Enter(p, tv));
                    }
                    CoreFormula::ExAdom(p) => {
                        let next_tv = checked_var_add(tv, 1)?;
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, next_tv));
                    }
                    CoreFormula::ExR(_) => vals.push(core_falsum()),
                }
            }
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
        }
    }
    Ok(vals.pop().unwrap())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OneRootMode {
    Root,
    Below,
    Above,
}

impl OneRootMode {
    fn to_poly(self) -> Poly {
        match self {
            OneRootMode::Root => Poly::Var(0),
            OneRootMode::Below => Poly::Sub(Box::new(Poly::Var(0)), Box::new(Poly::Const(ExactRat::one()))),
            OneRootMode::Above => Poly::Add(Box::new(Poly::Var(0)), Box::new(Poly::Const(ExactRat::one()))),
        }
    }
}

fn zero_candidate_core(psi: &CoreFormula) -> Result<CoreFormula, RqcCollapseError> {
    erase_with_poly_target(psi, 0, 0, &|a, target_var, _| {
        let subst = arith_atom_try_subst(a, &|v| {
            if v == target_var {
                Ok(Poly::Const(ExactRat::zero()))
            } else if v < target_var {
                Ok(Poly::Var(v))
            } else {
                let prev = v
                    .checked_sub(1)
                    .ok_or(RqcCollapseError::BinderIndexUnderflow)?;
                Ok(Poly::Var(prev))
            }
        })?;
        Ok(CoreFormula::Atom(subst))
    })
}

fn one_candidate_core(
    mode: OneRootMode,
    psi: &CoreFormula,
    t: &ObservationTemplate,
    j: usize,
) -> Result<CoreFormula, RqcCollapseError> {
    let slots = t.try_slots()?;
    // `graph_qf` has `Var(0) = root r`, `Var(1..=slots) = template slots`, `Var(slots+1..) = outer vars`.
    let flat = t.try_flatten_body()?;
    let graph_qf = try_default_jth_root_graph_qf(&flat, j)?;
    let x_poly = mode.to_poly();

    let body = erase_with_poly_target(psi, 0, slots, &|a, target_var, outer_off| {
        // Under `target_var` local `ExAdom` binders, `r` is `Var(0)`,
        // local `ExAdom` vars `0..target_var` sit at `1..=target_var`,
        // template slots sit at `target_var+1 ..= target_var+slots`,
        // and outer vars sit at `target_var+slots+1 ..`.
        let shifted_graph = qf_poly_try_rename(&graph_qf, &|v| {
            if v == 0 {
                Ok(0)
            } else if v <= slots {
                checked_var_add(target_var, v)
            } else {
                checked_var_add(v, target_var)
            }
        })?;
        let subst_atom = arith_atom_try_subst(a, &|v| {
            if v == target_var {
                Ok(x_poly.clone())
            } else if v < target_var {
                Ok(Poly::Var(checked_var_add(v, 1)?))
            } else {
                Ok(Poly::Var(checked_var_add(v, outer_off)?))
            }
        })?;
        let qf = qf_poly_conj(shifted_graph, QFPolyFormula::Atom(subst_atom));
        Ok(qf_poly_to_core(&qf.symbolic_elim_nra_1()))
    })?;
    Ok(bind_active_slots(slots, body))
}

fn midpoint_candidate_core(
    psi: &CoreFormula,
    t1: &ObservationTemplate,
    t2: &ObservationTemplate,
    j1: usize,
    j2: usize,
) -> Result<CoreFormula, RqcCollapseError> {
    let s1 = t1.try_slots()?;
    let s2 = t2.try_slots()?;
    let total_slots = checked_var_add(s1, s2)?;
    let g1_qf = try_default_jth_root_graph_qf(&t1.try_flatten_body()?, j1)?;
    let g2_qf = try_default_jth_root_graph_qf(&t2.try_flatten_body()?, j2)?;

    let mid_poly = Poly::Mul(
        Box::new(Poly::Const(ExactRat::new(1, 2))),
        Box::new(Poly::Add(Box::new(Poly::Var(1)), Box::new(Poly::Var(0)))),
    );

    let body = erase_with_poly_target(psi, 0, total_slots, &|a, target_var, outer_off| {
        // Variable layout when eliminating `r2` (`Var(0)`) inside `r1` (`Var(1)`):
        // 0 -> r2, 1 -> r1,
        // 2..2+target_var -> local ExAdom vars,
        // 2+target_var .. 2+target_var+s1 -> t1 slots,
        // 2+target_var+s1 .. 2+target_var+total_slots -> t2 slots,
        // 2+target_var+total_slots .. -> outer vars.
        let shifted_g1 = qf_poly_try_rename(&g1_qf, &|v| {
            if v == 0 {
                Ok(0)
            } else if v <= s1 {
                checked_var_add(target_var, v)
            } else {
                checked_var_add(checked_var_add(target_var, s2)?, v)
            }
        })?;
        let shifted_g2 = qf_poly_try_rename(&g2_qf, &|v| {
            if v == 0 {
                Ok(0)
            } else {
                checked_var_add(checked_var_add(checked_var_add(1, target_var)?, s1)?, v)
            }
        })?;
        let outer_plus_1 = checked_var_add(1, outer_off)?;
        let subst_atom = arith_atom_try_subst(a, &|v| {
            if v == target_var {
                Ok(mid_poly.clone())
            } else if v < target_var {
                Ok(Poly::Var(checked_var_add(v, 2)?))
            } else {
                Ok(Poly::Var(checked_var_add(v, outer_plus_1)?))
            }
        })?;
        let inner_qf = qf_poly_conj(shifted_g2, QFPolyFormula::Atom(subst_atom));
        let elim_r2 = inner_qf.symbolic_elim_nra_1();
        let outer_qf = qf_poly_conj(shifted_g1, elim_r2);
        Ok(qf_poly_to_core(&outer_qf.symbolic_elim_nra_1()))
    })?;
    Ok(bind_active_slots(total_slots, body))
}

fn core_lower_zero(f: &CoreFormula) -> Option<CoreFormula> {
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
    let mut ops = vec![Op::Enter(f, 0)];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, bound) => match node {
                CoreFormula::Atom(a) => {
                    let diff = arith_atom_diff(a).lower_at(bound)?;
                    vals.push(CoreFormula::Atom(ArithAtom::new(
                        a.op,
                        diff,
                        Poly::Const(ExactRat::zero()),
                    )));
                }
                CoreFormula::Rel { rel, args } => {
                    let mut out = Vec::with_capacity(args.len());
                    for &v in args {
                        if v == bound {
                            return None;
                        } else if v > bound {
                            out.push(v - 1);
                        } else {
                            out.push(v);
                        }
                    }
                    vals.push(CoreFormula::Rel {
                        rel: rel.clone(),
                        args: out,
                    });
                }
                CoreFormula::Tp(v) => {
                    if *v == bound {
                        return None;
                    } else if *v > bound {
                        vals.push(CoreFormula::Tp(*v - 1));
                    } else {
                        vals.push(CoreFormula::Tp(*v));
                    }
                }
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q, bound));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q, bound));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Prev(i, p) => {
                    ops.push(Op::ExitPrev(i.clone()));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Once(i, p) => {
                    ops.push(Op::ExitOnce(i.clone()));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Since(i, p, q) => {
                    ops.push(Op::ExitSince(i.clone()));
                    ops.push(Op::Enter(q, bound));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Next(i, p) => {
                    ops.push(Op::ExitNext(i.clone()));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Eventually(i, p) => {
                    ops.push(Op::ExitEventually(i.clone()));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::Until(i, p, q) => {
                    ops.push(Op::ExitUntil(i.clone()));
                    ops.push(Op::Enter(q, bound));
                    ops.push(Op::Enter(p, bound));
                }
                CoreFormula::ExAdom(p) => {
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(p, bound.checked_add(1)?));
                }
                CoreFormula::ExR(p) => {
                    ops.push(Op::ExitExR);
                    ops.push(Op::Enter(p, bound.checked_add(1)?));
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

fn take_core_box(b: &mut Box<CoreFormula>) -> CoreFormula {
    std::mem::replace(b.as_mut(), CoreFormula::Tp(0))
}

fn elim_one_exr(sep_tp: bool, psi: &CoreFormula) -> Result<CoreFormula, RqcCollapseError> {
    use std::borrow::Cow;
    enum Op<'a> {
        Enter(Cow<'a, CoreFormula>),
        ExitDisj,
        ExitExAdom,
        ExitConjLeftLowered(CoreFormula),
        ExitConjRightLowered(CoreFormula),
    }
    let mut ops = vec![Op::Enter(Cow::Borrowed(psi))];
    let mut vals: Vec<CoreFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(mut node) => match node.as_ref() {
                CoreFormula::Disj(_, _) => {
                    ops.push(Op::ExitDisj);
                    match node {
                        Cow::Borrowed(CoreFormula::Disj(p, q)) => {
                            ops.push(Op::Enter(Cow::Borrowed(q)));
                            ops.push(Op::Enter(Cow::Borrowed(p)));
                        }
                        Cow::Owned(CoreFormula::Disj(ref mut p, ref mut q)) => {
                            ops.push(Op::Enter(Cow::Owned(take_core_box(q))));
                            ops.push(Op::Enter(Cow::Owned(take_core_box(p))));
                        }
                        _ => unreachable!(),
                    }
                }
                CoreFormula::ExAdom(p) => {
                    let swapped = p
                        .try_rename(&|v| {
                            if v == 0 {
                                1
                            } else if v == 1 {
                                0
                            } else {
                                v
                            }
                        })
                        .map_err(|_| RqcCollapseError::BinderIndexOverflow)?;
                    ops.push(Op::ExitExAdom);
                    ops.push(Op::Enter(Cow::Owned(swapped)));
                }
                CoreFormula::Conj(p, q) => {
                    let lowered = if let Some(p_low) = core_lower_zero(p) {
                        Some((true, p_low))
                    } else {
                        core_lower_zero(q).map(|q_low| (false, q_low))
                    };
                    match lowered {
                        Some((true, p_low)) => {
                            ops.push(Op::ExitConjLeftLowered(p_low));
                            let next = match node {
                                Cow::Borrowed(CoreFormula::Conj(_, q)) => Cow::Borrowed(q.as_ref()),
                                Cow::Owned(CoreFormula::Conj(_, ref mut q)) => {
                                    Cow::Owned(take_core_box(q))
                                }
                                _ => unreachable!(),
                            };
                            ops.push(Op::Enter(next));
                        }
                        Some((false, q_low)) => {
                            ops.push(Op::ExitConjRightLowered(q_low));
                            let next = match node {
                                Cow::Borrowed(CoreFormula::Conj(p, _)) => Cow::Borrowed(p.as_ref()),
                                Cow::Owned(CoreFormula::Conj(ref mut p, _)) => {
                                    Cow::Owned(take_core_box(p))
                                }
                                _ => unreachable!(),
                            };
                            ops.push(Op::Enter(next));
                        }
                        None => vals.push(elim_one_exr_kernel(sep_tp, node.as_ref())?),
                    }
                }
                _ => vals.push(elim_one_exr_kernel(sep_tp, node.as_ref())?),
            },
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitExAdom => {
                let inner = vals.pop().unwrap();
                vals.push(CoreFormula::ExAdom(Box::new(inner)));
            }
            Op::ExitConjLeftLowered(p_low) => {
                let q = vals.pop().unwrap();
                vals.push(CoreFormula::Conj(Box::new(p_low), Box::new(q)));
            }
            Op::ExitConjRightLowered(q_low) => {
                let p = vals.pop().unwrap();
                vals.push(CoreFormula::Conj(Box::new(p), Box::new(q_low)));
            }
        }
    }
    Ok(vals.pop().unwrap())
}

fn elim_one_exr_kernel(sep_tp: bool, psi: &CoreFormula) -> Result<CoreFormula, RqcCollapseError> {
    let sep = separate_db_with(sep_tp, 0, psi)?;
    let mut templates = Vec::new();
    try_collect_templates(0, &sep, &mut templates)?;

    let mut schemas: Vec<(&ObservationTemplate, usize)> = Vec::new();
    for t in &templates {
        let deg = t.try_degree_bound()?;
        for j in 0..deg {
            schemas.push((t, j));
        }
    }

    let mut candidates = Vec::new();
    candidates.push(zero_candidate_core(&sep)?);
    for mode in [OneRootMode::Root, OneRootMode::Below, OneRootMode::Above] {
        for &(t, j) in &schemas {
            candidates.push(one_candidate_core(mode, &sep, t, j)?);
        }
    }
    for (idx1, &(t1, j1)) in schemas.iter().enumerate() {
        for &(t2, j2) in &schemas[idx1..] {
            candidates.push(midpoint_candidate_core(&sep, t1, t2, j1, j2)?);
        }
    }
    Ok(disjoin_core(candidates))
}

fn collapse_core_inner(sep_tp: bool, f: &CoreFormula) -> Result<CoreFormula, RqcCollapseError> {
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
    let mut ops = vec![Op::Enter(f)];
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
                let collapsed = vals.pop().unwrap();
                vals.push(elim_one_exr(sep_tp, &collapsed)?);
            }
        }
    }
    Ok(vals.pop().unwrap())
}

/// Bottom-up compile-time RQC collapse (`fmt.pdf` Theorem 13.19, `CRV.rqcCollapseCoreWith`),
/// validating `NoBoundRealTp` (when `!sep_tp`) or `TimesInDataDomain` on `trace` (when `sep_tp`
/// and bound `Tp(v)` occurs under `ExR`).
pub fn rqc_collapse_core_with(
    sep_tp: bool,
    f: &CoreFormula,
    trace: Option<&IndexedTrace>,
) -> Result<CollapsedCoreFormula, RqcCollapseError> {
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
        return Err(RqcCollapseError::InvalidFormula(CompileError::MalformedInterval));
    }
    if let Some(tr) = trace {
        if !tr.is_wf() {
            return Err(RqcCollapseError::MalformedTrace);
        }
    }
    let req_env = f.min_env_len();
    let no_bound_real_tp = has_no_bound_real_tp(f);
    let requires_times = if !sep_tp {
        if !no_bound_real_tp {
            return Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain);
        }
        false
    } else if no_bound_real_tp {
        false
    } else {
        let Some(tr) = trace else {
            return Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain);
        };
        if !trace_times_in_data_domain(tr) {
            return Err(RqcCollapseError::TimesNotInDataDomain);
        }
        true
    };

    let mut formula = collapse_core_inner(sep_tp, f)?;
    if formula.min_env_len() < req_env && req_env > 0 {
        let guard = CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(req_env - 1),
            Poly::Var(req_env - 1),
        ));
        formula = CoreFormula::Conj(Box::new(guard), Box::new(formula));
    }
    let min_env_len = req_env.max(formula.min_env_len());
    Ok(CollapsedCoreFormula {
        formula,
        requires_times_in_data_domain: requires_times,
        min_env_len,
    })
}

/// Bottom-up compile-time RQC collapse (`fmt.pdf` Theorem 13.19, `CRV.rqcCollapseCore`),
/// rejecting formulas with `ExR`-bound `Tp` occurrences (`NoBoundRealTp`).
pub fn rqc_collapse_core(f: &CoreFormula) -> Result<CollapsedCoreFormula, RqcCollapseError> {
    rqc_collapse_core_with(false, f, None)
}

// ============================================================================
// Bounded-Horizon Two-Sided Temporal NRA Compiler & Evaluator
// ============================================================================

impl NraExecutableQuery {
    pub fn is_wf(&self) -> bool {
        nra_query_is_wf(self)
    }
}

fn compile_nra_program(f: &CoreFormula) -> Result<NraExecutableQuery, CompileError> {
    compile_nra_program_with_projection(f, |q| Some(q.symbolic_elim_nra_1_checked()))
        .map(|q| q.expect("unlimited projection always returns a query"))
}

fn compile_nra_program_with_projection(
    f: &CoreFormula,
    mut project: impl FnMut(&QFPolyFormula) -> Option<QFPolyFormula>,
) -> Result<Option<NraExecutableQuery>, CompileError> {
    enum CompileVal {
        Pure(QfPolyNodeVal, u128),
        Temporal(NraExecutableQuery),
    }
    impl CompileVal {
        fn into_query(self) -> NraExecutableQuery {
            match self {
                CompileVal::Pure(v, min_env_u128) => {
                    let min_env = min_env_u128.min(usize::MAX as u128) as usize;
                    let node = if v.node.min_env_len() < min_env && min_env > 0 {
                        let guard = QFPolyFormula::Atom(ArithAtom::new(
                            CmpOp::Eq,
                            Poly::Var(min_env - 1),
                            Poly::Var(min_env - 1),
                        ));
                        QFPolyFormula::Conj(Box::new(guard), Box::new(v.node))
                    } else {
                        v.node
                    };
                    NraExecutableQuery::PureQF(node)
                }
                CompileVal::Temporal(q) => q,
            }
        }
    }
    fn compile_conj(
        lp: QfPolyNodeVal,
        l_min: u128,
        rp: QfPolyNodeVal,
        r_min: u128,
    ) -> (QfPolyNodeVal, u128) {
        if !lp.is_wf || !rp.is_wf {
            return (
                QfPolyNodeVal {
                    node: QFPolyFormula::Conj(Box::new(lp.node), Box::new(rp.node)),
                    is_wf: false,
                    const_val: None,
                },
                l_min.max(r_min),
            );
        }
        if lp.const_val == Some(false) && r_min == 0 {
            return (
                QfPolyNodeVal {
                    node: QFPolyFormula::falsum(),
                    is_wf: true,
                    const_val: Some(false),
                },
                l_min,
            );
        }
        if lp.const_val == Some(true) && l_min == 0 {
            return (rp, r_min);
        }
        if rp.const_val == Some(false) && l_min == 0 {
            return (
                QfPolyNodeVal {
                    node: QFPolyFormula::falsum(),
                    is_wf: true,
                    const_val: Some(false),
                },
                r_min,
            );
        }
        if rp.const_val == Some(true) && r_min == 0 {
            return (lp, l_min);
        }
        (
            QfPolyNodeVal {
                node: QFPolyFormula::Conj(Box::new(lp.node), Box::new(rp.node)),
                is_wf: true,
                const_val: None,
            },
            l_min.max(r_min),
        )
    }
    fn compile_disj(
        lp: QfPolyNodeVal,
        l_min: u128,
        rp: QfPolyNodeVal,
        r_min: u128,
    ) -> (QfPolyNodeVal, u128) {
        if !lp.is_wf || !rp.is_wf {
            return (
                QfPolyNodeVal {
                    node: QFPolyFormula::Disj(Box::new(lp.node), Box::new(rp.node)),
                    is_wf: false,
                    const_val: None,
                },
                l_min.max(r_min),
            );
        }
        if lp.const_val == Some(true) && r_min == 0 {
            return (
                QfPolyNodeVal {
                    node: QFPolyFormula::verum(),
                    is_wf: true,
                    const_val: Some(true),
                },
                l_min,
            );
        }
        if lp.const_val == Some(false) && l_min == 0 {
            return (rp, r_min);
        }
        if rp.const_val == Some(true) && l_min == 0 {
            return (
                QfPolyNodeVal {
                    node: QFPolyFormula::verum(),
                    is_wf: true,
                    const_val: Some(true),
                },
                r_min,
            );
        }
        if rp.const_val == Some(false) && r_min == 0 {
            return (lp, l_min);
        }
        (
            QfPolyNodeVal {
                node: QFPolyFormula::Disj(Box::new(lp.node), Box::new(rp.node)),
                is_wf: true,
                const_val: None,
            },
            l_min.max(r_min),
        )
    }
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
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<CompileVal> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(a) => {
                    let wf = a.all_rats_wf();
                    let min_env = a.min_env_raw_u128();
                    let cv = if wf { arith_atom_try_eval_const(a) } else { None };
                    vals.push(CompileVal::Pure(
                        QfPolyNodeVal {
                            node: QFPolyFormula::Atom(a.clone()),
                            is_wf: wf,
                            const_val: cv,
                        },
                        min_env,
                    ));
                }
                CoreFormula::Rel { rel, args } => vals.push(CompileVal::Temporal(
                    NraExecutableQuery::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    },
                )),
                CoreFormula::Tp(v) => vals.push(CompileVal::Temporal(NraExecutableQuery::Tp(*v))),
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
                let val = vals.pop().unwrap();
                vals.push(match val {
                    CompileVal::Pure(pv, min_env_u128) => {
                        let min_env = min_env_u128.min(usize::MAX as u128) as usize;
                        let comb = qf_poly_combine_neg(pv);
                        if comb.node.min_env_len() < min_env && min_env > 0 {
                            let guard = QFPolyFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::Var(min_env - 1),
                                Poly::Var(min_env - 1),
                            ));
                            CompileVal::Pure(
                                QfPolyNodeVal {
                                    node: QFPolyFormula::Conj(Box::new(guard), Box::new(comb.node)),
                                    is_wf: comb.is_wf,
                                    const_val: comb.const_val,
                                },
                                min_env_u128,
                            )
                        } else {
                            CompileVal::Pure(comb, min_env_u128)
                        }
                    }
                    CompileVal::Temporal(q) => {
                        CompileVal::Temporal(NraExecutableQuery::Neg(Box::new(q)))
                    }
                });
            }
            Op::ExitConj => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(match (l, r) {
                    (CompileVal::Pure(lp, l_min), CompileVal::Pure(rp, r_min)) => {
                        let (node, m) = compile_conj(lp, l_min, rp, r_min);
                        CompileVal::Pure(node, m)
                    }
                    (lv, rv) => CompileVal::Temporal(NraExecutableQuery::Conj(
                        Box::new(lv.into_query()),
                        Box::new(rv.into_query()),
                    )),
                });
            }
            Op::ExitDisj => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(match (l, r) {
                    (CompileVal::Pure(lp, l_min), CompileVal::Pure(rp, r_min)) => {
                        let (node, m) = compile_disj(lp, l_min, rp, r_min);
                        CompileVal::Pure(node, m)
                    }
                    (lv, rv) => CompileVal::Temporal(NraExecutableQuery::Disj(
                        Box::new(lv.into_query()),
                        Box::new(rv.into_query()),
                    )),
                });
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::Prev(i, Box::new(p))));
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::Once(i, Box::new(p))));
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap().into_query();
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::Since(
                    i,
                    Box::new(p),
                    Box::new(q),
                )));
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::Next(i, Box::new(p))));
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::Eventually(
                    i,
                    Box::new(p),
                )));
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap().into_query();
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::Until(
                    i,
                    Box::new(p),
                    Box::new(q),
                )));
            }
            Op::ExitExAdom => {
                let p = vals.pop().unwrap().into_query();
                vals.push(CompileVal::Temporal(NraExecutableQuery::ExAdom(Box::new(p))));
            }
            Op::ExitExR => {
                let val = vals.pop().unwrap();
                vals.push(match val {
                    CompileVal::Pure(pv, pv_min) => {
                        if !pv.is_wf {
                            return Err(CompileError::MalformedInterval);
                        }
                        let Some(mut elim) = project(&pv.node) else {
                            return Ok(None);
                        };
                        let wf = elim.all_rats_wf();
                        let outer_min_u128 = pv_min.saturating_sub(1);
                        let outer_min = outer_min_u128.min(usize::MAX as u128) as usize;
                        let mut cv = if wf { elim.try_eval_const_wf() } else { None };
                        if elim.min_env_len() < outer_min && outer_min > 0 {
                            let guard = QFPolyFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::Var(outer_min - 1),
                                Poly::Var(outer_min - 1),
                            ));
                            elim = QFPolyFormula::Conj(Box::new(guard), Box::new(elim));
                            cv = None;
                        }
                        CompileVal::Pure(
                            QfPolyNodeVal {
                                node: elim,
                                is_wf: wf,
                                const_val: cv,
                            },
                            outer_min_u128,
                        )
                    }
                    CompileVal::Temporal(q) => {
                        CompileVal::Temporal(NraExecutableQuery::ExR(Box::new(q)))
                    }
                });
            }
        }
    }
    Ok(Some(vals.pop().unwrap().into_query()))
}

/// Full-trace evaluator for `CoreFormula`s (such as the unguarded output of `rqc_collapse_core`),
/// validating `trace.is_wf()`, `anchor < trace.ts().len()`, `env` well-formedness, and formula
/// constants/intervals, evaluating `ExAdom` against `trace.active_domain_values()` without slicing.
pub fn eval_core_no_ex_r(
    f: &CoreFormula,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(NraEvalError::MalformedTrace);
    }
    if !env.iter().all(exact_rat_is_wf) {
        return Err(NraEvalError::MalformedEnv);
    }
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
        return Err(NraEvalError::Compile(CompileError::MalformedInterval));
    }
    if env.len() < f.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    let tightened = f.tighten_real_scopes();
    let query = compile_nra_program(&tightened).map_err(NraEvalError::Compile)?;
    let adom = trace.active_domain_values();
    let env_owned = env.to_vec();
    eval_bool_nra_query(&query, trace, &adom, anchor, env_owned)
}

/// Window-local evaluator requiring `trace.is_wf()`, `env` well-formedness,
/// `event_guarded_adom()`, and finite two-sided `horizon()`
/// (`CRV.horizon_locality` / `CrvBlock6/RqcNRA.lean:3094`) before slicing the trace.
pub fn eval_core_no_ex_r_window_local(
    f: &CoreFormula,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(NraEvalError::MalformedTrace);
    }
    if !env.iter().all(exact_rat_is_wf) {
        return Err(NraEvalError::MalformedEnv);
    }
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
        return Err(NraEvalError::Compile(CompileError::MalformedInterval));
    }
    if !f.event_guarded_adom() {
        return Err(NraEvalError::Compile(CompileError::UnguardedAdom));
    }
    if env.len() < f.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    let h = f.horizon_wf();
    let (Some(dm), Some(dp)) = (h.past, h.future) else {
        return Err(NraEvalError::Compile(CompileError::UnboundedHorizon));
    };
    let tightened = f.tighten_real_scopes();
    let query = compile_nra_program(&tightened).map_err(NraEvalError::Compile)?;
    let (window, local_idx) = trace.slice_trace(anchor, &dm, &dp);
    let adom = window.active_domain_values();
    let env_owned = env.to_vec();
    eval_bool_nra_query(&query, &window, &adom, local_idx, env_owned)
}

/// Evaluate a certified [`CollapsedCoreFormula`] over the full trace, verifying `trace.is_wf()`,
/// `anchor < trace.ts().len()`, `env` well-formedness, and `TimesInDataDomain` whenever
/// `requires_times_in_data_domain()`.
pub fn eval_collapsed_core(
    collapsed: &CollapsedCoreFormula,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, RqcCollapseError> {
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(RqcCollapseError::MalformedTrace);
    }
    if !env.iter().all(exact_rat_is_wf) || env.len() < collapsed.min_env_len() {
        return Err(RqcCollapseError::MalformedEnv);
    }
    if collapsed.requires_times_in_data_domain() && !trace_times_in_data_domain(trace) {
        return Err(RqcCollapseError::TimesNotInDataDomain);
    }
    eval_core_no_ex_r(&collapsed.formula, trace, anchor, env).map_err(|e| match e {
        NraEvalError::MalformedTrace => RqcCollapseError::MalformedTrace,
        NraEvalError::MalformedEnv => RqcCollapseError::MalformedEnv,
        NraEvalError::InvalidPlan => RqcCollapseError::InvalidFormula(CompileError::MalformedInterval),
        NraEvalError::Compile(err) => RqcCollapseError::InvalidFormula(err),
    })
}

// A single positive power of the quantified variable has the same image
// as z (odd) or z² (even). This reduction is valid under an existential,
// never for a free variable or across distinct powers of the same binder.
fn reduce_quantified_power(atom: &ArithAtom) -> Option<QFPolyFormula> {
    let diff = SparsePoly::from_poly_wf(&atom.lhs)?.sub(&SparsePoly::from_poly_wf(&atom.rhs)?)?;
    let mut powers = diff.terms.keys().filter_map(|m| match m.first() {
        Some(&(0, exp)) => Some(exp),
        _ => None,
    });
    let d = powers.next()?;
    if d <= 2 || powers.any(|e| e != d) {
        return None;
    }
    let mut terms = BTreeMap::new();
    for (mut m, c) in diff.terms {
        if let Some((0, exp)) = m.first_mut() {
            *exp = if d % 2 == 0 { 2 } else { 1 };
        }
        terms.insert(m, c);
    }
    Some(QFPolyFormula::Atom(ArithAtom::new(
        atom.op, SparsePoly { terms }.to_poly(), Poly::Const(ExactRat::zero()),
    )))
}

fn eval_bool_nra_query(
    q: &NraExecutableQuery,
    trace: &IndexedTrace,
    adom: &[ExactRat],
    i: usize,
    env: Vec<ExactRat>,
) -> Result<bool, NraEvalError> {
    nra_evaluate_with(q, trace, adom, i, env, |body, at, env| {
        eval_nra_quantifier_at(body, trace, adom, at, env)
    })
}

fn eval_nra_quantifier_at(
    body: &NraExecutableQuery,
    trace: &IndexedTrace,
    adom: &[ExactRat],
    i: usize,
    env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    if let NraExecutableQuery::PureQF(QFPolyFormula::Atom(atom)) = body {
        if let Some(reduced) = reduce_quantified_power(atom) {
            let projected = reduced.try_symbolic_elim_nra_1()?;
            return projected.try_eval_rat(env).ok_or(NraEvalError::InvalidPlan);
        }
    }
    let mut symbolic_env: Vec<Option<ExactRat>> = Vec::with_capacity(env.len().saturating_add(1));
    symbolic_env.push(None);
    symbolic_env.extend(env.iter().cloned().map(Some));
    let qf = instantiate_nra_query(body, trace, adom, i, &mut symbolic_env, 1)?;
    if let Some(value) = qf.try_eval_const() {
        return Ok(value);
    }
    if qf.all_rats_wf() {
        if let Some(value) = checked_decide_qf_onevar(&qf, arith_atom_diff)? {
            return Ok(value);
        }
    }
    let eliminated = qf.try_symbolic_elim_nra_1()?;
    eliminated.try_eval_rat(&[]).ok_or(NraEvalError::InvalidPlan)
}

fn instantiate_nra_query(
    q: &NraExecutableQuery,
    trace: &IndexedTrace,
    adom: &[ExactRat],
    i: usize,
    env: &mut Vec<Option<ExactRat>>,
    init_sym_count: usize,
) -> Result<QFPolyFormula, NraEvalError> {
    let wrap_val = |node: QFPolyFormula| -> QfPolyNodeVal {
        let is_wf = node.all_rats_wf();
        let const_val = if is_wf { node.try_eval_const_wf() } else { None };
        QfPolyNodeVal {
            node,
            is_wf,
            const_val,
        }
    };
    enum Op<'a> {
        Enter(&'a NraExecutableQuery, usize),
        ExitNeg,
        AfterConjLeft(&'a NraExecutableQuery, usize),
        ExitConj,
        AfterDisjLeft(&'a NraExecutableQuery, usize),
        ExitDisj,
        ExAdomStep {
            p: &'a NraExecutableQuery,
            cur_i: usize,
            next_idx: usize,
            disjuncts: Vec<QFPolyFormula>,
        },
        ExitExR,
        ExitOrAll(usize),
        ExitAndAll(usize),
        ExitSinceBranch,
    }
    let mut ops = vec![Op::Enter(q, i)];
    let mut vals: Vec<QfPolyNodeVal> = Vec::new();
    let mut sym_count = init_sym_count;
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_i) => match node {
                NraExecutableQuery::PureQF(qf) => {
                    if qf.min_env_len() > env.len() {
                        return Err(NraEvalError::MalformedEnv);
                    }
                    let sub = qf
                        .substitute_atoms_opt(&|a| {
                            let s = instantiate_symbolic_atom(a, env)?;
                            Some(ArithAtom {
                                op: s.op,
                                lhs: simplify_poly(&s.lhs),
                                rhs: simplify_poly(&s.rhs),
                            })
                        })
                        .ok_or(NraEvalError::MalformedEnv)?;
                    vals.push(wrap_val(sub));
                }
                NraExecutableQuery::Rel { rel, args } => {
                    let (node, const_val) = instantiate_symbolic_relation(trace, cur_i, rel, args, env)?;
                    vals.push(QfPolyNodeVal {node, is_wf: true, const_val});
                }
                NraExecutableQuery::Tp(v) => {
                    let (node, const_val) = instantiate_symbolic_tp(trace, cur_i, *v, env)?;
                    vals.push(QfPolyNodeVal {node, is_wf: true, const_val});
                }
                NraExecutableQuery::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p, cur_i));
                }
                NraExecutableQuery::Conj(p, r) => {
                    ops.push(Op::AfterConjLeft(r, cur_i));
                    ops.push(Op::Enter(p, cur_i));
                }
                NraExecutableQuery::Disj(p, r) => {
                    ops.push(Op::AfterDisjLeft(r, cur_i));
                    ops.push(Op::Enter(p, cur_i));
                }
                NraExecutableQuery::ExAdom(p) => {
                    if adom.is_empty() {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    } else {
                        env.insert(0, Some(adom[0].clone()));
                        ops.push(Op::ExAdomStep {
                            p,
                            cur_i,
                            next_idx: 1,
                            disjuncts: Vec::with_capacity(adom.len()),
                        });
                        ops.push(Op::Enter(p, cur_i));
                    }
                }
                NraExecutableQuery::ExR(p) => {
                    sym_count = sym_count.checked_add(1).ok_or(NraEvalError::InvalidPlan)?;
                    env.insert(0, None);
                    ops.push(Op::ExitExR);
                    ops.push(Op::Enter(p, cur_i));
                }
                NraExecutableQuery::Prev(iv, p) => {
                    if cur_i > 0 && iv.contains(&trace.ts()[cur_i].sub(&trace.ts()[cur_i - 1])) {
                        ops.push(Op::Enter(p, cur_i - 1));
                    } else {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    }
                }
                NraExecutableQuery::Next(iv, p) => {
                    if cur_i + 1 < trace.ts().len()
                        && iv.contains(&trace.ts()[cur_i + 1].sub(&trace.ts()[cur_i]))
                    {
                        ops.push(Op::Enter(p, cur_i + 1));
                    } else {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    }
                }
                NraExecutableQuery::Once(iv, p) => {
                    let range = verified_past_window_range(trace.ts(), iv, cur_i);
                    if range.is_empty() {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    } else {
                        ops.push(Op::ExitOrAll(range.len()));
                        for j in range.rev() {
                            ops.push(Op::Enter(p, j));
                        }
                    }
                }
                NraExecutableQuery::Eventually(iv, p) => {
                    let range = verified_future_window_range(trace.ts(), iv, cur_i);
                    if range.is_empty() {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    } else {
                        ops.push(Op::ExitOrAll(range.len()));
                        for j in range.rev() {
                            ops.push(Op::Enter(p, j));
                        }
                    }
                }
                NraExecutableQuery::Since(iv, p, r) => {
                    let range = verified_past_window_range(trace.ts(), iv, cur_i);
                    if range.is_empty() {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    } else {
                        ops.push(Op::ExitOrAll(range.len()));
                        for j in range.rev() {
                            ops.push(Op::ExitSinceBranch);
                            ops.push(Op::ExitAndAll(cur_i - j));
                            for k in ((j + 1)..=cur_i).rev() {
                                ops.push(Op::Enter(p, k));
                            }
                            ops.push(Op::Enter(r, j));
                        }
                    }
                }
                NraExecutableQuery::Until(iv, p, r) => {
                    let range = verified_future_window_range(trace.ts(), iv, cur_i);
                    if range.is_empty() {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::falsum(),
                            is_wf: true,
                            const_val: Some(false),
                        });
                    } else {
                        ops.push(Op::ExitOrAll(range.len()));
                        for j in range.rev() {
                            ops.push(Op::ExitSinceBranch);
                            ops.push(Op::ExitAndAll(j - cur_i));
                            for k in (cur_i..j).rev() {
                                ops.push(Op::Enter(p, k));
                            }
                            ops.push(Op::Enter(r, j));
                        }
                    }
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_neg(p));
            }
            Op::AfterConjLeft(r, cur_i) => {
                if vals.last().unwrap().const_val == Some(false) {
                    *vals.last_mut().unwrap() = QfPolyNodeVal {
                        node: QFPolyFormula::falsum(),
                        is_wf: true,
                        const_val: Some(false),
                    };
                } else {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(r, cur_i));
                }
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_conj(p, q));
            }
            Op::AfterDisjLeft(r, cur_i) => {
                if vals.last().unwrap().const_val == Some(true) {
                    *vals.last_mut().unwrap() = QfPolyNodeVal {
                        node: QFPolyFormula::verum(),
                        is_wf: true,
                        const_val: Some(true),
                    };
                } else {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(r, cur_i));
                }
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(qf_poly_combine_disj(p, q));
            }
            Op::ExAdomStep {
                p,
                cur_i,
                next_idx,
                mut disjuncts,
            } => {
                env.remove(0);
                let sub = vals.pop().unwrap();
                if sub.const_val == Some(true) {
                    vals.push(QfPolyNodeVal {
                        node: QFPolyFormula::verum(),
                        is_wf: true,
                        const_val: Some(true),
                    });
                } else {
                    if sub.const_val != Some(false) {
                        disjuncts.push(sub.node);
                    }
                    if next_idx < adom.len() {
                        env.insert(0, Some(adom[next_idx].clone()));
                        ops.push(Op::ExAdomStep {
                            p,
                            cur_i,
                            next_idx: next_idx + 1,
                            disjuncts,
                        });
                        ops.push(Op::Enter(p, cur_i));
                    } else {
                        vals.push(wrap_val(poly_or_all(disjuncts)));
                    }
                }
            }
            Op::ExitExR => {
                env.remove(0);
                sym_count -= 1;
                let sub = vals.pop().unwrap();
                vals.push(wrap_val(sub.node.try_symbolic_elim_nra_1()?));
            }
            Op::ExitOrAll(count) => {
                let split = vals.len() - count;
                let terms: Vec<_> = vals.drain(split..).map(|v| v.node).collect();
                vals.push(wrap_val(poly_or_all(terms)));
            }
            Op::ExitAndAll(count) => {
                let split = vals.len() - count;
                let terms: Vec<_> = vals.drain(split..).map(|v| v.node).collect();
                vals.push(wrap_val(poly_and_all(terms)));
            }
            Op::ExitSinceBranch => {
                let mids = vals.pop().unwrap();
                let right = vals.pop().unwrap();
                vals.push(qf_poly_combine_conj(right, mids));
            }
        }
    }
    Ok(vals.pop().unwrap().node)
}

/// Checked entry point for evaluating a compiled [`NraCTRAPlan`], delegating to [`eval_nra_plan`].
pub fn try_eval_nra_plan(
    plan: &NraCTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    eval_nra_plan(plan, trace, anchor, env)
}

fn project_query_once(body: &NraExecutableQuery) -> Option<Box<NraExecutableQuery>> {
    let source = prepare_projection_source(body)?;
    let mut projected = false;
    let query = compile_nra_program_with_projection(&source, |q| {
        let q = try_cached_projection(q)?;
        projected = true;
        Some(q)
    }).ok()??;
    projected.then(|| Box::new(query))
}

fn prepare_projection_source(root: &NraExecutableQuery) -> Option<CoreFormula> {
    use NraExecutableQuery::{
        Conj, Disj, Eventually, ExAdom, ExR, Neg, Next, Once, Prev, PureQF, Rel, Since, Tp, Until,
    };

    let mut work = vec![(false, root)];
    let mut values = Vec::new();
    let mut visited = 0;
    let mut has_real_quantifier = false;
    while let Some((build, node)) = work.pop() {
        if !build {
            visited += 1;
            // Avoid rebuilding a large structural plan for optional projection.
            if visited > 128 {
                return None;
            }
            match node {
                PureQF(QFPolyFormula::Atom(a)) => values.push(CoreFormula::Atom(a.clone())),
                // Fresh structural plans have atomic QF leaves.
                PureQF(_) => return None,
                Rel { rel, args } => values.push(CoreFormula::Rel {
                    rel: rel.clone(),
                    args: args.clone(),
                }),
                Tp(v) => values.push(CoreFormula::Tp(*v)),
                Neg(p)
                | ExAdom(p)
                | ExR(p)
                | Prev(_, p)
                | Once(_, p)
                | Next(_, p)
                | Eventually(_, p) => {
                    has_real_quantifier |= matches!(node, ExR(_));
                    work.push((true, node));
                    work.push((false, p));
                }
                Conj(p, q) | Disj(p, q) | Since(_, p, q) | Until(_, p, q) => {
                    work.push((true, node));
                    work.push((false, q));
                    work.push((false, p));
                }
            }
            continue;
        }
        let right = Box::new(values.pop().unwrap());
        let next = match node {
            Neg(_) => CoreFormula::Neg(right),
            ExAdom(_) => CoreFormula::ExAdom(right),
            ExR(_) => CoreFormula::ExR(right),
            Prev(iv, _) => CoreFormula::Prev(iv.clone(), right),
            Once(iv, _) => CoreFormula::Once(iv.clone(), right),
            Next(iv, _) => CoreFormula::Next(iv.clone(), right),
            Eventually(iv, _) => CoreFormula::Eventually(iv.clone(), right),
            Conj(_, _) => CoreFormula::Conj(Box::new(values.pop().unwrap()), right),
            Disj(_, _) => CoreFormula::Disj(Box::new(values.pop().unwrap()), right),
            Since(iv, _, _) => {
                CoreFormula::Since(iv.clone(), Box::new(values.pop().unwrap()), right)
            }
            Until(iv, _, _) => {
                CoreFormula::Until(iv.clone(), Box::new(values.pop().unwrap()), right)
            }
            _ => unreachable!("only operations with children require a build step"),
        };
        values.push(next);
    }
    if has_real_quantifier {
        values.pop()
    } else {
        None
    }
}

fn try_cached_projection(source: &QFPolyFormula) -> Option<QFPolyFormula> {
    let reduced = match source {
        QFPolyFormula::Atom(a) => reduce_quantified_power(a),
        _ => None,
    };
    let qf = reduced.as_ref().unwrap_or(source);
    // Keep speculative projection bounded. Inputs outside this small fragment
    // use concrete instantiation and the normal evaluator instead.
    let mut work = vec![qf];
    let mut atoms = 0;
    let mut monomials = 0;
    while let Some(node) = work.pop() {
        match node {
            QFPolyFormula::Atom(a) => {
                let lhs = SparsePoly::from_poly_wf(&a.lhs)?;
                let rhs = SparsePoly::from_poly_wf(&a.rhs)?;
                atoms += 1;
                monomials += lhs.terms.len() + rhs.terms.len();
                if atoms > 4 || monomials > 16 {
                    return None;
                }
                if lhs.terms.keys().chain(rhs.terms.keys()).any(|m| {
                    m.iter()
                        .any(|&(v, exponent)| exponent > if v == 0 { 2 } else { 4 })
                }) {
                    return None;
                }
            }
            QFPolyFormula::Neg(p) => work.push(p),
            QFPolyFormula::Conj(p, q) | QFPolyFormula::Disj(p, q) => {
                work.push(q);
                work.push(p);
            }
        }
    }
    Some(qf.symbolic_elim_nra_1_checked())
}

verus! {

spec fn nra_symbolic_query(q:NraExecutableQuery,t:IndexedTrace,i:int,e:Seq<real>) -> bool {
    crate::compiler::lra_eval_tree(nra_eval_tree(q),t,i,e,0,t.ts_spec().len() as int)
}

spec fn nra_single_refines(
    out:QFPolyFormula,q:NraExecutableQuery,t:IndexedTrace,i:int,layout:Seq<Option<ExactRat>>,
) -> bool {
    &&& nra_qf_wf(out)
    &&& forall|s:Seq<real>| symbolic_count(layout)<=s.len() ==> #[trigger]
        qf_symbolic_eval(out,s)==nra_symbolic_query(q,t,i,symbolic_assignment(layout,s))
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_atom(
    a:ArithAtom,b:ArithAtom,t:IndexedTrace,i:int,layout:Seq<Option<ExactRat>>,
)
    requires a.op==b.op,symbolic_poly_refines(b.lhs,a.lhs,layout),symbolic_poly_refines(b.rhs,a.rhs,layout),
    ensures nra_single_refines(QFPolyFormula::Atom(b),NraExecutableQuery::PureQF(QFPolyFormula::Atom(a)),t,i,layout),
{
    assert(nra_qf_wf(QFPolyFormula::Atom(b)));
    assert forall|s:Seq<real>| symbolic_count(layout)<=s.len() implies #[trigger]
        qf_symbolic_eval(QFPolyFormula::Atom(b),s)==nra_symbolic_query(
            NraExecutableQuery::PureQF(QFPolyFormula::Atom(a)),t,i,symbolic_assignment(layout,s)) by {
        use crate::compiler::lra_real_poly_eval;
        let e=symbolic_assignment(layout,s);
        assert(lra_real_poly_eval(lra_poly_view(a.lhs),e).is_some());
        assert(lra_real_poly_eval(lra_poly_view(a.rhs),e).is_some());
        assert(lra_real_poly_eval(lra_poly_view(b.lhs),s)==lra_real_poly_eval(lra_poly_view(a.lhs),e));
        assert(lra_real_poly_eval(lra_poly_view(b.rhs),s)==lra_real_poly_eval(lra_poly_view(a.rhs),e));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_rel(
    args:Vec<usize>,rel:String,t:IndexedTrace,i:int,layout:Seq<Option<ExactRat>>,s:Seq<real>,
)
    requires all_symbolic_args_bound(args@,layout),
    ensures snapshot_symbolic_rel(t.snapshots_spec()[i],rel@,args@,layout,s)==
        nra_symbolic_query(NraExecutableQuery::Rel{rel,args},t,i,symbolic_assignment(layout,s)),
{
    let e=symbolic_assignment(layout,s);
    let params=Seq::new(args@.len(),|j:int| LraPoly::Var(args@[j] as int));
    let cast=Seq::new(args@.len(),|j:int| args@[j] as int);
    assert(params =~= Seq::new(cast.len(),|j:int| LraPoly::Var(cast[j])));
    assert forall|k:int| 0<=k<params.len() implies #[trigger] crate::compiler::lra_real_poly_eval(params[k],e)
        == Some(e[args@[k] as int]) by {
        assert(params[k]==LraPoly::Var(args@[k] as int));
        assert(args@[k]<layout.len());
    }
    assert forall|k:int| 0<=k<params.len() implies #[trigger] crate::compiler::lra_real_poly_eval(params[k],e).is_some() by {};
    assert(Seq::new(params.len(),|j:int| crate::compiler::lra_real_poly_eval(params[j],e).unwrap())
        =~= Seq::new(args@.len(),|j:int| e[args@[j] as int]));
}

spec fn nra_single_time_window(
    iv:Interval,t:IndexedTrace,i:int,j:int,past:bool,
) -> bool {
    let ts=t.ts_spec();
    let a=lra_rat_value(ts[i].view_rat());
    let b=lra_rat_value(ts[j].view_rat());
    if past { j<=i && crate::compiler::lra_real_interval(iv,a-b) }
    else { i<=j && crate::compiler::lra_real_interval(iv,b-a) }
}

#[verifier::spinoff_prover]
fn nra_single_adjacent(
    t:&IndexedTrace,i:usize,iv:&Interval,past:bool,
) -> (out:Option<usize>)
    requires t.wf_spec(),i<t.ts_spec().len(),iv.wf(),
    ensures
        out.is_some() ==> out.unwrap()<t.ts_spec().len() && (if past {out.unwrap()+1==i} else {out.unwrap()==i+1}),
        forall|j:int| 0<=j<t.ts_spec().len() && (if past {j+1==i} else {j==i+1}) ==>
            (out==Some(j as usize)) == #[trigger] nra_single_time_window(*iv,*t,i as int,j,past),
{
    let ts=t.ts();
    let j=if past {
        if i==0 {return None;}
        i-1
    } else {
        if i+1>=ts.len() {return None;}
        i+1
    };
    let span=if past {ts[i].sub(&ts[j])} else {ts[j].sub(&ts[i])};
    let contains=iv.contains(&span);
    proof {
        let a=if past {ts@[i as int].view_rat()} else {ts@[j as int].view_rat()};
        let b=if past {ts@[j as int].view_rat()} else {ts@[i as int].view_rat()};
        let diff=crate::num::rat_sub(a,b);
        crate::locality::lemma_time_shift(a,b);
        crate::locality::lemma_real_fraction_order(span.view_rat(),diff);
        crate::ast_macros::lemma_time_window_member_rat(ts@,*iv,i as int,j as int,past);
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),span.view_rat());
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),diff);
        if let crate::interval::RightBound::Finite(ref q)=iv.right {
            crate::locality::lemma_real_fraction_order(span.view_rat(),q.view_rat());
            crate::locality::lemma_real_fraction_order(diff,q.view_rat());
        }
        assert(contains==nra_single_time_window(*iv,*t,i as int,j as int,past));
    }
    if contains {Some(j)} else {None}
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_window(
    q:NraExecutableQuery,p:NraExecutableQuery,iv:Interval,t:IndexedTrace,
    i:int,lo:int,hi:int,past:bool,e:Seq<real>,
)
    requires t.wf_spec(),iv.wf(),0<=i<t.ts_spec().len(),
        q==(if past {NraExecutableQuery::Once(iv,Box::new(p))} else {NraExecutableQuery::Eventually(iv,Box::new(p))}),
        0<=lo<=hi<=t.ts_spec().len(),
        forall|j:int| 0<=j<t.ts_spec().len() ==> (lo<=j<hi)==
            #[trigger] crate::ast_macros::time_window_member(t.ts_spec(),iv,i,j,past),
    ensures nra_symbolic_query(q,t,i,e)==(exists|j:int| lo<=j<hi && #[trigger] nra_symbolic_query(p,t,j,e)),
{
    let ts=t.ts_spec();
    assert forall|j:int| 0<=j<ts.len() implies
        nra_single_time_window(iv,t,i,j,past)==#[trigger] crate::ast_macros::time_window_member(ts,iv,i,j,past) by {};
    if nra_symbolic_query(q,t,i,e) {
        let j=choose|j:int| #![trigger ts[j]] 0<=j<ts.len() && nra_single_time_window(iv,t,i,j,past)
            && nra_symbolic_query(p,t,j,e);
        assert(crate::ast_macros::time_window_member(ts,iv,i,j,past));
        assert(lo<=j<hi);
    }
    if exists|j:int| lo<=j<hi && #[trigger] nra_symbolic_query(p,t,j,e) {
        let j=choose|j:int| lo<=j<hi && #[trigger] nra_symbolic_query(p,t,j,e);
        assert(crate::ast_macros::time_window_member(ts,iv,i,j,past));
        assert(nra_single_time_window(iv,t,i,j,past));
        assert(nra_symbolic_query(q,t,i,e));
    }
}

spec fn nra_single_point(
    p:NraExecutableQuery,t:IndexedTrace,lo:int,layout:Seq<Option<ExactRat>>,forms:Seq<QFPolyFormula>,k:int,
) -> bool {
    nra_single_refines(forms[k],p,t,k+lo,layout)
}

spec fn nra_single_points(
    p:NraExecutableQuery,t:IndexedTrace,lo:int,hi:int,layout:Seq<Option<ExactRat>>,forms:Seq<QFPolyFormula>,
) -> bool {
    &&& forms.len()==hi-lo
    &&& forall|k:int| 0<=k<forms.len() ==> #[trigger] nra_single_point(p,t,lo,layout,forms,k)
}

proof fn lemma_nra_single_batch(forms:Seq<QFPolyFormula>,s:Seq<real>)
    ensures symbolic_qf_batch(forms,false,s)==(exists|j:int| 0<=j<forms.len() && #[trigger] qf_symbolic_eval(forms[j],s)),
    decreases forms.len(),
{
    if forms.len()>0 {
        let prefix=forms.drop_last();
        lemma_nra_single_batch(prefix,s);
        if qf_symbolic_eval(forms.last(),s) {
            assert(forms[forms.len() as int-1]==forms.last());
        }
        if symbolic_qf_batch(prefix,false,s) {
            let j=choose|j:int| 0<=j<prefix.len() && #[trigger] qf_symbolic_eval(prefix[j],s);
            assert(forms[j]==prefix[j]);
        }
        if exists|j:int| 0<=j<forms.len() && #[trigger] qf_symbolic_eval(forms[j],s) {
            let j=choose|j:int| 0<=j<forms.len() && #[trigger] qf_symbolic_eval(forms[j],s);
            if j<prefix.len() {assert(forms[j]==prefix[j]);}
            else {assert(forms[j]==forms.last());}
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_points(
    p:NraExecutableQuery,t:IndexedTrace,lo:int,hi:int,layout:Seq<Option<ExactRat>>,forms:Seq<QFPolyFormula>,s:Seq<real>,
)
    requires nra_single_points(p,t,lo,hi,layout,forms),symbolic_count(layout)<=s.len(),
    ensures symbolic_qf_batch(forms,false,s)==(exists|j:int| lo<=j<hi &&
        #[trigger] nra_symbolic_query(p,t,j,symbolic_assignment(layout,s))),
{
    let e=symbolic_assignment(layout,s);
    lemma_nra_single_batch(forms,s);
    if symbolic_qf_batch(forms,false,s) {
        let k=choose|k:int| 0<=k<forms.len() && #[trigger] qf_symbolic_eval(forms[k],s);
        assert(nra_single_point(p,t,lo,layout,forms,k));
        assert(nra_single_refines(forms[k],p,t,k+lo,layout));
        assert(nra_symbolic_query(p,t,k+lo,e));
    }
    if exists|j:int| lo<=j<hi && #[trigger] nra_symbolic_query(p,t,j,e) {
        let j=choose|j:int| lo<=j<hi && #[trigger] nra_symbolic_query(p,t,j,e);
        assert(nra_single_point(p,t,lo,layout,forms,j-lo));
        assert(nra_single_refines(forms[j-lo],p,t,j,layout));
        assert(qf_symbolic_eval(forms[j-lo],s));
    }
}

fn nra_single_prepend(value:&ExactRat,layout:&[Option<ExactRat>]) -> (out:Vec<Option<ExactRat>>)
    requires value.wf(),symbolic_layout_wf(layout@),
    ensures out@ =~= seq![Some(*value)]+layout@,symbolic_layout_wf(out@),
{
    let mut out=Vec::new();
    out.push(Some(value.clone_rat()));
    let mut k=0;
    while k<layout.len()
        invariant k<=layout@.len(),out@ =~= seq![Some(*value)]+layout@.take(k as int),value.wf(),symbolic_layout_wf(layout@),
        decreases layout@.len()-k,
    {
        let v=match &layout[k] {Some(x)=>Some(x.clone_rat()),None=>None};
        out.push(v);
        k+=1;
        assert(out@ =~= seq![Some(*value)]+layout@.take(k as int));
    }
    proof {
        assert(out@ =~= seq![Some(*value)]+layout@);
        assert forall|j:int| 0<=j<out@.len() && (#[trigger] out@[j]).is_some()
            implies out@[j].unwrap().wf() by {
            if j>0 {assert(out@[j]==layout@[j-1]);}
        }
    }
    out
}

spec fn nra_single_adom_point(
    p:NraExecutableQuery,t:IndexedTrace,i:int,layout:Seq<Option<ExactRat>>,adom:Seq<ExactRat>,
    forms:Seq<QFPolyFormula>,k:int,
) -> bool {
    nra_single_refines(forms[k],p,t,i,seq![Some(adom[k])]+layout)
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_adom(
    p:NraExecutableQuery,t:IndexedTrace,i:int,layout:Seq<Option<ExactRat>>,adom:Seq<ExactRat>,
    forms:Seq<QFPolyFormula>,s:Seq<real>,
)
    requires nra_domain_covers(adom,t),forms.len()==adom.len(),symbolic_count(layout)<=s.len(),
        forall|k:int| 0<=k<forms.len() ==> #[trigger] nra_single_adom_point(p,t,i,layout,adom,forms,k),
    ensures symbolic_qf_batch(forms,false,s)==
        nra_symbolic_query(NraExecutableQuery::ExAdom(Box::new(p)),t,i,symbolic_assignment(layout,s)),
{
    let e=symbolic_assignment(layout,s);
    let hi=t.ts_spec().len() as int;
    lemma_nra_single_batch(forms,s);
    if symbolic_qf_batch(forms,false,s) {
        let k=choose|k:int| 0<=k<forms.len() && #[trigger] qf_symbolic_eval(forms[k],s);
        let x=adom[k];
        let z=lra_rat_value(x.view_rat());
        assert(nra_single_adom_point(p,t,i,layout,adom,forms,k));
        lemma_symbolic_assignment_adom(layout,s,x);
        assert(nra_symbolic_query(p,t,i,seq![z]+e));
        assert(crate::compiler::lra_eval_active_domain(t,z,0,hi));
    }
    if nra_symbolic_query(NraExecutableQuery::ExAdom(Box::new(p)),t,i,e) {
        let z=choose|z:real| #[trigger] crate::compiler::lra_eval_active_domain(t,z,0,hi)
            && nra_symbolic_query(p,t,i,seq![z]+e);
        let k=choose|k:int| 0<=k<adom.len() && #[trigger] lra_rat_value(adom[k].view_rat())==z;
        assert(nra_single_adom_point(p,t,i,layout,adom,forms,k));
        lemma_symbolic_assignment_adom(layout,s,adom[k]);
        assert(qf_symbolic_eval(forms[k],s));
    }
}

#[allow(dead_code)] // Used only by the symbolic range proofs.
ghost struct NraSingleBand {
    guard: NraExecutableQuery,
    witness: NraExecutableQuery,
    anchor: usize,
    past: bool,
}

spec fn nra_single_guard_range(b:NraSingleBand,j:int) -> (int,int) {
    if b.past { (j+1,b.anchor as int+1) } else { (b.anchor as int,j) }
}

spec fn nra_single_guarded_branch(b:NraSingleBand,t:IndexedTrace,j:int,e:Seq<real>) -> bool {
    let (lo,hi)=nra_single_guard_range(b,j);
    nra_symbolic_query(b.witness,t,j,e)
        && (forall|k:int| lo<=k<hi ==> #[trigger] nra_symbolic_query(b.guard,t,k,e))
}

spec fn nra_single_guarded_result(
    b:NraSingleBand,t:IndexedTrace,j:int,layout:Seq<Option<ExactRat>>,out:QFPolyFormula,
) -> bool {
    &&& nra_qf_wf(out)
    &&& forall|s:Seq<real>| symbolic_count(layout)<=s.len() ==> #[trigger]
        qf_symbolic_eval(out,s)==nra_single_guarded_branch(b,t,j,symbolic_assignment(layout,s))
}

spec fn nra_single_guarded_at(
    b:NraSingleBand,t:IndexedTrace,lo:int,layout:Seq<Option<ExactRat>>,forms:Seq<QFPolyFormula>,k:int,
) -> bool {
    nra_single_guarded_result(b,t,lo+k,layout,forms[k])
}

proof fn lemma_nra_single_all(forms:Seq<QFPolyFormula>,s:Seq<real>)
    ensures symbolic_qf_batch(forms,true,s)==
        (forall|k:int| 0<=k<forms.len() ==> #[trigger] qf_symbolic_eval(forms[k],s)),
    decreases forms.len(),
{
    if forms.len()>0 {
        let prefix=forms.drop_last();
        lemma_nra_single_all(prefix,s);
        if symbolic_qf_batch(forms,true,s) {
            assert forall|k:int| 0<=k<forms.len() implies #[trigger] qf_symbolic_eval(forms[k],s) by {
                if k<prefix.len() { assert(forms[k]==prefix[k]); }
                else { assert(forms[k]==forms.last()); }
            }
        }
        if forall|k:int| 0<=k<forms.len() ==> #[trigger] qf_symbolic_eval(forms[k],s) {
            assert forall|k:int| 0<=k<prefix.len() implies #[trigger] qf_symbolic_eval(prefix[k],s) by {
                assert(prefix[k]==forms[k]);
            }
            assert(forms[forms.len() as int-1]==forms.last());
            assert(qf_symbolic_eval(forms.last(),s));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_guards(
    b:NraSingleBand,t:IndexedTrace,j:int,layout:Seq<Option<ExactRat>>,forms:Seq<QFPolyFormula>,s:Seq<real>,
)
    requires nra_single_points(b.guard,t,nra_single_guard_range(b,j).0,nra_single_guard_range(b,j).1,layout,forms),
        symbolic_count(layout)<=s.len(),
    ensures symbolic_qf_batch(forms,true,s)==(forall|k:int|
        nra_single_guard_range(b,j).0<=k<nra_single_guard_range(b,j).1 ==>
            #[trigger] nra_symbolic_query(b.guard,t,k,symbolic_assignment(layout,s))),
{
    let (lo,hi)=nra_single_guard_range(b,j);
    let e=symbolic_assignment(layout,s);
    lemma_nra_single_all(forms,s);
    if symbolic_qf_batch(forms,true,s) {
        assert forall|k:int| lo<=k<hi implies #[trigger] nra_symbolic_query(b.guard,t,k,e) by {
            assert(nra_single_point(b.guard,t,lo,layout,forms,k-lo));
            assert(qf_symbolic_eval(forms[k-lo],s));
        }
    }
    if forall|k:int| lo<=k<hi ==> #[trigger] nra_symbolic_query(b.guard,t,k,e) {
        assert forall|k:int| 0<=k<forms.len() implies #[trigger] qf_symbolic_eval(forms[k],s) by {
            assert(nra_single_point(b.guard,t,lo,layout,forms,k));
            assert(nra_symbolic_query(b.guard,t,k+lo,e));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_guarded_window(
    q:NraExecutableQuery,b:NraSingleBand,iv:Interval,t:IndexedTrace,lo:int,hi:int,e:Seq<real>,
)
    requires t.wf_spec(),iv.wf(),b.anchor<t.ts_spec().len(),0<=lo<=hi<=t.ts_spec().len(),
        q==(if b.past {NraExecutableQuery::Since(iv,Box::new(b.guard),Box::new(b.witness))}
            else {NraExecutableQuery::Until(iv,Box::new(b.guard),Box::new(b.witness))}),
        forall|j:int| 0<=j<t.ts_spec().len() ==> (lo<=j<hi)==
            #[trigger] crate::ast_macros::time_window_member(t.ts_spec(),iv,b.anchor as int,j,b.past),
    ensures nra_symbolic_query(q,t,b.anchor as int,e)==
        (exists|j:int|lo<=j<hi && #[trigger] nra_single_guarded_branch(b,t,j,e)),
{
    let ts=t.ts_spec();
    let i=b.anchor as int;
    assert forall|j:int| 0<=j<ts.len() implies
        nra_single_time_window(iv,t,i,j,b.past)==#[trigger] crate::ast_macros::time_window_member(ts,iv,i,j,b.past) by {};
    if nra_symbolic_query(q,t,i,e) {
        assert(exists|j:int| #![trigger ts[j]] 0<=j<ts.len() && nra_single_time_window(iv,t,i,j,b.past)
            && nra_symbolic_query(b.witness,t,j,e)
            && (forall|k:int| #[trigger] crate::compiler::lra_eval_in_range(k,0,ts.len() as int) ==>
                ((if b.past {j<k<=i} else {i<=k<j}) ==> nra_symbolic_query(b.guard,t,k,e))));
        let j=choose|j:int| #![trigger ts[j]] 0<=j<ts.len() && nra_single_time_window(iv,t,i,j,b.past)
            && nra_symbolic_query(b.witness,t,j,e)
            && (forall|k:int| #[trigger] crate::compiler::lra_eval_in_range(k,0,ts.len() as int) ==>
                ((if b.past {j<k<=i} else {i<=k<j}) ==> nra_symbolic_query(b.guard,t,k,e)));
        assert(crate::ast_macros::time_window_member(ts,iv,i,j,b.past));
        assert(lo<=j<hi);
        let (start,end)=nra_single_guard_range(b,j);
        assert forall|k:int| start<=k<end implies #[trigger] nra_symbolic_query(b.guard,t,k,e) by {
            assert(crate::compiler::lra_eval_in_range(k,0,ts.len() as int));
        }
        assert(nra_single_guarded_branch(b,t,j,e));
    }
    if exists|j:int|lo<=j<hi && #[trigger] nra_single_guarded_branch(b,t,j,e) {
        let j=choose|j:int|lo<=j<hi && #[trigger] nra_single_guarded_branch(b,t,j,e);
        assert(crate::ast_macros::time_window_member(ts,iv,i,j,b.past));
        assert(nra_single_time_window(iv,t,i,j,b.past));
        assert forall|k:int| #[trigger] crate::compiler::lra_eval_in_range(k,0,ts.len() as int) &&
            (if b.past {j<k<=i} else {i<=k<j}) implies nra_symbolic_query(b.guard,t,k,e) by {
            let (start,end)=nra_single_guard_range(b,j);
            assert(start<=k<end);
        }
        assert(nra_symbolic_query(q,t,i,e));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_nra_single_guarded_parts(
    b:NraSingleBand,t:IndexedTrace,lo:int,hi:int,layout:Seq<Option<ExactRat>>,
    forms:Seq<QFPolyFormula>,s:Seq<real>,
)
    requires forms.len()==hi-lo,symbolic_count(layout)<=s.len(),
        forall|k:int| 0<=k<forms.len() ==> #[trigger] nra_single_guarded_at(b,t,lo,layout,forms,k),
    ensures symbolic_qf_batch(forms,false,s)==
        (exists|j:int|lo<=j<hi && #[trigger] nra_single_guarded_branch(b,t,j,symbolic_assignment(layout,s))),
{
    let e=symbolic_assignment(layout,s);
    lemma_nra_single_batch(forms,s);
    if symbolic_qf_batch(forms,false,s) {
        let k=choose|k:int| 0<=k<forms.len() && #[trigger] qf_symbolic_eval(forms[k],s);
        assert(nra_single_guarded_at(b,t,lo,layout,forms,k));
        assert(nra_single_guarded_branch(b,t,k+lo,e));
    }
    if exists|j:int|lo<=j<hi && #[trigger] nra_single_guarded_branch(b,t,j,e) {
        let j=choose|j:int|lo<=j<hi && #[trigger] nra_single_guarded_branch(b,t,j,e);
        assert(nra_single_guarded_at(b,t,lo,layout,forms,j-lo));
        assert(qf_symbolic_eval(forms[j-lo],s));
    }
}

#[verifier::spinoff_prover]
fn nra_single_instantiate(
    q:&NraExecutableQuery,t:&IndexedTrace,adom:&[ExactRat],i:usize,layout:&[Option<ExactRat>],depth:usize,steps:&mut usize,
) -> (out:Option<QFPolyFormula>)
    requires nra_query_wf_spec(*q),t.wf_spec(),nra_domain_covers(adom@,*t),i<t.ts_spec().len(),symbolic_layout_wf(layout@),
    ensures out.is_some() ==> nra_single_refines(out.unwrap(),*q,*t,i as int,layout@),
    decreases depth,
{
    if depth==0 || *steps==0 {return None;}
    *steps-=1;
    match q {
        NraExecutableQuery::PureQF(QFPolyFormula::Atom(a))=>{
            let b=instantiate_symbolic_atom(a,layout)?;
            proof {lemma_nra_single_atom(*a,b,*t,i as int,layout@);}
            Some(QFPolyFormula::Atom(b))
        },
        NraExecutableQuery::Rel{rel,args}=>{
            let (f,_)=instantiate_symbolic_relation(t,i,rel.as_str(),args.as_slice(),layout).ok()?;
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(f,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    lemma_nra_single_rel(*args,*rel,*t,i as int,layout@,s);
                }
            }
            Some(f)
        },
        NraExecutableQuery::Tp(v)=>{
            let (f,_)=instantiate_symbolic_tp(t,i,*v,layout).ok()?;
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(f,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    assert(symbolic_assignment(layout@,s).len()==layout@.len());
                }
            }
            Some(f)
        },
        NraExecutableQuery::Neg(p)=>{
            let f=nra_single_instantiate(p,t,adom,i,layout,depth-1,steps)?;
            let out=QFPolyFormula::Neg(Box::new(f));
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(out,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    assert(qf_symbolic_eval(f,s)==nra_symbolic_query(**p,*t,i as int,symbolic_assignment(layout@,s)));
                }
            }
            Some(out)
        },
        NraExecutableQuery::Conj(p,r)|NraExecutableQuery::Disj(p,r)=>{
            let left=nra_single_instantiate(p,t,adom,i,layout,depth-1,steps)?;
            let right=nra_single_instantiate(r,t,adom,i,layout,depth-1,steps)?;
            let and=matches!(q,NraExecutableQuery::Conj(..));
            let out=if and {QFPolyFormula::Conj(Box::new(left),Box::new(right))}
                else {QFPolyFormula::Disj(Box::new(left),Box::new(right))};
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(out,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    let e=symbolic_assignment(layout@,s);
                    assert(qf_symbolic_eval(left,s)==nra_symbolic_query(**p,*t,i as int,e));
                    assert(qf_symbolic_eval(right,s)==nra_symbolic_query(**r,*t,i as int,e));
                }
            }
            Some(out)
        },
        NraExecutableQuery::ExAdom(p)=>{
            if adom.len()>32 {return None;}
            let mut k=0;
            let mut parts=Vec::new();
            while k<adom.len()
                invariant
                    depth>0,t.wf_spec(),i<t.ts_spec().len(),nra_query_wf_spec(**p),symbolic_layout_wf(layout@),
                    nra_domain_covers(adom@,*t),k<=adom@.len(),parts@.len()==k,symbolic_qf_batch_wf(parts@),
                    forall|j:int| 0<=j<parts@.len() ==>
                        #[trigger] nra_single_adom_point(**p,*t,i as int,layout@,adom@,parts@,j),
                decreases adom.len()-k,
            {
                let raised=nra_single_prepend(&adom[k],layout);
                let f=nra_single_instantiate(p,t,adom,i,&raised,depth-1,steps)?;
                let ghost old=parts@;
                parts.push(f);
                proof {
                    assert forall|j:int| 0<=j<parts@.len() implies
                        #[trigger] nra_single_adom_point(**p,*t,i as int,layout@,adom@,parts@,j) by {
                        if j<old.len() {
                            assert(parts@[j]==old[j]);
                            assert(nra_single_adom_point(**p,*t,i as int,layout@,adom@,old,j));
                        }
                    }
                    assert forall|j:int| 0<=j<parts@.len() implies #[trigger] nra_qf_wf(parts@[j]) by {
                        if j<old.len() {assert(parts@[j]==old[j]);}
                    }
                }
                k+=1;
            }
            let ghost terms=parts@;
            let out=assemble_symbolic_qf(parts,false);
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(out,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    lemma_nra_single_adom(**p,*t,i as int,layout@,adom@,terms,s);
                }
            }
            Some(out)
        },
        NraExecutableQuery::Prev(iv,p)|NraExecutableQuery::Next(iv,p)=>{
            let past=matches!(q,NraExecutableQuery::Prev(..));
            let x=nra_single_adjacent(t,i,iv,past);
            let f=match x {
                Some(j)=>nra_single_instantiate(p,t,adom,j,layout,depth-1,steps)?,
                None=>symbolic_constant_formula(false),
            };
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(f,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    let e=symbolic_assignment(layout@,s);
                    let j=if past {i as int-1} else {i as int+1};
                    if 0<=j<t.ts_spec().len() {
                        assert((x==Some(j as usize))==nra_single_time_window(*iv,*t,i as int,j,past));
                    }
                    if x.is_some() {
                        assert(x.unwrap() as int==j);
                        assert(qf_symbolic_eval(f,s)==nra_symbolic_query(**p,*t,j,e));
                    }
                }
            }
            Some(f)
        },
        NraExecutableQuery::Once(iv,p)|NraExecutableQuery::Eventually(iv,p)=>{
            let past=matches!(q,NraExecutableQuery::Once(..));
            let ts=t.ts();
            let range=if past {verified_past_window_range(ts,iv,i)}
                else {verified_future_window_range(ts,iv,i)};
            if range.end-range.start>32 {return None;}
            let mut k=range.start;
            let mut parts=Vec::new();
            while k<range.end
                invariant
                    depth>0,t.wf_spec(),i<t.ts_spec().len(),iv.wf(),nra_query_wf_spec(**p),symbolic_layout_wf(layout@),
                    range.start<=k<=range.end<=t.ts_spec().len(),nra_domain_covers(adom@,*t),
                    nra_single_points(**p,*t,range.start as int,k as int,layout@,parts@),
                    symbolic_qf_batch_wf(parts@),
                decreases range.end-k,
            {
                let piece=nra_single_instantiate(p,t,adom,k,layout,depth-1,steps)?;
                let ghost old=parts@;
                parts.push(piece);
                proof {
                    assert forall|j:int| 0<=j<parts@.len() implies
                        #[trigger] nra_single_point(**p,*t,range.start as int,layout@,parts@,j) by {
                        if j<old.len() {
                            assert(parts@[j]==old[j]);
                            assert(nra_single_point(**p,*t,range.start as int,layout@,old,j));
                        } else { assert(parts@[j]==piece); }
                    }
                    assert forall|j:int| 0<=j<parts@.len() implies #[trigger] nra_qf_wf(parts@[j]) by {
                        if j<old.len() { assert(parts@[j]==old[j]); }
                    }
                }
                k+=1;
            }
            let ghost terms=parts@;
            let out=assemble_symbolic_qf(parts,false);
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(out,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    let e=symbolic_assignment(layout@,s);
                    lemma_nra_single_points(**p,*t,range.start as int,range.end as int,layout@,terms,s);
                    lemma_nra_single_window(*q,**p,*iv,*t,i as int,range.start as int,range.end as int,past,e);
                }
            }
            Some(out)
        },
        NraExecutableQuery::Since(iv,p,r)|NraExecutableQuery::Until(iv,p,r)=>{
            let past=matches!(q,NraExecutableQuery::Since(..));
            let ghost b=NraSingleBand{guard:**p,witness:**r,anchor:i,past};
            let ts=t.ts();
            let range=if past {verified_past_window_range(ts,iv,i)}
                else {verified_future_window_range(ts,iv,i)};
            if range.end-range.start>32 {return None;}
            let mut j=range.start;
            let mut clauses=Vec::new();
            while j<range.end
                invariant
                    depth>0,t.wf_spec(),i<t.ts_spec().len(),nra_domain_covers(adom@,*t),
                    b==(NraSingleBand{guard:**p,witness:**r,anchor:i,past}),
                    symbolic_layout_wf(layout@),nra_query_wf_spec(**p),nra_query_wf_spec(**r),
                    range.start<=j<=range.end<=t.ts_spec().len(),
                    past ==> range.end<=i+1,
                    !past ==> i<=range.start,
                    clauses@.len()==j-range.start,symbolic_qf_batch_wf(clauses@),
                    forall|k:int| 0<=k<clauses@.len() ==>
                        #[trigger] nra_single_guarded_at(b,*t,range.start as int,layout@,clauses@,k),
                decreases range.end-j,
            {
                let w=nra_single_instantiate(r,t,adom,j,layout,depth-1,steps)?;
                let (lo,hi)=if past {(j+1,i+1)} else {(i,j)};
                if hi-lo>*steps {return None;}
                assert((lo as int,hi as int)==nra_single_guard_range(b,j as int));
                let mut k=lo;
                let mut guards=Vec::new();
                while k<hi
                    invariant
                        depth>0,t.wf_spec(),nra_domain_covers(adom@,*t),symbolic_layout_wf(layout@),
                        nra_query_wf_spec(**p),lo<=k<=hi<=t.ts_spec().len(),
                        nra_single_points(**p,*t,lo as int,k as int,layout@,guards@),
                        symbolic_qf_batch_wf(guards@),
                    decreases hi-k,
                {
                    let g=nra_single_instantiate(p,t,adom,k,layout,depth-1,steps)?;
                    let ghost old=guards@;
                    guards.push(g);
                    proof {
                        assert forall|l:int| 0<=l<guards@.len() implies
                            #[trigger] nra_single_point(**p,*t,lo as int,layout@,guards@,l) by {
                            if l<old.len() {
                                assert(guards@[l]==old[l]);
                                assert(nra_single_point(**p,*t,lo as int,layout@,old,l));
                            }
                        }
                        assert forall|l:int| 0<=l<guards@.len() implies #[trigger] nra_qf_wf(guards@[l]) by {
                            if l<old.len() {assert(guards@[l]==old[l]);}
                        }
                    }
                    k+=1;
                }
                let ghost parts=guards@;
                let g=assemble_symbolic_qf(guards,true);
                let f=symbolic_boolean_pair(w,g,true);
                proof {
                    assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                        qf_symbolic_eval(f,s)==nra_single_guarded_branch(b,*t,j as int,symbolic_assignment(layout@,s)) by {
                        lemma_nra_single_guards(b,*t,j as int,layout@,parts,s);
                        assert(qf_symbolic_eval(w,s)==nra_symbolic_query(**r,*t,j as int,symbolic_assignment(layout@,s)));
                    }
                }
                let ghost old=clauses@;
                clauses.push(f);
                proof {
                    assert forall|k:int| 0<=k<clauses@.len() implies
                        #[trigger] nra_single_guarded_at(b,*t,range.start as int,layout@,clauses@,k) by {
                        if k<old.len() {
                            assert(clauses@[k]==old[k]);
                            assert(nra_single_guarded_at(b,*t,range.start as int,layout@,old,k));
                        }
                    }
                    assert forall|k:int| 0<=k<clauses@.len() implies #[trigger] nra_qf_wf(clauses@[k]) by {
                        if k<old.len() {assert(clauses@[k]==old[k]);}
                    }
                }
                j+=1;
            }
            let ghost terms=clauses@;
            let out=assemble_symbolic_qf(clauses,false);
            proof {
                assert forall|s:Seq<real>| symbolic_count(layout@)<=s.len() implies #[trigger]
                    qf_symbolic_eval(out,s)==nra_symbolic_query(*q,*t,i as int,symbolic_assignment(layout@,s)) by {
                    let e=symbolic_assignment(layout@,s);
                    lemma_nra_single_guarded_parts(b,*t,range.start as int,range.end as int,layout@,terms,s);
                    lemma_nra_single_guarded_window(*q,b,*iv,*t,range.start as int,range.end as int,e);
                }
            }
            Some(out)
        },
        _=>None,
    }
}

#[verifier::spinoff_prover]
fn nra_single_difference(a:&ArithAtom) -> (out:Poly)
    requires nra_qf_wf(QFPolyFormula::Atom(*a)),
    ensures arith_difference_model(*a,out),
{
    let l=clone_poly(&a.lhs);
    let r=clone_poly(&a.rhs);
    let out=checked_fold_polynomials(PolyCloneOp::Sub,l,r);
    proof {
        use crate::compiler::lra_real_poly_eval;
        assert forall|s:Seq<real>| qf_symbols_cover(QFPolyFormula::Atom(*a),s) implies
            #[trigger] lra_real_poly_eval(lra_poly_view(out),s)==Some(
                lra_real_poly_eval(lra_poly_view(a.lhs),s).unwrap()-lra_real_poly_eval(lra_poly_view(a.rhs),s).unwrap()) by {
            assert(folded_polynomial_source(a.lhs,a.rhs,PolyCloneOp::Sub,s).is_some());
        }
    }
    out
}

fn nra_single_layout(env:&[ExactRat]) -> (out:Vec<Option<ExactRat>>)
    requires env_rat_wf(env@),
    ensures
        symbolic_layout_wf(out@),symbolic_count(out@)==1,
        forall|z:real| #![trigger Seq::<real>::empty().push(z)]
            symbolic_assignment(out@,Seq::empty().push(z)) =~= Seq::empty().push(z)+core_lra_real_env(env@),
{
    let mut out:Vec<Option<ExactRat>>=Vec::new();
    out.push(None);
    proof {
        assert(out@ =~= seq![None::<ExactRat>]);
        assert(out@.drop_last().len()==0);
        assert(out@.last().is_none());
        reveal_with_fuel(symbolic_count,2);
        assert(symbolic_count(out@)==1);
    }
    let mut k=0;
    while k<env.len()
        invariant k<=env@.len(),env_rat_wf(env@),symbolic_layout_wf(out@),
            out@.len()==k+1,out@[0].is_none(),symbolic_count(out@)==1,
            forall|j:int| 1<=j<out@.len() ==> #[trigger] out@[j]==Some(env@[j-1]),
        decreases env@.len()-k,
    {
        let x=env[k].clone_rat();
        let ghost prior=out@;
        out.push(Some(x));
        proof {
            assert(out@.drop_last() =~= prior);
            assert forall|j:int| 1<=j<out@.len() implies #[trigger] out@[j]==Some(env@[j-1]) by {
                if j<prior.len() {assert(out@[j]==prior[j]);}
            }
        }
        k+=1;
    }
    proof {
        assert forall|z:real| #![trigger Seq::<real>::empty().push(z)]
            symbolic_assignment(out@,Seq::empty().push(z)) =~= Seq::empty().push(z)+core_lra_real_env(env@) by {
            let one=Seq::<real>::empty().push(z);
            let e=one+core_lra_real_env(env@);
            assert forall|j:int| 0<=j<out@.len() implies #[trigger] symbolic_assignment(out@,one)[j]==e[j] by {
                if j==0 { assert(out@.take(j).len()==0); }
                else { assert(out@[j]==Some(env@[j-1])); }
            }
        }
    }
    out
}

spec fn nra_single_arithmetic_body(q:NraExecutableQuery) -> bool
    decreases q,
{
    match q {
        NraExecutableQuery::PureQF(_)=>true,
        NraExecutableQuery::Neg(p)=>nra_single_arithmetic_body(*p),
        NraExecutableQuery::Conj(p,r)|NraExecutableQuery::Disj(p,r)=>
            nra_single_arithmetic_body(*p) && nra_single_arithmetic_body(*r),
        _=>false,
    }
}

// A trace-dependent operator prevents the old trace-independent cache from
// projecting this binder. Only bypass the cache in that case.
fn nra_single_has_structure(q:&NraExecutableQuery,depth:usize) -> (out:bool)
    ensures out ==> !nra_single_arithmetic_body(*q),
    decreases depth,
{
    if depth==0 {return false;}
    match q {
        NraExecutableQuery::PureQF(_)=>false,
        NraExecutableQuery::Neg(p)=>nra_single_has_structure(p,depth-1),
        NraExecutableQuery::Conj(p,r)|NraExecutableQuery::Disj(p,r)=>
            nra_single_has_structure(p,depth-1) || nra_single_has_structure(r,depth-1),
        _=>true,
    }
}

#[verifier::spinoff_prover]
fn nra_single_try_root(
    q:&NraExecutableQuery,t:&IndexedTrace,adom:&[ExactRat],i:usize,env:&[ExactRat],
) -> (out:Option<bool>)
    requires nra_query_wf_spec(*q),t.wf_spec(),nra_domain_covers(adom@,*t),i<t.ts_spec().len(),env_rat_wf(env@),
    ensures out.is_some() ==> out.unwrap()==nra_full_eval(*q,*t,i as int,env@),
{
    let NraExecutableQuery::ExR(p)=q else {return None;};
    if !nra_single_has_structure(p,12) {return None;}
    if !nra_query_validate(p)? { return None; }
    let layout=nra_single_layout(env);
    let mut steps=128;
    let f=nra_single_instantiate(p,t,adom,i,&layout,12,&mut steps)?;
    if f.min_env_len_at_u128(0)>1 {return None;}
    proof {
        assert forall|a:&ArithAtom| nra_qf_wf(QFPolyFormula::Atom(*a)) implies
            #[trigger] call_requires(nra_single_difference,(a,)) by {};
        assert forall|a:&ArithAtom,p:Poly| nra_qf_wf(QFPolyFormula::Atom(*a)) &&
            #[trigger] call_ensures(nra_single_difference,(a,),p) implies arith_difference_model(*a,p) by {};
        assert(nra_diff_is_valid(&nra_single_difference));
    }
    let answer=checked_decide_qf_onevar(&f,nra_single_difference).ok()??;
    proof {
        assert forall|z:real| #![trigger Seq::<real>::empty().push(z)] qf_symbolic_eval(f,Seq::empty().push(z)) ==
            nra_symbolic_query(**p,*t,i as int,Seq::empty().push(z)+core_lra_real_env(env@)) by {
            let s=Seq::empty().push(z);
            assert(symbolic_assignment(layout@,s) =~= s+core_lra_real_env(env@));
        }
    }
    Some(answer)
}

} // verus!
verus! {

#[verifier::external_body]
pub(crate) fn eval_nra_real_projection(
    plan: &NraCTRAPlan,
    window: &IndexedTrace,
    adom: &[ExactRat],
    local: usize,
    env: &[ExactRat],
    Ghost(source): Ghost<IndexedTrace>,
    Ghost(source_anchor): Ghost<usize>,
) -> (out: Result<bool, NraEvalError>)
    requires
        plan.wf(), window.wf_spec(), local < window.ts_spec().len(),
        source.wf_spec(), source_anchor < source.ts_spec().len(),
        eval_nra_spec(nra_query_formula_spec(plan.body_spec()), *window, local, env@)
            == eval_nra_plan_spec(*plan, source, source_anchor, env@),
        env_rat_wf(env@), env@.len() >= nra_query_min_env_spec(plan.body_spec()),
        env_rat_wf(adom@),
        forall|k:int| 0<=k<adom@.len() ==>
            crate::trace::trace_active_domain_contains(*window,(#[trigger] adom@[k]).view_rat()),
        forall|r:(int,int)| crate::num::rat_wf(r) && #[trigger] crate::trace::trace_active_domain_contains(*window,r) ==>
            exists|k:int| 0<=k<adom@.len() && crate::num::rat_eq((#[trigger] adom@[k]).view_rat(),r),
        !nra_no_real_projection(plan.body_spec()),
    ensures out == Ok(eval_nra_spec(nra_query_formula_spec(plan.body_spec()), *window, local, env@)),
{
    let env_owned = env.to_vec();
    let body = plan.projected.get_or_init(|| project_query_once(&plan.body));
    eval_bool_nra_query(body.as_deref().unwrap_or(&plan.body), window, adom, local, env_owned)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::Snapshot;

    #[test]
    fn verified_single_variable_relational_past_window() {
        let q = CoreFormula::ExR(Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::one()),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel { rel: "P".to_string(), args: vec![0] }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Eq, Poly::var(0).mul(Poly::var(0)), Poly::var(1),
                ))),
            )),
        )));
        let mut old = Snapshot::new();
        old.insert("P", vec![vec![ExactRat::from_i64(3)]]);
        let current = Snapshot::new();
        let trace = IndexedTrace::try_new(
            vec![ExactRat::zero(), ExactRat::one()], vec![old, current], 0,
        ).unwrap();
        let plan = compile_nra(&q).unwrap();
        let domain = trace.active_domain_values();
        for (x, expected) in [(9, true), (8, false)] {
            let outer = [ExactRat::from_i64(x)];
            assert_eq!(nra_single_try_root(plan.body(), &trace, &domain, 1, &outer), Some(expected));
            assert_eq!(eval_nra_plan(&plan, &trace, 1, &outer), Ok(expected));
        }
        assert!(plan.projected.get().is_none());
    }

    #[test]
    fn verified_single_variable_adjacent_timepoint() {
        let q = CoreFormula::ExR(Box::new(CoreFormula::Next(
            Interval::closed(ExactRat::one(), ExactRat::one()),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Tp(0)),
                Box::new(CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::var(0), Poly::var(1)))),
            )),
        )));
        let trace = IndexedTrace::try_new(
            vec![ExactRat::zero(), ExactRat::one()],
            vec![Snapshot::new(), Snapshot::new()],
            5,
        ).unwrap();
        let plan = compile_nra(&q).unwrap();
        let env = [ExactRat::from_i64(6)];
        for (anchor, expected) in [(0, true), (1, false)] {
            assert_eq!(nra_single_try_root(plan.body(), &trace, &[], anchor, &env), Some(expected));
            assert_eq!(eval_nra_plan(&plan, &trace, anchor, &env), Ok(expected));
        }
    }

    #[test]
    fn verified_single_variable_guarded_windows_at_equal_timestamps() {
        let relation = |name| Box::new(CoreFormula::Rel { rel: String::from(name), args: vec![0] });
        let point = |n| {
            let time = ExactRat::from_i64(n);
            Interval::closed(time.clone(), time)
        };
        let build = |past, duration| {
            let interval = point(duration);
            let formula = if past {
                CoreFormula::Since(interval, relation("G"), relation("W"))
            } else {
                CoreFormula::Until(interval, relation("G"), relation("W"))
            };
            compile_nra(&CoreFormula::ExR(Box::new(formula))).unwrap()
        };
        for (past, times, anchor, witness) in [
            (true, [0, 0, 1], 2, 0),
            (false, [0, 1, 1], 0, 2),
        ] {
            let plan = build(past, 1);
            let zero_plan = build(past, 0);
            let point_anchor = 1;
            for guarded in [true, false] {
                let mut snapshots = Vec::new();
                for k in 0..3 {
                    let mut snapshot = Snapshot::new();
                    if k == witness {
                        snapshot.insert("W", vec![vec![ExactRat::from_i64(3)]]);
                    } else if k != point_anchor || guarded {
                        snapshot.insert("G", vec![vec![ExactRat::from_i64(3)]]);
                    }
                    snapshots.push(snapshot);
                }
                let trace = IndexedTrace::try_new(
                    times.into_iter().map(ExactRat::from_i64).collect(),
                    snapshots,
                    0,
                ).unwrap();
                let domain = trace.active_domain_values();
                for (plan, at) in [(&plan, anchor), (&zero_plan, point_anchor)] {
                    assert_eq!(nra_single_try_root(plan.body(), &trace, &domain, at, &[]), Some(guarded));
                    assert_eq!(eval_nra_plan(plan, &trace, at, &[]), Ok(guarded));
                }
            }
        }
    }

    #[test]
    fn verified_single_variable_active_domain_scope() {
        let q = CoreFormula::ExR(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel { rel: "P".to_string(), args: vec![0] }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq, Poly::var(1).mul(Poly::var(1)), Poly::var(0),
            ))),
        )))));
        let plan = compile_nra(&q).unwrap();
        for (value, expected) in [(Some(2), true), (Some(-1), false), (None, false)] {
            let mut snapshot = Snapshot::new();
            if let Some(value) = value {
                snapshot.insert("P",vec![vec![ExactRat::from_i64(value)]]);
            }
            let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snapshot], 0).unwrap();
            let domain = trace.active_domain_values();
            assert_eq!(nra_single_try_root(plan.body(), &trace, &domain, 0, &[]), Some(expected));
            assert_eq!(eval_nra_plan(&plan, &trace, 0, &[]), Ok(expected));
        }
    }

    #[test]
    fn internal_nra_plan_cache_preserves_identity_and_validation() {
        let source = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0).mul(Poly::var(0)),
            Poly::var(1),
        ))));
        let plan = compile_nra(&source).unwrap();
        let cloned = plan.clone();
        let debug = format!("{plan:?}");
        let trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
        assert_eq!(
            eval_nra_plan(&plan, &trace, 0, &[]),
            Err(NraEvalError::MalformedEnv),
        );
        assert!(plan.projected.get().is_none());
        assert_eq!(eval_nra_plan(&plan, &trace, 0, &[ExactRat::one()]), Ok(true));
        assert!(plan.projected.get().is_some_and(Option::is_some));
        assert_eq!(
            eval_nra_plan(&plan, &trace, 0, &[ExactRat::from_i64(-1)]),
            Ok(false),
        );
        assert_eq!(
            eval_nra_plan(&plan, &trace, 0, &[]),
            Err(NraEvalError::MalformedEnv),
        );
        assert_eq!(plan, cloned);
        assert!(cloned.projected.get().is_none());
        assert!(plan.clone().projected.get().is_none());
        assert_eq!(format!("{plan:?}"), debug);
    }

    #[test]
    fn internal_forged_empty_ts_trace_rejected_without_panic() {
        let malformed = IndexedTrace {
            range: None,
            ts: Vec::new(),
            snapshots: vec![Snapshot::new()],
            base_idx: 0,
        };
        let once_p = CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::one()),
            Box::new(CoreFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        );
        let plan = compile_nra(&once_p).unwrap();
        assert_eq!(eval_nra_plan(&plan, &malformed, 0, &[]), Err(NraEvalError::MalformedTrace));
        assert_eq!(eval_core_no_ex_r(&once_p, &malformed, 0, &[]), Err(NraEvalError::MalformedTrace));
        assert_eq!(
            eval_core_no_ex_r_window_local(&once_p, &malformed, 0, &[]),
            Err(NraEvalError::MalformedTrace)
        );
        let collapsed = rqc_collapse_core(&once_p).unwrap();
        assert_eq!(
            eval_collapsed_core(&collapsed, &malformed, 0, &[]),
            Err(RqcCollapseError::MalformedTrace)
        );
        let bound_tp = CoreFormula::ExR(Box::new(CoreFormula::Tp(0)));
        assert_eq!(
            rqc_collapse_core_with(true, &bound_tp, Some(&malformed)),
            Err(RqcCollapseError::MalformedTrace)
        );

        // Round-4 Finding #2: tampered NraCTRAPlan body with 1/0 fails cleanly with InvalidPlan
        let tampered = NraCTRAPlan {
            projected: OnceLock::default(),
            body: NraExecutableQuery::PureQF(QFPolyFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).add(Poly::constant(ExactRat::Small { num: 1, den: 0 })),
                Poly::constant(ExactRat::zero()),
            ))),
            past: ExactRat::zero(),
            future: ExactRat::zero(),
        };
        let valid_tr =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
        assert_eq!(
            eval_nra_plan(&tampered, &valid_tr, 0, &[ExactRat::one()]),
            Err(NraEvalError::InvalidPlan)
        );
        assert_eq!(
            try_eval_nra_plan(&tampered, &valid_tr, 0, &[ExactRat::one()]),
            Err(NraEvalError::InvalidPlan)
        );
    }

    #[test]
    fn internal_elim_meta_node_and_kind_32768_clone_debug_drop_on_2mib_stack() {
        let handle = std::thread::Builder::new()
            .name("elim_meta_32768".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                const DEPTH: usize = 32_768;
                let leaf = ElimMetaNode {
                    is_wf: true,
                    is_lin: true,
                    const_val: Some(true),
                    is_1d: true,
                    kind: ElimMetaKind::Other(QFPolyFormula::verum()),
                };
                let shallow_kind = ElimMetaKind::Disj(Box::new(leaf.clone()), Box::new(leaf.clone()));
                let s_shallow = format!("{shallow_kind:?}");
                assert!(s_shallow.starts_with("Disj(ElimMetaNode {"));

                let mut node = leaf.clone();
                for _ in 0..DEPTH {
                    node = ElimMetaNode {
                        is_wf: true,
                        is_lin: true,
                        const_val: None,
                        is_1d: true,
                        kind: ElimMetaKind::Conj(Box::new(leaf.clone()), Box::new(node)),
                    };
                }
                let node_cloned = node.clone();
                let s_node = format!("{node_cloned:?}");
                assert!(s_node.starts_with("ElimMetaNode {"));
                drop(s_node);

                let kind_direct = ElimMetaKind::Disj(Box::new(node_cloned), Box::new(leaf));
                let kind_cloned = kind_direct.clone();
                let s_kind = format!("{kind_cloned:?}");
                assert!(s_kind.starts_with("Disj("));
                drop(s_kind);
                drop(kind_cloned);
                drop(kind_direct);
                drop(node);
            })
            .expect("spawn elim_meta_32768 thread");
        handle.join().expect("elim_meta_32768 thread panicked");
    }

    #[test]
    fn internal_at_least_roots_below_pure_2048_and_jth_root_1024_on_2mib_stack() {
        fn eval_closed_pure_nra(phi: &PureNRA) -> bool {
            elim_pure_nra(phi)
                .try_eval_const()
                .expect("closed pure NRA eliminates to constant bool")
        }

        let handle = std::thread::Builder::new()
            .name("roots_below_2048".to_string())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                // 1. Small n = 0..=6 exact semantic parity on (Var(0)^3 - Var(0)) below Var(1).
                let z = Poly::Var(0);
                let z3_minus_z = Poly::Sub(
                    Box::new(Poly::Mul(
                        Box::new(Poly::Mul(Box::new(z.clone()), Box::new(z.clone()))),
                        Box::new(z),
                    )),
                    Box::new(Poly::Var(0)),
                );
                // Distinct real roots of z^3 - z are {-1, 0, 1}.
                // At threshold Var(1) = 2 there are exactly 3 roots strictly below 2.
                for n in 0usize..=6 {
                    let f = try_at_least_roots_below_pure(&z3_minus_z, n).expect("n <= 6");
                    let closed = PureNRA::Ex(Box::new(PureNRA::Conj(
                        Box::new(PureNRA::Atom(ArithAtom::new(
                            CmpOp::Eq,
                            Poly::Var(0),
                            Poly::Const(ExactRat::from_i64(2)),
                        ))),
                        Box::new(f.clone()),
                    )));
                    assert_eq!(eval_closed_pure_nra(&closed), n <= 3, "parity at n={n}");

                    // Direct structural equality against `n = 0` atom and `n = 1` Ex shape.
                    if n == 0 {
                        assert!(matches!(f, PureNRA::Atom(_)));
                    } else {
                        assert!(matches!(f, PureNRA::Ex(_)));
                    }
                }

                // 2. Deep n = 1024 and n = 2048 construction, clone, eq, debug, elim, and drop on 2 MiB stack.
                let pure_1024 = try_at_least_roots_below_pure(&Poly::Var(0), 1024)
                    .expect("try_at_least_roots_below_pure 1024");
                let pure_2048 = try_at_least_roots_below_pure(&Poly::Var(0), 2048)
                    .expect("try_at_least_roots_below_pure 2048");
                let cloned_2048 = pure_2048.clone();
                assert_eq!(pure_2048, cloned_2048);
                let dbg_2048 = format!("{cloned_2048:?}");
                assert!(dbg_2048.starts_with("Ex(Conj("));
                drop(dbg_2048);
                // Closing outermost Var(1) = 1 makes >= 1024 distinct roots of Var(0)=0 below 1 false.
                let closed_1024 = PureNRA::Ex(Box::new(PureNRA::Conj(
                    Box::new(PureNRA::Atom(ArithAtom::new(
                        CmpOp::Eq,
                        Poly::Var(0),
                        Poly::Const(ExactRat::one()),
                    ))),
                    Box::new(pure_1024),
                )));
                assert!(!eval_closed_pure_nra(&closed_1024));
                drop(cloned_2048);
                drop(pure_2048);

                // 3. `try_default_jth_root_graph_qf(..., 1024)` for degree >= 3 fallback on 2 MiB stack.
                let graph_1024 = try_default_jth_root_graph_qf(&z3_minus_z, 1024)
                    .expect("try_default_jth_root_graph_qf j=1024");
                assert_eq!(
                    graph_1024.try_eval_rat(&[ExactRat::zero()]),
                    Some(true),
                    "1024th root of cubic defaults to 0"
                );
                assert_eq!(
                    graph_1024.try_eval_rat(&[ExactRat::one()]),
                    Some(false)
                );

                // 4. `try_reserve_exact(usize::MAX)` rejects cleanly without panicking.
                assert_eq!(
                    try_at_least_roots_below_pure(&Poly::Var(0), usize::MAX),
                    Err(RqcCollapseError::BinderIndexOverflow)
                );
            })
            .expect("spawn roots_below_2048 thread");
        handle.join().expect("roots_below_2048 thread panicked");
    }
}
