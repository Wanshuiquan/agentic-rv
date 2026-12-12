//! Stage B Parametric Cohen–Hörmander real quantifier elimination (`QFPolyFormula`,
//! `ParamPoly`), `fmt.pdf` Theorem 13.19 compile-time RQC template collapse
//! (`rqc_collapse_core`), and bounded-horizon two-sided temporal NRA compiler
//! (`compile_nra`, `eval_nra_plan`), corresponding to `CrvBlock6/SymbolicNRA.lean`
//! and `CrvBlock6/RqcNRA.lean`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vstd::prelude::*;

use crate::compiler::{CompileError, ConstAffineAtom, ConstAffineExpr, QFLinearFormula};
#[cfg(verus_keep_ghost)]
use crate::compiler::{
    core_formula_min_env_spec, core_lra_real_env, env_rat_wf, eval_lra_formula_bounds, eval_lra_spec,
    lra_eval_tree_need, lra_formula_eval_tree, lra_need_max, lra_needs_max, lra_poly_need, lra_var_need,
};
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::{core_formula_all_wf_spec, lra_formula_view, lra_poly_view, LraPoly};
#[cfg(verus_keep_ghost)]
use crate::trace::window_bounds;
pub use crate::compiler::NraEvalError;
use crate::formula::{ArithAtom, CoreFormula, Poly, VarId, var_req_at_depth};
use crate::interval::Interval;
use crate::nra_rqc::{
    BoolNRA, Sign3, UniPolyRat, cmp_holds_sign, nra_decide_1, split_insert_table,
};
use crate::num::ExactRat;
use crate::rqc::CmpOp;
use crate::trace::{IndexedTrace, exact_rat_is_wf};

verus! {

/// Quantifier-free polynomial Boolean formula (`CRV.QFPolyFormula`).
pub enum QFPolyFormula {
    Atom(ArithAtom),
    Neg(Box<QFPolyFormula>),
    Conj(Box<QFPolyFormula>, Box<QFPolyFormula>),
    Disj(Box<QFPolyFormula>, Box<QFPolyFormula>),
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
    let mut work: Vec<&NraExecutableQuery> = Vec::new();
    work.push(q);
    proof { lemma_nra_query_wf_push(Seq::empty(), q); }
    while work.len() > 0
        invariant nra_query_wf_pending(work@) == nra_query_wf_spec(*q),
        decreases nra_query_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_nra_query_wf_push(remaining, node);
        }
        match node {
            NraExecutableQuery::PureQF(p) => {
                if !nra_qf_wf_check(p) { return false; }
            }
            NraExecutableQuery::Rel { .. } | NraExecutableQuery::Tp(_) => {}
            NraExecutableQuery::Neg(p)
            | NraExecutableQuery::ExAdom(p)
            | NraExecutableQuery::ExR(p) => {
                let p = &**p;
                work.push(p);
                proof { lemma_nra_query_wf_push(remaining, p); }
            }
            NraExecutableQuery::Conj(p, q)
            | NraExecutableQuery::Disj(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_nra_query_wf_push(remaining, q);
                    lemma_nra_query_wf_push(remaining.push(q), p);
                }
            }
            NraExecutableQuery::Prev(iv, p)
            | NraExecutableQuery::Once(iv, p)
            | NraExecutableQuery::Next(iv, p)
            | NraExecutableQuery::Eventually(iv, p) => {
                if !iv.is_well_formed() { return false; }
                let p = &**p;
                work.push(p);
                proof { lemma_nra_query_wf_push(remaining, p); }
            }
            NraExecutableQuery::Since(iv, p, q)
            | NraExecutableQuery::Until(iv, p, q) => {
                if !iv.is_well_formed() { return false; }
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_nra_query_wf_push(remaining, q);
                    lemma_nra_query_wf_push(remaining.push(q), p);
                }
            }
        }
    }
    true
}

/// Trace-independent NRA CTRA plan paired with certified past and future horizon bounds
/// (`CRV.NraCTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct NraCTRAPlan {
    pub(crate) body: NraExecutableQuery,
    pub(crate) past: ExactRat,
    pub(crate) future: ExactRat,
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

/// Trace-independent NRA CTRA compilation (`CRV.compileNRA`, `CRV.compileNRA_sound`).
#[verifier::external_body]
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
    compile_nra_impl(f)
}

/// Evaluate a certified NRA CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalNraPlan`, `CRV.compileNRA_sound`, `CRV.horizon_locality`), checking `trace.is_wf()`,
/// `anchor < trace.ts.len()`, `env` rational well-formedness and length, and `plan` body/horizon
/// well-formedness without panicking.
#[verifier::external_body]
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
    eval_nra_plan_impl(plan, trace, anchor, env)
}

fn nra_plan_wf_check(plan: &NraCTRAPlan) -> (valid: bool)
    ensures
        valid == plan.wf(),
{
    let zero = ExactRat::zero();
    nra_query_is_wf(&plan.body)
        && exact_rat_is_wf(&plan.past)
        && exact_rat_is_wf(&plan.future)
        && !plan.past.lt_rat(&zero)
        && !plan.future.lt_rat(&zero)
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

fn prepare_nra_plan_eval(
    plan: &NraCTRAPlan,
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
    if !nra_plan_wf_check(plan) {
        return Err(NraEvalError::InvalidPlan);
    }
    if env.len() < plan.body.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    Ok(trace.slice_trace(anchor, &plan.past, &plan.future))
}

} // verus!

impl NraCTRAPlan {
    pub fn is_wf(&self) -> bool {
        nra_plan_wf_check(self)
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

fn mul_monomials(a: &Monomial, b: &Monomial) -> Monomial {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut i = 0;
    let mut j = 0;
    while i < a.len() && j < b.len() {
        match a[i].0.cmp(&b[j].0) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push((a[i].0, a[i].1 + b[j].1));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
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
                let m = mul_monomials(m1, m2);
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
            .map(|(m, c)| {
                let mut term: Option<Poly> = None;
                for &(v, exp) in m {
                    for _ in 0..exp {
                        term = Some(match term {
                            None => Poly::Var(v),
                            Some(t) => Poly::Mul(Box::new(t), Box::new(Poly::Var(v))),
                        });
                    }
                }
                match term {
                    None => Poly::Const(c.clone()),
                    Some(t) => {
                        if c.eq_rat(&ExactRat::one()) {
                            t
                        } else {
                            Poly::Mul(Box::new(Poly::Const(c.clone())), Box::new(t))
                        }
                    }
                }
            })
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
    if !poly_all_consts_wf(&a) || !poly_all_consts_wf(&b) {
        return Poly::Add(Box::new(a), Box::new(b));
    }
    if let (Some(qa), Some(qb)) = (a.poly_constant(), b.poly_constant()) {
        return Poly::Const(qa.add(&qb));
    }
    if a.poly_constant().is_some_and(|q| q.is_zero()) {
        return b;
    }
    if b.poly_constant().is_some_and(|q| q.is_zero()) {
        return a;
    }
    Poly::Add(Box::new(a), Box::new(b))
}

fn poly_sub_s(a: Poly, b: Poly) -> Poly {
    if !poly_all_consts_wf(&a) || !poly_all_consts_wf(&b) {
        return Poly::Sub(Box::new(a), Box::new(b));
    }
    if a == b {
        return Poly::Const(ExactRat::zero());
    }
    if let (Some(qa), Some(qb)) = (a.poly_constant(), b.poly_constant()) {
        return Poly::Const(qa.sub(&qb));
    }
    if b.poly_constant().is_some_and(|q| q.is_zero()) {
        return a;
    }
    Poly::Sub(Box::new(a), Box::new(b))
}

fn poly_mul_s(a: Poly, b: Poly) -> Poly {
    if !poly_all_consts_wf(&a) || !poly_all_consts_wf(&b) {
        return Poly::Mul(Box::new(a), Box::new(b));
    }
    if let (Some(qa), Some(qb)) = (a.poly_constant(), b.poly_constant()) {
        return Poly::Const(qa.mul(&qb));
    }
    if a.poly_constant().is_some_and(|q| q.is_zero())
        || b.poly_constant().is_some_and(|q| q.is_zero())
    {
        return Poly::Const(ExactRat::zero());
    }
    if a.poly_constant().is_some_and(|q| q.eq_rat(&ExactRat::one())) {
        return b;
    }
    if b.poly_constant().is_some_and(|q| q.eq_rat(&ExactRat::one())) {
        return a;
    }
    Poly::Mul(Box::new(a), Box::new(b))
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

fn poly_to_uni_1d_wf(p: &Poly) -> Option<UniPolyRat> {
    enum Op<'a> {
        Enter(&'a Poly),
        ExitAdd,
        ExitSub,
        ExitMul,
    }
    let mut ops = vec![Op::Enter(p)];
    let mut vals: Vec<UniPolyRat> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                Poly::Const(q) => vals.push(UniPolyRat::constant(q.clone())),
                Poly::Var(0) => vals.push(UniPolyRat::var_z()),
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

fn poly_to_uni_1d(p: &Poly) -> Option<UniPolyRat> {
    if !poly_all_consts_wf(p) {
        return None;
    }
    poly_to_uni_1d_wf(p)
}

#[derive(Clone)]
struct QfPolyNodeVal {
    node: QFPolyFormula,
    is_wf: bool,
    const_val: Option<bool>,
}

fn qf_poly_combine_neg(mut inner: QfPolyNodeVal) -> QfPolyNodeVal {
    if !inner.is_wf {
        return QfPolyNodeVal {
            node: QFPolyFormula::Neg(Box::new(inner.node)),
            is_wf: false,
            const_val: None,
        };
    }
    if let Some(b) = inner.const_val {
        return QfPolyNodeVal {
            node: QFPolyFormula::from_bool(!b),
            is_wf: true,
            const_val: Some(!b),
        };
    }
    let node = match &mut inner.node {
        QFPolyFormula::Neg(sub) => std::mem::replace(sub.as_mut(), trivial_qf_poly_leaf()),
        _ => QFPolyFormula::Neg(Box::new(inner.node)),
    };
    QfPolyNodeVal {
        node,
        is_wf: true,
        const_val: None,
    }
}

fn qf_poly_combine_conj(left: QfPolyNodeVal, right: QfPolyNodeVal) -> QfPolyNodeVal {
    if !left.is_wf || !right.is_wf {
        return QfPolyNodeVal {
            node: QFPolyFormula::Conj(Box::new(left.node), Box::new(right.node)),
            is_wf: false,
            const_val: None,
        };
    }
    match left.const_val {
        Some(false) => QfPolyNodeVal {
            node: QFPolyFormula::falsum(),
            is_wf: true,
            const_val: Some(false),
        },
        Some(true) => right,
        None => match right.const_val {
            Some(false) => QfPolyNodeVal {
                node: QFPolyFormula::falsum(),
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

fn qf_poly_combine_disj(left: QfPolyNodeVal, right: QfPolyNodeVal) -> QfPolyNodeVal {
    if !left.is_wf || !right.is_wf {
        return QfPolyNodeVal {
            node: QFPolyFormula::Disj(Box::new(left.node), Box::new(right.node)),
            is_wf: false,
            const_val: None,
        };
    }
    match left.const_val {
        Some(true) => QfPolyNodeVal {
            node: QFPolyFormula::verum(),
            is_wf: true,
            const_val: Some(true),
        },
        Some(false) => right,
        None => match right.const_val {
            Some(true) => QfPolyNodeVal {
                node: QFPolyFormula::verum(),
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

    fn eval_rat_wf(&self, env: &[ExactRat]) -> Option<bool> {
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            AfterConjLeft(&'a QFPolyFormula),
            AfterDisjLeft(&'a QFPolyFormula),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => vals.push(a.eval_rat_wf(env)?),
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
                        let s = subst_arith_atom_opt(a, sigma)?;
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
        enum Op<'a> {
            Enter(&'a QFPolyFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolNRA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFPolyFormula::Atom(a) => {
                        let diff = arith_atom_diff(a);
                        let up = poly_to_uni_1d(&diff)?;
                        vals.push(BoolNRA::Atom { poly: up, op: a.op });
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
                    vals.push(BoolNRA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolNRA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolNRA::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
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
    (0..trace.snapshots.len()).all(|i| {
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
                        let mut elim = pv.node.symbolic_elim_nra_1_checked();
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
    Ok(vals.pop().unwrap().into_query())
}

fn compile_nra_impl(f: &CoreFormula) -> Result<NraCTRAPlan, CompileError> {
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
        return Err(CompileError::MalformedInterval);
    }
    if !f.event_guarded_adom() {
        return Err(CompileError::UnguardedAdom);
    }
    let h = f.horizon_wf();
    let (Some(dm), Some(dp)) = (h.past, h.future) else {
        return Err(CompileError::UnboundedHorizon);
    };
    let req_env = f.min_env_len();
    let tightened = f.tighten_real_scopes();
    let mut body = compile_nra_program(&tightened)?;
    if body.min_env_len() < req_env && req_env > 0 {
        let guard = NraExecutableQuery::PureQF(QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(req_env - 1),
            Poly::Var(req_env - 1),
        )));
        body = NraExecutableQuery::Conj(Box::new(guard), Box::new(body));
    }
    Ok(NraCTRAPlan {
        body,
        past: dm,
        future: dp,
    })
}

/// Full-trace evaluator for `CoreFormula`s (such as the unguarded output of `rqc_collapse_core`),
/// validating `trace.is_wf()`, `anchor < trace.ts.len()`, `env` well-formedness, and formula
/// constants/intervals, evaluating `ExAdom` against `trace.active_domain_values()` without slicing.
pub fn eval_core_no_ex_r(
    f: &CoreFormula,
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
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
        return Err(NraEvalError::Compile(CompileError::MalformedInterval));
    }
    if env.len() < f.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    let tightened = f.tighten_real_scopes();
    let query = compile_nra_program(&tightened).map_err(NraEvalError::Compile)?;
    let adom = trace.active_domain_values();
    let mut env_mut = env.to_vec();
    eval_bool_nra_query(&query, trace, &adom, anchor, &mut env_mut)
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
    if !trace.is_wf() || anchor >= trace.ts.len() {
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
    let mut env_mut = env.to_vec();
    eval_bool_nra_query(&query, &window, &adom, local_idx, &mut env_mut)
}

/// Evaluate a certified [`CollapsedCoreFormula`] over the full trace, verifying `trace.is_wf()`,
/// `anchor < trace.ts.len()`, `env` well-formedness, and `TimesInDataDomain` whenever
/// `requires_times_in_data_domain()`.
pub fn eval_collapsed_core(
    collapsed: &CollapsedCoreFormula,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, RqcCollapseError> {
    if !trace.is_wf() || anchor >= trace.ts.len() {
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

fn compress_sym_var(env: &[Option<ExactRat>], v: VarId) -> Option<VarId> {
    match env.get(v) {
        Some(None) => {
            let sym_idx = env[..v].iter().filter(|x| x.is_none()).count();
            Some(sym_idx)
        }
        Some(Some(_)) | None => None,
    }
}

fn resolve_var_poly(env: &[Option<ExactRat>], v: VarId) -> Option<Poly> {
    match env.get(v) {
        Some(Some(q)) => Some(Poly::Const(q.clone())),
        Some(None) => Some(Poly::Var(env[..v].iter().filter(|x| x.is_none()).count())),
        None => None,
    }
}

fn eval_bool_nra_query(
    q: &NraExecutableQuery,
    trace: &IndexedTrace,
    adom: &[ExactRat],
    i: usize,
    env: &mut Vec<ExactRat>,
) -> Result<bool, NraEvalError> {
    enum Op<'a> {
        Enter(&'a NraExecutableQuery, usize),
        ExitNeg,
        AfterConjLeft(&'a NraExecutableQuery, usize),
        AfterDisjLeft(&'a NraExecutableQuery, usize),
        ExAdomStep {
            p: &'a NraExecutableQuery,
            cur_i: usize,
            next_idx: usize,
        },
        OnceStep {
            iv: &'a Interval,
            p: &'a NraExecutableQuery,
            anchor_i: usize,
            next_j: usize,
        },
        EventuallyStep {
            iv: &'a Interval,
            p: &'a NraExecutableQuery,
            anchor_i: usize,
            next_j: usize,
        },
        SinceAfterQ {
            iv: &'a Interval,
            p: &'a NraExecutableQuery,
            q: &'a NraExecutableQuery,
            anchor_i: usize,
            j: usize,
        },
        SinceAfterP {
            iv: &'a Interval,
            p: &'a NraExecutableQuery,
            q: &'a NraExecutableQuery,
            anchor_i: usize,
            j: usize,
            next_k: usize,
        },
        UntilAfterQ {
            iv: &'a Interval,
            p: &'a NraExecutableQuery,
            q: &'a NraExecutableQuery,
            anchor_i: usize,
            j: usize,
        },
        UntilAfterP {
            iv: &'a Interval,
            p: &'a NraExecutableQuery,
            q: &'a NraExecutableQuery,
            anchor_i: usize,
            j: usize,
            next_k: usize,
        },
    }
    let find_once = |iv: &Interval, anchor_i: usize, start_j: usize| -> Option<usize> {
        let range = crate::ast_macros::past_window_range(&trace.ts, iv, anchor_i);
        let s = start_j.max(range.start);
        (s < range.end).then_some(s)
    };
    let find_eventually = |iv: &Interval, anchor_i: usize, start_j: usize| -> Option<usize> {
        let range = crate::ast_macros::future_window_range(&trace.ts, iv, anchor_i);
        let s = start_j.max(range.start);
        (s < range.end).then_some(s)
    };
    let mut ops = vec![Op::Enter(q, i)];
    let mut vals: Vec<bool> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_i) => match node {
                NraExecutableQuery::PureQF(qf) => {
                    vals.push(qf.eval_rat_wf(env).ok_or(NraEvalError::MalformedEnv)?);
                }
                NraExecutableQuery::Rel { rel, args } => {
                    let mut tuple = Vec::with_capacity(args.len());
                    for &v in args {
                        tuple.push(env.get(v).ok_or(NraEvalError::MalformedEnv)?.clone());
                    }
                    vals.push(trace.snapshots[cur_i].holds_wf(rel, &tuple));
                }
                NraExecutableQuery::Tp(v) => {
                    let val = env.get(*v).ok_or(NraEvalError::MalformedEnv)?;
                    let tp_rat = ExactRat::from_i128((trace.base_idx + cur_i) as i128);
                    vals.push(val.eq_rat(&tp_rat));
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
                        vals.push(false);
                    } else {
                        env.insert(0, adom[0].clone());
                        ops.push(Op::ExAdomStep {
                            p,
                            cur_i,
                            next_idx: 1,
                        });
                        ops.push(Op::Enter(p, cur_i));
                    }
                }
                NraExecutableQuery::ExR(p) => {
                    let mut sym_env: Vec<Option<ExactRat>> =
                        Vec::with_capacity(env.len().saturating_add(1));
                    sym_env.push(None);
                    sym_env.extend(env.iter().cloned().map(Some));
                    let qf = instantiate_nra_query(p, trace, adom, cur_i, &mut sym_env, 1)?;
                    let b = if let Some(b) = qf.try_eval_const() {
                        b
                    } else if let Some(bnra) = qf.to_bool_nra_1d() {
                        nra_decide_1(&bnra)?
                    } else {
                        let elim = qf.try_symbolic_elim_nra_1()?;
                        elim.try_eval_rat(&[]).ok_or(NraEvalError::InvalidPlan)?
                    };
                    vals.push(b);
                }
                NraExecutableQuery::Prev(iv, p) => {
                    if cur_i > 0 && iv.contains(&trace.ts[cur_i].sub(&trace.ts[cur_i - 1])) {
                        ops.push(Op::Enter(p, cur_i - 1));
                    } else {
                        vals.push(false);
                    }
                }
                NraExecutableQuery::Next(iv, p) => {
                    if cur_i + 1 < trace.ts.len()
                        && iv.contains(&trace.ts[cur_i + 1].sub(&trace.ts[cur_i]))
                    {
                        ops.push(Op::Enter(p, cur_i + 1));
                    } else {
                        vals.push(false);
                    }
                }
                NraExecutableQuery::Once(iv, p) => {
                    if let Some(j) = find_once(iv, cur_i, 0) {
                        ops.push(Op::OnceStep {
                            iv,
                            p,
                            anchor_i: cur_i,
                            next_j: j + 1,
                        });
                        ops.push(Op::Enter(p, j));
                    } else {
                        vals.push(false);
                    }
                }
                NraExecutableQuery::Eventually(iv, p) => {
                    if let Some(j) = find_eventually(iv, cur_i, cur_i) {
                        ops.push(Op::EventuallyStep {
                            iv,
                            p,
                            anchor_i: cur_i,
                            next_j: j + 1,
                        });
                        ops.push(Op::Enter(p, j));
                    } else {
                        vals.push(false);
                    }
                }
                NraExecutableQuery::Since(iv, p, r) => {
                    if let Some(j) = find_once(iv, cur_i, 0) {
                        ops.push(Op::SinceAfterQ {
                            iv,
                            p,
                            q: r,
                            anchor_i: cur_i,
                            j,
                        });
                        ops.push(Op::Enter(r, j));
                    } else {
                        vals.push(false);
                    }
                }
                NraExecutableQuery::Until(iv, p, r) => {
                    if let Some(j) = find_eventually(iv, cur_i, cur_i) {
                        ops.push(Op::UntilAfterQ {
                            iv,
                            p,
                            q: r,
                            anchor_i: cur_i,
                            j,
                        });
                        ops.push(Op::Enter(r, j));
                    } else {
                        vals.push(false);
                    }
                }
            },
            Op::ExitNeg => {
                let b = vals.pop().unwrap();
                vals.push(!b);
            }
            Op::AfterConjLeft(r, cur_i) => {
                if *vals.last().unwrap() {
                    vals.pop();
                    ops.push(Op::Enter(r, cur_i));
                }
            }
            Op::AfterDisjLeft(r, cur_i) => {
                if !*vals.last().unwrap() {
                    vals.pop();
                    ops.push(Op::Enter(r, cur_i));
                }
            }
            Op::ExAdomStep { p, cur_i, next_idx } => {
                env.remove(0);
                let b = vals.pop().unwrap();
                if b {
                    vals.push(true);
                } else if next_idx < adom.len() {
                    env.insert(0, adom[next_idx].clone());
                    ops.push(Op::ExAdomStep {
                        p,
                        cur_i,
                        next_idx: next_idx + 1,
                    });
                    ops.push(Op::Enter(p, cur_i));
                } else {
                    vals.push(false);
                }
            }
            Op::OnceStep {
                iv,
                p,
                anchor_i,
                next_j,
            } => {
                let b = vals.pop().unwrap();
                if b {
                    vals.push(true);
                } else if let Some(j) = find_once(iv, anchor_i, next_j) {
                    ops.push(Op::OnceStep {
                        iv,
                        p,
                        anchor_i,
                        next_j: j + 1,
                    });
                    ops.push(Op::Enter(p, j));
                } else {
                    vals.push(false);
                }
            }
            Op::EventuallyStep {
                iv,
                p,
                anchor_i,
                next_j,
            } => {
                let b = vals.pop().unwrap();
                if b {
                    vals.push(true);
                } else if let Some(j) = find_eventually(iv, anchor_i, next_j) {
                    ops.push(Op::EventuallyStep {
                        iv,
                        p,
                        anchor_i,
                        next_j: j + 1,
                    });
                    ops.push(Op::Enter(p, j));
                } else {
                    vals.push(false);
                }
            }
            Op::SinceAfterQ {
                iv,
                p,
                q,
                anchor_i,
                j,
            } => {
                let b = vals.pop().unwrap();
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
                        vals.push(true);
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
                    vals.push(false);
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
                let b = vals.pop().unwrap();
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
                        vals.push(true);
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
                    vals.push(false);
                }
            }
            Op::UntilAfterQ {
                iv,
                p,
                q,
                anchor_i,
                j,
            } => {
                let b = vals.pop().unwrap();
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
                        vals.push(true);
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
                    vals.push(false);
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
                let b = vals.pop().unwrap();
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
                        vals.push(true);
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
                    vals.push(false);
                }
            }
        }
    }
    Ok(vals.pop().unwrap())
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
                        .substitute_opt(&|v| resolve_var_poly(env, v))
                        .ok_or(NraEvalError::MalformedEnv)?;
                    vals.push(wrap_val(sub));
                }
                NraExecutableQuery::Rel { rel, args } => {
                    if args.iter().any(|&v| v >= env.len()) {
                        return Err(NraEvalError::MalformedEnv);
                    }
                    let tuples = trace.snapshots[cur_i].tuples_for(rel);
                    let mut disjuncts = Vec::new();
                    let mut short_true = false;
                    for tup in tuples {
                        if tup.len() != args.len() {
                            continue;
                        }
                        let mut conj_items = Vec::with_capacity(args.len());
                        let mut ok = true;
                        for (&v, val) in args.iter().zip(tup.iter()) {
                            match env.get(v) {
                                Some(Some(bound)) => {
                                    if !bound.eq_rat(val) {
                                        ok = false;
                                        break;
                                    }
                                }
                                None => return Err(NraEvalError::MalformedEnv),
                                Some(None) => {
                                    let sym = compress_sym_var(env, v).unwrap();
                                    conj_items.push(QFPolyFormula::Atom(ArithAtom::new(
                                        CmpOp::Eq,
                                        Poly::Var(sym),
                                        Poly::Const(val.clone()),
                                    )));
                                }
                            }
                        }
                        if ok {
                            if conj_items.is_empty() {
                                short_true = true;
                                break;
                            }
                            disjuncts.push(poly_and_all(conj_items));
                        }
                    }
                    if short_true {
                        vals.push(QfPolyNodeVal {
                            node: QFPolyFormula::verum(),
                            is_wf: true,
                            const_val: Some(true),
                        });
                    } else {
                        vals.push(wrap_val(poly_or_all(disjuncts)));
                    }
                }
                NraExecutableQuery::Tp(v) => {
                    let tp_rat = ExactRat::from_i128((trace.base_idx + cur_i) as i128);
                    vals.push(match env.get(*v) {
                        Some(Some(bound)) => {
                            let b = bound.eq_rat(&tp_rat);
                            QfPolyNodeVal {
                                node: QFPolyFormula::from_bool(b),
                                is_wf: true,
                                const_val: Some(b),
                            }
                        }
                        None => return Err(NraEvalError::MalformedEnv),
                        Some(None) => QfPolyNodeVal {
                            node: QFPolyFormula::Atom(ArithAtom::new(
                                CmpOp::Eq,
                                Poly::Var(compress_sym_var(env, *v).unwrap()),
                                Poly::Const(tp_rat),
                            )),
                            is_wf: true,
                            const_val: None,
                        },
                    });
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
                    if cur_i > 0 && iv.contains(&trace.ts[cur_i].sub(&trace.ts[cur_i - 1])) {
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
                    if cur_i + 1 < trace.ts.len()
                        && iv.contains(&trace.ts[cur_i + 1].sub(&trace.ts[cur_i]))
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
                    let range = crate::ast_macros::past_window_range(&trace.ts, iv, cur_i);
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
                    let range = crate::ast_macros::future_window_range(&trace.ts, iv, cur_i);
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
                    let range = crate::ast_macros::past_window_range(&trace.ts, iv, cur_i);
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
                    let range = crate::ast_macros::future_window_range(&trace.ts, iv, cur_i);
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
    eval_nra_plan_impl(plan, trace, anchor, env)
}

fn eval_nra_plan_impl(
    plan: &NraCTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    let (window, local_idx) = prepare_nra_plan_eval(plan, trace, anchor, env)?;
    let adom = window.active_domain_values();
    let mut env_mut = env.to_vec();
    eval_bool_nra_query(&plan.body, &window, &adom, local_idx, &mut env_mut)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::Snapshot;

    #[test]
    fn internal_forged_empty_ts_trace_rejected_without_panic() {
        let malformed = IndexedTrace {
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
