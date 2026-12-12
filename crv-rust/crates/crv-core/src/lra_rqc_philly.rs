//! Active-domain Restricted Quantifier Collapse (RQC) and bounded-horizon
//! compilation for two-sided LRA Extended MFOLTL (`CrvBlock3/RqcLRA.lean`).
//!
//! Verus specifications follow the Lean definitions. Collapse and compilation
//! use heap work stacks, and evaluation delegates to the horizon-local evaluator.

use std::fmt;
use vstd::prelude::*;

use crate::compiler::{CTRAPlan, CompileError, ExecutableQuery};
use crate::compiler::{ConstAffineAtom, ConstAffineExpr, NraEvalError, QueryPlan};
#[cfg(verus_keep_ghost)]
use crate::compiler::{
    core_formula_exact_env_spec, core_formula_min_env_spec, env_rat_wf, eval_lra_spec, eval_plan_spec, lra_query_min_env_spec,
};
use crate::formula::{ArithAtom, CoreFormula, Poly};
use crate::interval::Interval;
#[cfg(verus_keep_ghost)]
use crate::interval::RightBound;
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_le, rat_lt, rat_wf};
use crate::rqc::CmpOp;
use crate::trace::{IndexedTrace, exact_rat_is_wf};
#[cfg(verus_keep_ghost)]
use crate::trace::{snapshot_contains_rat, trace_active_domain_contains};

verus! {

/// Error returned by Philly-style LRA active-domain collapse, compilation, and
/// horizon-local plan evaluation (`CRV.compileLraPhillyRqc`, `CRV.rqcCollapseLraPhilly`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LraPhillyRqcError {
    /// `Tp(v)` occurs under `ExR` when `sep_tp == false` or without `TimesInDataDomain` separation.
    BoundRealTpRequiresTimesInDomain,
    /// `ExR`-bound `Tp(v)` could not be separated into an active data-domain equality.
    UnsupportedBoundRealTp,
    /// A global timepoint `base_idx + i` is missing from its own snapshot
    /// (`CRV.LraEventTimesInSnapshot`).
    TimesNotInDataDomain,
    /// Formula uses an `ExR`-quantified variable non-linearly (`!hasLinearExRTargets`).
    NonLinearExRTarget,
    /// De Bruijn variable index underflow during binder erasure.
    BinderIndexUnderflow,
    /// De Bruijn variable index overflow during binder lifting or template slot allocation.
    BinderIndexOverflow,
    /// Input trace failed well-formedness (`IndexedTrace::is_wf`) or anchor bounds.
    MalformedTrace,
    /// Environment slice contains a non-well-formed rational (`den <= 0`) or fewer bindings than `min_env_len()`.
    MalformedEnv,
    /// Compiled plan or its separation and environment metadata failed validation.
    InvalidPlan,
    /// Underlying LRA CTRA compilation failure (`MalformedInterval`, `UnguardedAdom`, `UnboundedHorizon`, `NonAffineProduct`).
    Compile(CompileError),
}

} // verus!

impl fmt::Display for LraPhillyRqcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LraPhillyRqcError::BoundRealTpRequiresTimesInDomain => write!(
                f,
                "formula binds Tp(v) under ExR; requires sep_tp=true with LraEventTimesInSnapshot trace"
            ),
            LraPhillyRqcError::UnsupportedBoundRealTp => {
                write!(f, "cannot separate ExR-bound Tp(v) into active domain equality")
            }
            LraPhillyRqcError::TimesNotInDataDomain => {
                write!(f, "trace global timepoints missing from active data domain")
            }
            LraPhillyRqcError::NonLinearExRTarget => {
                write!(f, "ExR-quantified variable occurs nonlinearly (`!hasLinearExRTargets`)")
            }
            LraPhillyRqcError::BinderIndexUnderflow => {
                write!(f, "de Bruijn variable index underflow during LRA Philly RQC")
            }
            LraPhillyRqcError::BinderIndexOverflow => {
                write!(f, "de Bruijn variable index overflow during LRA Philly RQC")
            }
            LraPhillyRqcError::MalformedTrace => {
                write!(f, "malformed trace or out-of-bounds anchor")
            }
            LraPhillyRqcError::MalformedEnv => {
                write!(f, "malformed environment or non-well-formed rational")
            }
            LraPhillyRqcError::InvalidPlan => {
                write!(f, "Philly LRA RQC plan failed well-formedness checks")
            }
            LraPhillyRqcError::Compile(err) => write!(f, "CTRA compilation error: {err:?}"),
        }
    }
}

impl std::error::Error for LraPhillyRqcError {}

impl From<CompileError> for LraPhillyRqcError {
    fn from(err: CompileError) -> Self {
        LraPhillyRqcError::Compile(err)
    }
}

verus! {

/// Certified `ExR`-free two-sided LRA Philly CTRA plan (`CRV.LraPhillyPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct LraPhillyCollapsedPlan {
    pub(crate) plan: CTRAPlan,
    pub(crate) sep_tp: bool,
    pub(crate) requires_times_in_data_domain: bool,
    pub(crate) min_env_len: usize,
}

impl LraPhillyCollapsedPlan {
    pub closed spec fn plan_spec(&self) -> CTRAPlan {
        self.plan
    }

    pub open spec fn body_spec(&self) -> ExecutableQuery {
        self.plan_spec().body_spec()
    }

    pub open spec fn past_spec(&self) -> ExactRat {
        self.plan_spec().past_spec()
    }

    pub open spec fn future_spec(&self) -> ExactRat {
        self.plan_spec().future_spec()
    }

    pub fn body(&self) -> (res: &ExecutableQuery)
        ensures
            *res == self.body_spec(),
    {
        self.plan.body()
    }

    pub fn past(&self) -> (res: &ExactRat)
        ensures
            *res == self.past_spec(),
    {
        self.plan.past()
    }

    pub fn future(&self) -> (res: &ExactRat)
        ensures
            *res == self.future_spec(),
    {
        self.plan.future()
    }

    pub closed spec fn sep_tp_spec(&self) -> bool {
        self.sep_tp
    }

    pub closed spec fn requires_times_in_data_domain_spec(&self) -> bool {
        self.requires_times_in_data_domain
    }

    pub closed spec fn min_env_len_spec(&self) -> usize {
        self.min_env_len
    }

    pub fn plan(&self) -> (plan: &CTRAPlan)
        ensures
            *plan == self.plan_spec(),
    {
        &self.plan
    }

    pub fn sep_tp(&self) -> (sep_tp: bool)
        ensures
            sep_tp == self.sep_tp_spec(),
    {
        self.sep_tp
    }

    pub fn requires_times_in_data_domain(&self) -> (required: bool)
        ensures
            required == self.requires_times_in_data_domain_spec(),
    {
        self.requires_times_in_data_domain
    }

    pub fn min_env_len(&self) -> (len: usize)
        ensures
            len == self.min_env_len_spec(),
    {
        self.min_env_len
    }
}

// CRV.lraVSubstNegInfAtom / CRV.lraUnit_subst_eval.
pub open spec fn lra_virtual_neg_inf_cmp(op: CmpOp) -> bool {
    match op {
        CmpOp::Eq => false,
        CmpOp::Ne => true,
        CmpOp::Lt => true,
        CmpOp::Le => true,
        CmpOp::Gt => false,
        CmpOp::Ge => false,
    }
}

pub open spec fn lra_virtual_exact_cmp(op: CmpOp, t_star: (int, int), t: (int, int)) -> bool {
    match op {
        CmpOp::Eq => rat_eq(t_star, t),
        CmpOp::Ne => !rat_eq(t_star, t),
        CmpOp::Lt => rat_lt(t_star, t),
        CmpOp::Le => rat_le(t_star, t),
        CmpOp::Gt => rat_lt(t, t_star),
        CmpOp::Ge => rat_le(t, t_star),
    }
}

// CRV.lraVSubstAfterAtom: a point immediately to the right of t_star.
pub open spec fn lra_virtual_after_cmp(op: CmpOp, t_star: (int, int), t: (int, int)) -> bool {
    match op {
        CmpOp::Eq => false,
        CmpOp::Ne => true,
        CmpOp::Lt => rat_lt(t_star, t),
        CmpOp::Le => rat_lt(t_star, t),
        CmpOp::Gt => rat_le(t, t_star),
        CmpOp::Ge => rat_le(t, t_star),
    }
}

pub fn eval_neg_inf_cmp(op: CmpOp) -> (result: bool)
    ensures result == lra_virtual_neg_inf_cmp(op),
{
    match op {
        CmpOp::Lt | CmpOp::Le | CmpOp::Ne => true,
        CmpOp::Eq | CmpOp::Gt | CmpOp::Ge => false,
    }
}

pub fn eval_exact_cmp(op: CmpOp, t_star: &ExactRat, t: &ExactRat) -> (result: bool)
    requires t_star.wf(), t.wf(),
    ensures result == lra_virtual_exact_cmp(op, t_star.view_rat(), t.view_rat()),
{
    op.eval_rat(t_star, t)
}

pub fn eval_after_cmp(op: CmpOp, t_star: &ExactRat, t: &ExactRat) -> (result: bool)
    requires t_star.wf(), t.wf(),
    ensures result == lra_virtual_after_cmp(op, t_star.view_rat(), t.view_rat()),
{
    match op {
        CmpOp::Eq => false,
        CmpOp::Ne => true,
        CmpOp::Lt | CmpOp::Le => t_star.lt_rat(t),
        CmpOp::Gt | CmpOp::Ge => t.le_rat(t_star),
    }
}

/// Unit-atom case of CRV.eval_substLraVirtualPt_negInf.
pub proof fn lemma_lra_virtual_neg_inf_sound(op: CmpOp, z: (int, int), t: (int, int))
    requires
        rat_wf(z),
        rat_wf(t),
        rat_lt(z, t),
    ensures
        lra_virtual_neg_inf_cmp(op) == op.eval_rat_spec(z, t),
{
}

/// Unit-atom case of CRV.eval_substLraVirtualPt_exact, at a rationally equal witness.
pub proof fn lemma_lra_virtual_exact_sound(
    op: CmpOp, t_star: (int, int), t: (int, int), z: (int, int),
)
    requires
        rat_wf(t_star),
        rat_wf(t),
        rat_wf(z),
        rat_eq(z, t_star),
    ensures
        lra_virtual_exact_cmp(op, t_star, t) == op.eval_rat_spec(z, t),
{
    assert(rat_le(z, t) == rat_le(t_star, t)) by (nonlinear_arith)
        requires z.1 > 0, t_star.1 > 0, z.0 * t_star.1 == t_star.0 * z.1;
    assert(rat_le(t, z) == rat_le(t, t_star)) by (nonlinear_arith)
        requires z.1 > 0, t_star.1 > 0, z.0 * t_star.1 == t_star.0 * z.1;
}

/// Unit-atom case of CRV.eval_substLraVirtualPt_after.
pub proof fn lemma_lra_virtual_after_sound(
    op: CmpOp, t_star: (int, int), t: (int, int), z: (int, int),
)
    requires
        rat_wf(t_star),
        rat_wf(t),
        rat_wf(z),
        rat_lt(t_star, z),
        (rat_lt(t_star, t) ==> rat_lt(z, t)),
    ensures
        lra_virtual_after_cmp(op, t_star, t) == op.eval_rat_spec(z, t),
{
    if !rat_lt(t_star, t) {
        ExactRat::lemma_rat_le_lt_trans(t, t_star, z);
    }
}

/// CRV.LraTimesInDataDomain. A timepoint is the global event index.
pub open spec fn lra_times_in_data_domain_spec(trace: IndexedTrace) -> bool {
    forall|i: int| 0 <= i < trace.ts_spec().len()
        ==> #[trigger] trace_active_domain_contains(trace, (trace.base_idx_spec() as int + i, 1))
}

/// CRV.LraEventTimesInSnapshot. The timepoint must occur in its own snapshot.
pub open spec fn lra_event_times_in_snapshot_spec(trace: IndexedTrace) -> bool {
    &&& trace.snapshots_spec().len() == trace.ts_spec().len()
    &&& forall|i: int| 0 <= i < trace.ts_spec().len()
        ==> #[trigger] snapshot_contains_rat(trace.snapshots_spec()[i], (trace.base_idx_spec() as int + i, 1))
}

pub proof fn lemma_event_times_in_snapshot_implies_times_in_data_domain(trace: IndexedTrace)
    requires
        lra_event_times_in_snapshot_spec(trace),
    ensures
        lra_times_in_data_domain_spec(trace),
{
    assert forall|i: int| 0 <= i < trace.ts_spec().len() implies
        #[trigger] trace_active_domain_contains(trace, (trace.base_idx_spec() as int + i, 1))
    by {
        let tp = (trace.base_idx_spec() as int + i, 1);
        assert(snapshot_contains_rat(trace.snapshots_spec()[i], tp));
        assert(exists|k: int| 0 <= k < trace.snapshots_spec().len()
            && #[trigger] snapshot_contains_rat(trace.snapshots_spec()[k], tp));
    }
}

/// The contiguous slice keeps each snapshot paired with its original global index.
/// This is the snapshot-membership step of CRV.lraTimesIn_slice.
pub proof fn lemma_event_times_in_snapshot_slice(
    trace: IndexedTrace, slice: IndexedTrace, lo: int, hi_excl: int,
)
    requires
        lra_event_times_in_snapshot_spec(trace),
        0 <= lo,
        lo <= hi_excl,
        hi_excl <= trace.ts_spec().len(),
        slice.ts_spec().len() == hi_excl - lo,
        slice.snapshots_spec() =~= trace.snapshots_spec().subrange(lo, hi_excl),
        slice.base_idx_spec() as int == trace.base_idx_spec() as int + lo,
    ensures
        lra_event_times_in_snapshot_spec(slice),
        lra_times_in_data_domain_spec(slice),
{
    assert forall|i: int| 0 <= i < slice.ts_spec().len() implies
        #[trigger] snapshot_contains_rat(slice.snapshots_spec()[i], (slice.base_idx_spec() as int + i, 1))
    by {
        let source = lo + i;
        assert(snapshot_contains_rat(
            trace.snapshots_spec()[source], (trace.base_idx_spec() as int + source, 1),
        ));
        assert(slice.snapshots_spec()[i] == trace.snapshots_spec()[source]);
    }
    lemma_event_times_in_snapshot_implies_times_in_data_domain(slice);
}

} // verus!

impl LraPhillyCollapsedPlan {
    pub fn is_wf(&self) -> bool {
        self.plan.is_wf()
            && self.requires_times_in_data_domain == self.sep_tp
            && self.body().min_env_len() <= self.min_env_len
    }
}

verus! {

/// Logical view of a Rust polynomial. Real values represent the rational
/// constants independent of their numerator and denominator representation.
pub ghost enum LraPoly {
    Const(real),
    MalformedConst,
    Var(int),
    Add(Box<LraPoly>, Box<LraPoly>),
    Sub(Box<LraPoly>, Box<LraPoly>),
    Mul(Box<LraPoly>, Box<LraPoly>),
}

pub ghost enum LraUnary {
    Neg,
    Prev(Interval),
    Once(Interval),
    Next(Interval),
    Eventually(Interval),
    ExAdom,
    ExR,
}

pub ghost enum LraBinary {
    Conj,
    Disj,
    Since(Interval),
    Until(Interval),
}

pub ghost enum LraFormula {
    Atom(CmpOp, LraPoly, LraPoly),
    Rel(Seq<char>, Seq<int>),
    Tp(int),
    Unary(LraUnary, Box<LraFormula>),
    Binary(LraBinary, Box<LraFormula>, Box<LraFormula>),
}

/// Real constants represent rational values rather than their concrete storage.
pub open spec fn lra_poly_view(p: Poly) -> LraPoly
    decreases p,
{
    match p {
        Poly::Var(v) => LraPoly::Var(v as int),
        Poly::Const(q) => lra_const_view(q),
        Poly::Add(l, r) => LraPoly::Add(Box::new(lra_poly_view(*l)), Box::new(lra_poly_view(*r))),
        Poly::Sub(l, r) => LraPoly::Sub(Box::new(lra_poly_view(*l)), Box::new(lra_poly_view(*r))),
        Poly::Mul(l, r) => LraPoly::Mul(Box::new(lra_poly_view(*l)), Box::new(lra_poly_view(*r))),
    }
}

pub open spec fn lra_const_view(q: ExactRat) -> LraPoly {
    if q.wf() { LraPoly::Const(lra_rat_value(q.view_rat())) } else { LraPoly::MalformedConst }
}

/// Formula view with the runtime's de Bruijn indices and relation argument order.
pub open spec fn lra_formula_view(f: CoreFormula) -> LraFormula
    decreases f,
{
    match f {
        CoreFormula::Atom(a) => LraFormula::Atom(a.op, lra_poly_view(a.lhs), lra_poly_view(a.rhs)),
        CoreFormula::Rel { rel, args } => LraFormula::Rel(rel@, Seq::new(args@.len(), |k: int| args@[k] as int)),
        CoreFormula::Tp(v) => LraFormula::Tp(v as int),
        CoreFormula::Neg(p) => LraFormula::Unary(LraUnary::Neg, Box::new(lra_formula_view(*p))),
        CoreFormula::Conj(p, q) => LraFormula::Binary(LraBinary::Conj, Box::new(lra_formula_view(*p)), Box::new(lra_formula_view(*q))),
        CoreFormula::Disj(p, q) => LraFormula::Binary(LraBinary::Disj, Box::new(lra_formula_view(*p)), Box::new(lra_formula_view(*q))),
        CoreFormula::Prev(iv, p) => LraFormula::Unary(LraUnary::Prev(iv), Box::new(lra_formula_view(*p))),
        CoreFormula::Once(iv, p) => LraFormula::Unary(LraUnary::Once(iv), Box::new(lra_formula_view(*p))),
        CoreFormula::Since(iv, p, q) => LraFormula::Binary(LraBinary::Since(iv), Box::new(lra_formula_view(*p)), Box::new(lra_formula_view(*q))),
        CoreFormula::Next(iv, p) => LraFormula::Unary(LraUnary::Next(iv), Box::new(lra_formula_view(*p))),
        CoreFormula::Eventually(iv, p) => LraFormula::Unary(LraUnary::Eventually(iv), Box::new(lra_formula_view(*p))),
        CoreFormula::Until(iv, p, q) => LraFormula::Binary(LraBinary::Until(iv), Box::new(lra_formula_view(*p)), Box::new(lra_formula_view(*q))),
        CoreFormula::ExAdom(p) => LraFormula::Unary(LraUnary::ExAdom, Box::new(lra_formula_view(*p))),
        CoreFormula::ExR(p) => LraFormula::Unary(LraUnary::ExR, Box::new(lra_formula_view(*p))),
    }
}

pub open spec fn lra_affine_poly_view(p: ConstAffineExpr) -> LraPoly
    decreases p,
{
    match p {
        ConstAffineExpr::Const(q) => lra_const_view(q),
        ConstAffineExpr::Var(v) => LraPoly::Var(v as int),
        ConstAffineExpr::Add(l, r) => LraPoly::Add(Box::new(lra_affine_poly_view(*l)), Box::new(lra_affine_poly_view(*r))),
        ConstAffineExpr::Sub(l, r) => LraPoly::Sub(Box::new(lra_affine_poly_view(*l)), Box::new(lra_affine_poly_view(*r))),
        ConstAffineExpr::Smul(l, r) => LraPoly::Mul(Box::new(lra_const_view(l)), Box::new(lra_affine_poly_view(*r))),
    }
}

pub open spec fn lra_affine_var(expr: ConstAffineExpr) -> Option<int> {
    match expr {
        ConstAffineExpr::Var(v) => Some(v as int),
        _ => None,
    }
}

pub open spec fn lra_affine_unary(op: LraUnary, part: Option<LraFormula>) -> Option<LraFormula> {
    match part {
        Some(p) => Some(LraFormula::Unary(op, Box::new(p))),
        None => None,
    }
}

pub open spec fn lra_affine_binary(
    op: LraBinary, a: Option<LraFormula>, b: Option<LraFormula>,
) -> Option<LraFormula> {
    match (a, b) {
        (Some(p), Some(q)) => Some(LraFormula::Binary(op, Box::new(p), Box::new(q))),
        _ => None,
    }
}

/// Compiler-normalized relation leaves use variable arguments. Manually assembled
/// affine query leaves also allow expressions and have no corresponding CoreFormula.
pub open spec fn lra_query_formula_view(q: QueryPlan) -> Option<LraFormula>
    decreases q,
{
    match q {
        QueryPlan::Atom(a) => Some(LraFormula::Atom(a.op, lra_affine_poly_view(a.lhs), lra_affine_poly_view(a.rhs))),
        QueryPlan::Rel { rel, args } => if forall|k: int| 0 <= k < args@.len() ==> #[trigger] lra_affine_var(args@[k]).is_some() {
            Some(LraFormula::Rel(rel@, Seq::new(args@.len(), |k: int| lra_affine_var(args@[k]).unwrap())))
        } else {
            None
        },
        QueryPlan::Tp(v) => Some(LraFormula::Tp(v as int)),
        QueryPlan::Neg(p) => lra_affine_unary(LraUnary::Neg, lra_query_formula_view(*p)),
        QueryPlan::Conj(p, q) => lra_affine_binary(LraBinary::Conj, lra_query_formula_view(*p), lra_query_formula_view(*q)),
        QueryPlan::Disj(p, q) => lra_affine_binary(LraBinary::Disj, lra_query_formula_view(*p), lra_query_formula_view(*q)),
        QueryPlan::Prev(iv, p) => lra_affine_unary(LraUnary::Prev(iv), lra_query_formula_view(*p)),
        QueryPlan::Once(iv, p) => lra_affine_unary(LraUnary::Once(iv), lra_query_formula_view(*p)),
        QueryPlan::Since(iv, p, q) => lra_affine_binary(LraBinary::Since(iv), lra_query_formula_view(*p), lra_query_formula_view(*q)),
        QueryPlan::Next(iv, p) => lra_affine_unary(LraUnary::Next(iv), lra_query_formula_view(*p)),
        QueryPlan::Eventually(iv, p) => lra_affine_unary(LraUnary::Eventually(iv), lra_query_formula_view(*p)),
        QueryPlan::Until(iv, p, q) => lra_affine_binary(LraBinary::Until(iv), lra_query_formula_view(*p), lra_query_formula_view(*q)),
        QueryPlan::Adom(p) => lra_affine_unary(LraUnary::ExAdom, lra_query_formula_view(*p)),
        QueryPlan::Project(p) => lra_affine_unary(LraUnary::ExR, lra_query_formula_view(*p)),
    }
}

/// Projection of an affine executable query back to the source formula grammar.
pub open spec fn lra_affine_query_view(body: ExecutableQuery) -> Option<LraFormula> {
    match body {
        ExecutableQuery::Affine(q) => lra_query_formula_view(q),
        _ => None,
    }
}

pub open spec fn lra_rat_value(q: (int, int)) -> real {
    (q.0 as real) / (q.1 as real)
}

pub open spec fn lra_formula_no_ex_r(f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => true,
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p)
            | LraFormula::Unary(LraUnary::ExAdom, p) => lra_formula_no_ex_r(*p),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q)
            | LraFormula::Binary(LraBinary::Until(_), p, q) => lra_formula_no_ex_r(*p) && lra_formula_no_ex_r(*q),
        LraFormula::Unary(LraUnary::ExR, p) => false,
    }
}

/// CRV.lraNoExR.
pub open spec fn is_no_ex_r_spec(f: CoreFormula) -> bool {
    lra_formula_no_ex_r(lra_formula_view(f))
}

// CRV.polyConstant. Tests syntactic constancy even if a variable cancels.
pub open spec fn lra_poly_constant(p: LraPoly) -> Option<real>
    decreases p,
{
    match p {
        LraPoly::Const(r) => Some(r),
        LraPoly::Var(_)
            | LraPoly::MalformedConst => None,
        LraPoly::Add(l, r) => match (lra_poly_constant(*l), lra_poly_constant(*r)) {
            (None, None) => None,
            (None, Some(_)) => None,
            (Some(_), None) => None,
            (Some(x), Some(y)) => Some((x + y)),
        },
        LraPoly::Sub(l, r) => match (lra_poly_constant(*l), lra_poly_constant(*r)) {
            (None, None) => None,
            (None, Some(_)) => None,
            (Some(_), None) => None,
            (Some(x), Some(y)) => Some((x - y)),
        },
        LraPoly::Mul(l, r) => match (lra_poly_constant(*l), lra_poly_constant(*r)) {
            (None, None) => None,
            (None, Some(_)) => None,
            (Some(_), None) => None,
            (Some(x), Some(y)) => Some((x * y)),
        },
    }
}

// CRV.extractLinearPoly. An index of -1 denotes LraTargeting.none.
pub open spec fn lra_extract_linear_poly(p: LraPoly, target: int) -> Option<(real, LraPoly)>
    decreases p,
{
    match p {
        LraPoly::Const(_) => Some((0 as real, p)),
        LraPoly::Var(v) => if v == target {
            Some((1 as real, LraPoly::Const(0 as real)))
        } else {
            Some((0 as real, p))
        },
        LraPoly::Add(l, r) => match (lra_extract_linear_poly(*l, target), lra_extract_linear_poly(*r, target)) {
            (Some((a, lhs)), Some((b, rhs))) => Some((a + b, LraPoly::Add(Box::new(lhs), Box::new(rhs)))),
            _ => None,
        },
        LraPoly::Sub(l, r) => match (lra_extract_linear_poly(*l, target), lra_extract_linear_poly(*r, target)) {
            (Some((a, lhs)), Some((b, rhs))) => Some((a - b, LraPoly::Sub(Box::new(lhs), Box::new(rhs)))),
            _ => None,
        },
        LraPoly::Mul(l, r) => match (lra_extract_linear_poly(*l, target), lra_extract_linear_poly(*r, target)) {
            (Some((a, lhs)), Some((b, rhs))) => if a == 0 as real {
                if b == 0 as real {
                    Some((0 as real, LraPoly::Mul(Box::new(lhs), Box::new(rhs))))
                } else {
                    match lra_poly_constant(lhs) {
                        Some(q) => Some((q * b, LraPoly::Mul(Box::new(LraPoly::Const(q)), Box::new(rhs)))),
                        None => None,
                    }
                }
            } else {
                if b == 0 as real {
                    match lra_poly_constant(rhs) {
                        Some(q) => Some((a * q, LraPoly::Mul(Box::new(lhs), Box::new(LraPoly::Const(q))))),
                        None => None,
                    }
                } else {
                    None
                }
            },
            _ => None,
        },
        LraPoly::MalformedConst => None,
    }
}

pub ghost enum LraLinearAtom {
    Free(CmpOp, LraPoly, LraPoly),
    Unit(CmpOp, LraPoly),
}

// CRV.extractLinearTargetAtom.
pub open spec fn lra_extract_linear_atom(
    op: CmpOp, lhs: LraPoly, rhs: LraPoly, target: int,
) -> Option<LraLinearAtom> {
    match (lra_extract_linear_poly(lhs, target), lra_extract_linear_poly(rhs, target)) {
        (Some((a, lhs)), Some((b, rhs))) => {
            let k = a - b;
            if k == 0 as real {
                Some(LraLinearAtom::Free(op, lhs, rhs))
            } else {
                {
                    let value_6 = if k > 0 as real {
                        op
                    } else {
                        op.rev_spec()
                    };
                    {
                        let value_7 = LraPoly::Mul(Box::new(LraPoly::Const((1 as real) / k)), Box::new(LraPoly::Sub(Box::new(rhs), Box::new(lhs))));
                        Some(LraLinearAtom::Unit(value_6, value_7))
                    }
                }
            }
        },
        _ => None,
    }
}

pub open spec fn lra_lift_target(target: int) -> int {
    if target < 0 { target } else { target + 1 }
}

pub open spec fn lra_formula_linear_at(f: LraFormula, target: int) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(op, l, r) => lra_extract_linear_atom(op, l, r, target).is_some(),
        LraFormula::Rel(_, _) => true,
        LraFormula::Tp(_) => true,
        LraFormula::Unary(LraUnary::Neg, p) => lra_formula_linear_at(*p, target),
        LraFormula::Unary(LraUnary::Prev(_), p) => lra_formula_linear_at(*p, target),
        LraFormula::Unary(LraUnary::Once(_), p) => lra_formula_linear_at(*p, target),
        LraFormula::Unary(LraUnary::Next(_), p) => lra_formula_linear_at(*p, target),
        LraFormula::Unary(LraUnary::Eventually(_), p) => lra_formula_linear_at(*p, target),
        LraFormula::Binary(LraBinary::Conj, p, q) => lra_formula_linear_at(*p, target) && lra_formula_linear_at(*q, target),
        LraFormula::Binary(LraBinary::Disj, p, q) => lra_formula_linear_at(*p, target) && lra_formula_linear_at(*q, target),
        LraFormula::Binary(LraBinary::Since(_), p, q) => lra_formula_linear_at(*p, target) && lra_formula_linear_at(*q, target),
        LraFormula::Binary(LraBinary::Until(_), p, q) => lra_formula_linear_at(*p, target) && lra_formula_linear_at(*q, target),
        LraFormula::Unary(LraUnary::ExAdom, p) => lra_formula_linear_at(*p, lra_lift_target(target)),
        LraFormula::Unary(LraUnary::ExR, p) => lra_formula_linear_at(*p, lra_lift_target(target)) && lra_formula_linear_at(*p, 0),
    }
}

/// CRV.hasLinearExRTargets checks each real binder independently.
pub open spec fn has_linear_ex_r_targets_spec(f: CoreFormula) -> bool {
    lra_formula_linear_at(lra_formula_view(f), -1)
}

pub open spec fn lra_no_bound_real_tp(f: LraFormula, is_real: spec_fn(int) -> bool) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _) => true,
        LraFormula::Tp(v) => !is_real(v),
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p) => lra_no_bound_real_tp(*p, is_real),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q)
            | LraFormula::Binary(LraBinary::Until(_), p, q) => lra_no_bound_real_tp(*p, is_real) && lra_no_bound_real_tp(*q, is_real),
        LraFormula::Unary(LraUnary::ExAdom, p) => lra_no_bound_real_tp(*p, |v: int| v > 0 && is_real(v - 1)),
        LraFormula::Unary(LraUnary::ExR, p) => lra_no_bound_real_tp(*p, |v: int| v == 0 || (v > 0 && is_real(v - 1))),
    }
}

/// CRV.noBoundRealLraTp checks the binder of each Tp occurrence.
pub open spec fn has_no_bound_real_lra_tp_spec(f: CoreFormula) -> bool {
    lra_no_bound_real_tp(lra_formula_view(f), |v: int| false)
}

pub open spec fn lra_poly_wf(p: LraPoly) -> bool
    decreases p,
{
    match p {
        LraPoly::Var(_) => true,
        LraPoly::MalformedConst => false,
        LraPoly::Const(_) => true,
        LraPoly::Add(l, r) => lra_poly_wf(*l) && lra_poly_wf(*r),
        LraPoly::Sub(l, r) => lra_poly_wf(*l) && lra_poly_wf(*r),
        LraPoly::Mul(l, r) => lra_poly_wf(*l) && lra_poly_wf(*r),
    }
}

pub open spec fn lra_formula_wf(f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, l, r) => lra_poly_wf(l) && lra_poly_wf(r),
        LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => true,
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::ExR, p)
            | LraFormula::Unary(LraUnary::ExAdom, p) => lra_formula_wf(*p),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q) => lra_formula_wf(*p) && lra_formula_wf(*q),
        LraFormula::Unary(LraUnary::Prev(i), p)
            | LraFormula::Unary(LraUnary::Once(i), p)
            | LraFormula::Unary(LraUnary::Next(i), p)
            | LraFormula::Unary(LraUnary::Eventually(i), p) => i.well_formed_spec() && lra_formula_wf(*p),
        LraFormula::Binary(LraBinary::Since(i), p, q)
            | LraFormula::Binary(LraBinary::Until(i), p, q) => i.well_formed_spec() && lra_formula_wf(*p) && lra_formula_wf(*q),
    }
}

/// CRV.wellFormedQ with the Rust rational-representation invariant.
pub open spec fn core_formula_all_wf_spec(f: CoreFormula) -> bool {
    lra_formula_wf(lra_formula_view(f))
}

pub open spec fn lra_binds_where(f: LraFormula, target: int) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Tp(_)
            | LraFormula::Unary(LraUnary::Neg, _) => false,
        LraFormula::Rel(_, args) => args.contains(target),
        LraFormula::Binary(LraBinary::Conj, p, q) => lra_binds_where(*p, target) || lra_binds_where(*q, target),
        LraFormula::Binary(LraBinary::Disj, p, q) => lra_binds_where(*p, target) && lra_binds_where(*q, target),
        LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p) => lra_binds_where(*p, target),
        LraFormula::Binary(LraBinary::Since(_), _, q)
            | LraFormula::Binary(LraBinary::Until(_), _, q) => lra_binds_where(*q, target),
        LraFormula::Unary(LraUnary::ExR, p)
            | LraFormula::Unary(LraUnary::ExAdom, p) => lra_binds_where(*p, lra_lift_target(target)),
    }
}

pub open spec fn lra_formula_guarded_adom(f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => true,
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::ExR, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p) => lra_formula_guarded_adom(*p),
        LraFormula::Unary(LraUnary::ExAdom, p) => lra_formula_guarded_adom(*p) && lra_binds_where(*p, 0),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q)
            | LraFormula::Binary(LraBinary::Until(_), p, q) => lra_formula_guarded_adom(*p) && lra_formula_guarded_adom(*q),
    }
}

/// CRV.guardedAdomQ requires a guaranteed relation occurrence for each ExAdom.
pub open spec fn core_formula_guarded_adom_spec(f: CoreFormula) -> bool {
    lra_formula_guarded_adom(lra_formula_view(f))
}

pub open spec fn lra_upper_span(i: Interval) -> Option<real> {
    match i.right {
        RightBound::Infinite => None,
        RightBound::Finite(r) => Some(lra_rat_value(r.view_rat())),
    }
}

pub open spec fn lra_horizon_add(a: Option<real>, b: Option<real>) -> Option<real> {
    match (a, b) {
        (None, None) => None,
        (None, Some(_)) => None,
        (Some(_), None) => None,
        (Some(x), Some(y)) => Some((x + y)),
    }
}

pub open spec fn lra_horizon_max(a: Option<real>, b: Option<real>) -> Option<real> {
    match (a, b) {
        (None, None) => None,
        (None, Some(_)) => None,
        (Some(_), None) => None,
        (Some(x), Some(y)) => Some(if x <= y { y } else { x }),
    }
}

/// CRV.horizon, computed on the source formula before collapse.
pub open spec fn lra_formula_horizon(f: LraFormula) -> (Option<real>, Option<real>)
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => (Some(0 as real), Some(0 as real)),
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::ExAdom, p)
            | LraFormula::Unary(LraUnary::ExR, p) => {
            let h_p = lra_formula_horizon(*p);
            h_p
        },
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q) => {
            let h_p = lra_formula_horizon(*p);
            let h_q = lra_formula_horizon(*q);
            (lra_horizon_max(h_p.0, h_q.0), lra_horizon_max(h_p.1, h_q.1))
        },
        LraFormula::Unary(LraUnary::Prev(i), p)
            | LraFormula::Unary(LraUnary::Once(i), p) => {
            let h_p = lra_formula_horizon(*p);
            (lra_horizon_add(lra_upper_span(i), h_p.0), h_p.1)
        },
        LraFormula::Binary(LraBinary::Since(i), p, q) => {
            let h_p = lra_formula_horizon(*p);
            let h_q = lra_formula_horizon(*q);
            (lra_horizon_add(lra_upper_span(i), lra_horizon_max(h_p.0, h_q.0)), lra_horizon_max(h_p.1, h_q.1))
        },
        LraFormula::Unary(LraUnary::Next(i), p)
            | LraFormula::Unary(LraUnary::Eventually(i), p) => {
            let h_p = lra_formula_horizon(*p);
            (h_p.0, lra_horizon_add(lra_upper_span(i), h_p.1))
        },
        LraFormula::Binary(LraBinary::Until(i), p, q) => {
            let h_p = lra_formula_horizon(*p);
            let h_q = lra_formula_horizon(*q);
            (lra_horizon_max(h_p.0, h_q.0), lra_horizon_add(lra_upper_span(i), lra_horizon_max(h_p.1, h_q.1)))
        },
    }
}

pub open spec fn core_formula_bounded_horizon_spec(f: CoreFormula) -> bool {
    let (past, future) = lra_formula_horizon(lra_formula_view(f));
    past.is_some() && future.is_some()
}

// CRV.lraCoreFalsum and CRV.lraCoreVerum.
pub open spec fn lra_truth_formula(value: bool) -> LraFormula {
    if value {
        LraFormula::Atom(CmpOp::Eq, LraPoly::Const(0 as real), LraPoly::Const(0 as real))
    } else {
        LraFormula::Atom(CmpOp::Eq, LraPoly::Const(0 as real), LraPoly::Const(1 as real))
    }
}

pub open spec fn lra_ex_adom(p: LraFormula) -> LraFormula {
    LraFormula::Unary(LraUnary::ExAdom, Box::new(p))
}

pub open spec fn lra_conj(p: LraFormula, q: LraFormula) -> LraFormula {
    LraFormula::Binary(LraBinary::Conj, Box::new(p), Box::new(q))
}

pub open spec fn lra_eq_vars(x: int, y: int) -> LraFormula {
    LraFormula::Atom(CmpOp::Eq, LraPoly::Var(x), LraPoly::Var(y))
}

// CRV.separateLraRelGo: work backwards through occurrences, keeping duplicate
// occurrences separate. Each fresh variable is equated to the lifted target.
pub open spec fn lra_separate_rel(
    rel: Seq<char>, args: Seq<int>, target: int, remaining: nat,
) -> LraFormula
    decreases remaining,
{
    if remaining == 0 {
        LraFormula::Rel(rel, args)
    } else {
        let i = remaining - 1;
        if i >= args.len() {
            lra_separate_rel(rel, args, target, i as nat)
        } else if args[i] == target {
            let lifted = Seq::new(args.len(), |j: int| if j == i { 0 } else { args[j] + 1 });
            lra_ex_adom(lra_conj(
                lra_eq_vars(0, target + 1),
                lra_separate_rel(rel, lifted, lra_lift_target(target), i as nat),
            ))
        } else {
            lra_separate_rel(rel, args, target, i as nat)
        }
    }
}

// CRV.separateLraDBWith.
pub open spec fn lra_separate_db(f: LraFormula, target: int, sep_tp: bool) -> LraFormula
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _) => f,
        LraFormula::Rel(rel, args) => lra_separate_rel(rel, args, target, args.len()),
        LraFormula::Tp(v) => if sep_tp { if v == target { lra_ex_adom(lra_conj(lra_eq_vars(0, v + 1), LraFormula::Tp(0))) } else { f } } else { f },
        LraFormula::Unary(LraUnary::Neg, p) => LraFormula::Unary(LraUnary::Neg, Box::new(lra_separate_db(*p, target, sep_tp))),
        LraFormula::Binary(LraBinary::Conj, p, q) => lra_conj(lra_separate_db(*p, target, sep_tp), lra_separate_db(*q, target, sep_tp)),
        LraFormula::Binary(LraBinary::Disj, p, q) => LraFormula::Binary(LraBinary::Disj, Box::new(lra_separate_db(*p, target, sep_tp)), Box::new(lra_separate_db(*q, target, sep_tp))),
        LraFormula::Unary(LraUnary::Prev(i), p) => LraFormula::Unary(LraUnary::Prev(i), Box::new(lra_separate_db(*p, target, sep_tp))),
        LraFormula::Unary(LraUnary::Once(i), p) => LraFormula::Unary(LraUnary::Once(i), Box::new(lra_separate_db(*p, target, sep_tp))),
        LraFormula::Binary(LraBinary::Since(i), p, q) => LraFormula::Binary(LraBinary::Since(i), Box::new(lra_separate_db(*p, target, sep_tp)), Box::new(lra_separate_db(*q, target, sep_tp))),
        LraFormula::Unary(LraUnary::Next(i), p) => LraFormula::Unary(LraUnary::Next(i), Box::new(lra_separate_db(*p, target, sep_tp))),
        LraFormula::Unary(LraUnary::Eventually(i), p) => LraFormula::Unary(LraUnary::Eventually(i), Box::new(lra_separate_db(*p, target, sep_tp))),
        LraFormula::Binary(LraBinary::Until(i), p, q) => LraFormula::Binary(LraBinary::Until(i), Box::new(lra_separate_db(*p, target, sep_tp)), Box::new(lra_separate_db(*q, target, sep_tp))),
        LraFormula::Unary(LraUnary::ExAdom, p) => lra_ex_adom(lra_separate_db(*p, lra_lift_target(target), sep_tp)),
        LraFormula::Unary(LraUnary::ExR, p) => LraFormula::Unary(LraUnary::ExR, Box::new(lra_separate_db(*p, lra_lift_target(target), sep_tp))),
    }
}

pub open spec fn lra_poly_no_target(p: LraPoly, target: int) -> bool
    decreases p,
{
    match p {
        LraPoly::Const(_) => true,
        LraPoly::Var(v) => v != target,
        LraPoly::Add(l, r) => lra_poly_no_target(*l, target) && lra_poly_no_target(*r, target),
        LraPoly::Sub(l, r) => lra_poly_no_target(*l, target) && lra_poly_no_target(*r, target),
        LraPoly::Mul(l, r) => lra_poly_no_target(*l, target) && lra_poly_no_target(*r, target),
        LraPoly::MalformedConst => true,
    }
}

pub open spec fn lra_rename_poly(p: LraPoly, rename: spec_fn(int) -> int) -> LraPoly
    decreases p,
{
    match p {
        LraPoly::Var(v) => LraPoly::Var(rename(v)),
        LraPoly::Const(_) => p,
        LraPoly::Add(l, r) => LraPoly::Add(Box::new(lra_rename_poly(*l, rename)), Box::new(lra_rename_poly(*r, rename))),
        LraPoly::Sub(l, r) => LraPoly::Sub(Box::new(lra_rename_poly(*l, rename)), Box::new(lra_rename_poly(*r, rename))),
        LraPoly::Mul(l, r) => LraPoly::Mul(Box::new(lra_rename_poly(*l, rename)), Box::new(lra_rename_poly(*r, rename))),
        LraPoly::MalformedConst => p,
    }
}

pub ghost struct LraTemplate {
    pub slots: nat,
    pub boundary: LraPoly,
}

/// CRV.collectLraTemplates and LraTemplate.bind. Under depth Adom binders the
/// target has index depth. Template slot zero comes from the outermost of
/// those binders. CRV.lraBindActiveSlots binds slot zero first, so it is the
/// innermost binder in the eventual candidate.
pub open spec fn lra_collect_templates(f: LraFormula, depth: nat) -> Seq<LraTemplate>
    decreases f,
{
    match f {
        LraFormula::Atom(op, l, r) => match lra_extract_linear_atom(op, l, r, depth as int) {
            Some(LraLinearAtom::Unit(_, b)) if lra_poly_no_target(b, depth as int) =>
                seq![LraTemplate {
                    slots: depth,
                    boundary: lra_rename_poly(b, |v: int| if v < depth { depth - 1 - v } else { v - 1 }),
                }],
            _ => Seq::empty(),
        },
        LraFormula::Rel(_, _)
            | LraFormula::Tp(_)
            | LraFormula::Unary(LraUnary::ExR, _) => Seq::empty(),
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p) => lra_collect_templates(*p, depth),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q)
            | LraFormula::Binary(LraBinary::Until(_), p, q) => lra_collect_templates(*p, depth) + lra_collect_templates(*q, depth),
        LraFormula::Unary(LraUnary::ExAdom, p) => lra_collect_templates(*p, depth + 1),
    }
}

pub ghost enum LraVirtualPoint {
    NegInf,
    Exact(LraPoly),
    After(LraPoly),
}

// Atom case of CRV.substLraVirtualPt after applying the target erasure.
pub open spec fn lra_subst_unit(
    op: CmpOp, point: LraVirtualPoint, bound: LraPoly, depth: int,
) -> LraFormula {
    match point {
        LraVirtualPoint::NegInf => {
            match op {
                CmpOp::Eq | CmpOp::Gt | CmpOp::Ge => lra_truth_formula(false),
                CmpOp::Ne | CmpOp::Lt | CmpOp::Le => lra_truth_formula(true),
            }
        },
        LraVirtualPoint::Exact(t_star) => {
            let lifted = lra_rename_poly(t_star, |v: int| v + depth);
            match op {
                CmpOp::Eq => LraFormula::Atom(CmpOp::Eq, lifted, bound),
                CmpOp::Ne => LraFormula::Atom(CmpOp::Ne, lifted, bound),
                CmpOp::Lt => LraFormula::Atom(CmpOp::Lt, lifted, bound),
                CmpOp::Le => LraFormula::Atom(CmpOp::Le, lifted, bound),
                CmpOp::Gt => LraFormula::Atom(CmpOp::Gt, lifted, bound),
                CmpOp::Ge => LraFormula::Atom(CmpOp::Ge, lifted, bound),
            }
        },
        LraVirtualPoint::After(t_star) => {
            let lifted = lra_rename_poly(t_star, |v: int| v + depth);
            match op {
                CmpOp::Eq => lra_truth_formula(false),
                CmpOp::Ne => lra_truth_formula(true),
                CmpOp::Lt | CmpOp::Le => LraFormula::Atom(CmpOp::Lt, lifted, bound),
                CmpOp::Gt | CmpOp::Ge => LraFormula::Atom(CmpOp::Le, bound, lifted),
            }
        },
    }
}

/// CRV.substLraVirtualPt, with the original local binders under depth and
/// the freshly introduced template slots just outside those local binders.
pub open spec fn lra_subst_virtual_point(
    f: LraFormula, point: LraVirtualPoint, slots: nat, depth: int,
) -> LraFormula
    decreases f,
{
    let project = |v: int| if v < depth { v } else { v + slots - 1 };
    match f {
        LraFormula::Atom(op, l, r) => match lra_extract_linear_atom(op, l, r, depth) {
            Some(LraLinearAtom::Free(cmp, a, b))
                if lra_poly_no_target(a, depth) && lra_poly_no_target(b, depth) =>
                LraFormula::Atom(cmp, lra_rename_poly(a, project), lra_rename_poly(b, project)),
            Some(LraLinearAtom::Unit(cmp, b)) if lra_poly_no_target(b, depth) =>
                lra_subst_unit(cmp, point, lra_rename_poly(b, project), depth),
            _ => lra_truth_formula(false),
        },
        LraFormula::Rel(rel, args) => if args.contains(depth) {
            lra_truth_formula(false)
        } else {
            LraFormula::Rel(rel, Seq::new(args.len(), |i: int| project(args[i])))
        },
        LraFormula::Tp(v) => if v == depth {
            lra_truth_formula(false)
        } else {
            LraFormula::Tp(project(v))
        },
        LraFormula::Unary(op @ LraUnary::Neg, p) =>
            LraFormula::Unary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth))),
        LraFormula::Binary(op @ LraBinary::Conj, p, q) =>
            LraFormula::Binary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth)), Box::new(lra_subst_virtual_point(*q, point, slots, depth))),
        LraFormula::Binary(op @ LraBinary::Disj, p, q) =>
            LraFormula::Binary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth)), Box::new(lra_subst_virtual_point(*q, point, slots, depth))),
        LraFormula::Unary(op @ LraUnary::Prev(_), p) =>
            LraFormula::Unary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth))),
        LraFormula::Unary(op @ LraUnary::Once(_), p) =>
            LraFormula::Unary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth))),
        LraFormula::Binary(op @ LraBinary::Since(_), p, q) =>
            LraFormula::Binary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth)), Box::new(lra_subst_virtual_point(*q, point, slots, depth))),
        LraFormula::Unary(op @ LraUnary::Next(_), p) =>
            LraFormula::Unary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth))),
        LraFormula::Unary(op @ LraUnary::Eventually(_), p) =>
            LraFormula::Unary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth))),
        LraFormula::Binary(op @ LraBinary::Until(_), p, q) =>
            LraFormula::Binary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth)), Box::new(lra_subst_virtual_point(*q, point, slots, depth))),
        LraFormula::Unary(op @ LraUnary::ExAdom, p) =>
            LraFormula::Unary(op, Box::new(lra_subst_virtual_point(*p, point, slots, depth + 1))),
        LraFormula::Unary(LraUnary::ExR, _) => lra_truth_formula(false),
    }
}

pub open spec fn lra_bind_active_slots(slots: nat, f: LraFormula) -> LraFormula
    decreases slots,
{
    if slots == 0 { f } else { lra_bind_active_slots((slots - 1) as nat, lra_ex_adom(f)) }
}

pub open spec fn lra_template_candidate(f: LraFormula, template: LraTemplate, after: bool) -> LraFormula {
    let point = if after { LraVirtualPoint::After(template.boundary) } else { LraVirtualPoint::Exact(template.boundary) };
    lra_bind_active_slots(template.slots, lra_subst_virtual_point(f, point, template.slots, 0))
}

pub open spec fn lra_disjoin(candidates: Seq<LraFormula>) -> LraFormula
    decreases candidates.len(),
{
    if candidates.len() == 0 {
        lra_truth_formula(false)
    } else {
        LraFormula::Binary(
            LraBinary::Disj,
            Box::new(candidates[0]),
            Box::new(lra_disjoin(candidates.drop_first())),
        )
    }
}

/// CRV.elimOneExR_philly and CRV.lraCandidatesCore.
pub open spec fn lra_elim_one_ex_r(sep_tp: bool, f: LraFormula) -> LraFormula {
    let body = lra_separate_db(f, 0, sep_tp);
    let templates = lra_collect_templates(body, 0);
    let neg_inf = lra_subst_virtual_point(body, LraVirtualPoint::NegInf, 0, 0);
    let exact = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], false));
    let after = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], true));
    lra_disjoin(seq![neg_inf] + exact + after)
}

pub open spec fn lra_collapse_formula(sep_tp: bool, f: LraFormula) -> LraFormula
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => f,
        LraFormula::Unary(LraUnary::Neg, p) => LraFormula::Unary(LraUnary::Neg, Box::new(lra_collapse_formula(sep_tp, *p))),
        LraFormula::Binary(LraBinary::Conj, p, q) => LraFormula::Binary(LraBinary::Conj, Box::new(lra_collapse_formula(sep_tp, *p)), Box::new(lra_collapse_formula(sep_tp, *q))),
        LraFormula::Binary(LraBinary::Disj, p, q) => LraFormula::Binary(LraBinary::Disj, Box::new(lra_collapse_formula(sep_tp, *p)), Box::new(lra_collapse_formula(sep_tp, *q))),
        LraFormula::Unary(LraUnary::Prev(i), p) => LraFormula::Unary(LraUnary::Prev(i), Box::new(lra_collapse_formula(sep_tp, *p))),
        LraFormula::Unary(LraUnary::Once(i), p) => LraFormula::Unary(LraUnary::Once(i), Box::new(lra_collapse_formula(sep_tp, *p))),
        LraFormula::Binary(LraBinary::Since(i), p, q) => LraFormula::Binary(LraBinary::Since(i), Box::new(lra_collapse_formula(sep_tp, *p)), Box::new(lra_collapse_formula(sep_tp, *q))),
        LraFormula::Unary(LraUnary::Next(i), p) => LraFormula::Unary(LraUnary::Next(i), Box::new(lra_collapse_formula(sep_tp, *p))),
        LraFormula::Unary(LraUnary::Eventually(i), p) => LraFormula::Unary(LraUnary::Eventually(i), Box::new(lra_collapse_formula(sep_tp, *p))),
        LraFormula::Binary(LraBinary::Until(i), p, q) => LraFormula::Binary(LraBinary::Until(i), Box::new(lra_collapse_formula(sep_tp, *p)), Box::new(lra_collapse_formula(sep_tp, *q))),
        LraFormula::Unary(LraUnary::ExAdom, p) => LraFormula::Unary(LraUnary::ExAdom, Box::new(lra_collapse_formula(sep_tp, *p))),
        LraFormula::Unary(LraUnary::ExR, p) => lra_elim_one_ex_r(sep_tp, lra_collapse_formula(sep_tp, *p)),
    }
}

/// CRV.rqcCollapseLraPhilly.
pub open spec fn rqc_collapse_lra_philly_spec(sep_tp: bool, f: CoreFormula) -> LraFormula {
    lra_collapse_formula(sep_tp, lra_formula_view(f))
}

proof fn lemma_lra_substitution_no_ex_r(f: LraFormula, point: LraVirtualPoint, slots: nat, depth: int)
    ensures lra_formula_no_ex_r(lra_subst_virtual_point(f, point, slots, depth)),
    decreases f,
{
    match f {
        LraFormula::Unary(LraUnary::ExR, _) => {},
        LraFormula::Unary(op, p) => {
            let next_depth = if op == LraUnary::ExAdom { depth + 1 } else { depth };
            lemma_lra_substitution_no_ex_r(*p, point, slots, next_depth);
        },
        LraFormula::Binary(_, p, q) => {
            lemma_lra_substitution_no_ex_r(*p, point, slots, depth);
            lemma_lra_substitution_no_ex_r(*q, point, slots, depth);
        },
        _ => {},
    }
}

proof fn lemma_lra_slots_no_ex_r(slots: nat, f: LraFormula)
    requires lra_formula_no_ex_r(f),
    ensures lra_formula_no_ex_r(lra_bind_active_slots(slots, f)),
    decreases slots,
{
    if slots > 0 {
        lemma_lra_slots_no_ex_r((slots - 1) as nat, lra_ex_adom(f));
    }
}

proof fn lemma_lra_disjoin_no_ex_r(candidates: Seq<LraFormula>)
    requires forall|i: int| 0 <= i < candidates.len() ==> #[trigger] lra_formula_no_ex_r(candidates[i]),
    ensures lra_formula_no_ex_r(lra_disjoin(candidates)),
    decreases candidates.len(),
{
    if candidates.len() > 0 {
        assert(lra_formula_no_ex_r(candidates[0]));
        let tail = candidates.drop_first();
        assert forall|i: int| 0 <= i < tail.len() implies #[trigger] lra_formula_no_ex_r(tail[i]) by {
            assert(tail[i] == candidates[i + 1]);
        }
        lemma_lra_disjoin_no_ex_r(tail);
    }
}

proof fn lemma_lra_template_candidates_no_ex_r(body: LraFormula, templates: Seq<LraTemplate>, after: bool)
    ensures forall|i: int| 0 <= i < templates.len() ==>
        #[trigger] lra_formula_no_ex_r(lra_template_candidate(body, templates[i], after)),
{
    assert forall|i: int| 0 <= i < templates.len() implies
        #[trigger] lra_formula_no_ex_r(lra_template_candidate(body, templates[i], after)) by {
        let template = templates[i];
        let point = if after { LraVirtualPoint::After(template.boundary) } else { LraVirtualPoint::Exact(template.boundary) };
        let subst = lra_subst_virtual_point(body, point, template.slots, 0);
        lemma_lra_substitution_no_ex_r(body, point, template.slots, 0);
        lemma_lra_slots_no_ex_r(template.slots, subst);
    }
}

proof fn lemma_lra_elimination_no_ex_r(sep_tp: bool, f: LraFormula)
    ensures lra_formula_no_ex_r(lra_elim_one_ex_r(sep_tp, f)),
{
    let body = lra_separate_db(f, 0, sep_tp);
    let templates = lra_collect_templates(body, 0);
    let neg_inf = lra_subst_virtual_point(body, LraVirtualPoint::NegInf, 0, 0);
    let exact = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], false));
    let after = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], true));
    let candidates = seq![neg_inf] + exact + after;
    lemma_lra_substitution_no_ex_r(body, LraVirtualPoint::NegInf, 0, 0);
    lemma_lra_template_candidates_no_ex_r(body, templates, false);
    lemma_lra_template_candidates_no_ex_r(body, templates, true);
    assert forall|i: int| 0 <= i < candidates.len() implies
        #[trigger] lra_formula_no_ex_r(candidates[i]) by {
        if i == 0 {
            assert(candidates[i] == neg_inf);
        } else if i <= templates.len() {
            assert(candidates[i] == exact[i - 1]);
            assert(exact[i - 1] == lra_template_candidate(body, templates[i - 1], false));
        } else {
            let j = i - 1 - templates.len() as int;
            assert(candidates[i] == after[j]);
            assert(after[j] == lra_template_candidate(body, templates[j], true));
        }
    }
    lemma_lra_disjoin_no_ex_r(candidates);
}

/// CRV.rqcCollapseLraPhilly_noExR on the structural model.
pub proof fn lemma_lra_collapse_no_ex_r(sep_tp: bool, f: LraFormula)
    ensures lra_formula_no_ex_r(lra_collapse_formula(sep_tp, f)),
    decreases f,
{
    match f {
        LraFormula::Unary(LraUnary::ExR, p) => {
            lemma_lra_elimination_no_ex_r(sep_tp, lra_collapse_formula(sep_tp, *p));
        },
        LraFormula::Unary(_, p) => lemma_lra_collapse_no_ex_r(sep_tp, *p),
        LraFormula::Binary(_, p, q) => {
            lemma_lra_collapse_no_ex_r(sep_tp, *p);
            lemma_lra_collapse_no_ex_r(sep_tp, *q);
        },
        _ => {},
    }
}

pub open spec fn lra_poly_indices_fit(p: LraPoly) -> bool
    decreases p,
{
    match p {
        LraPoly::Var(v) => 0 <= v <= usize::MAX,
        LraPoly::MalformedConst => true,
        LraPoly::Const(_) => true,
        LraPoly::Add(l, r) => lra_poly_indices_fit(*l) && lra_poly_indices_fit(*r),
        LraPoly::Sub(l, r) => lra_poly_indices_fit(*l) && lra_poly_indices_fit(*r),
        LraPoly::Mul(l, r) => lra_poly_indices_fit(*l) && lra_poly_indices_fit(*r),
    }
}

pub open spec fn lra_formula_indices_fit(f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, l, r) => lra_poly_indices_fit(l) && lra_poly_indices_fit(r),
        LraFormula::Rel(_, args) => forall|i: int| 0 <= i < args.len() ==> 0 <= #[trigger] args[i] <= usize::MAX,
        LraFormula::Tp(v) => 0 <= v <= usize::MAX,
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p)
            | LraFormula::Unary(LraUnary::ExAdom, p)
            | LraFormula::Unary(LraUnary::ExR, p) => lra_formula_indices_fit(*p),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q)
            | LraFormula::Binary(LraBinary::Until(_), p, q) => lra_formula_indices_fit(*p) && lra_formula_indices_fit(*q),
    }
}

/// Lean indices are unbounded. Check the Rust range for each separated body,
/// template slot count, and generated candidate, including inner collapses.
pub open spec fn lra_collapse_indices_fit(sep_tp: bool, f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Unary(LraUnary::ExR, p) => {
            let separated = lra_separate_db(lra_collapse_formula(sep_tp, *p), 0, sep_tp);
            let templates = lra_collect_templates(separated, 0);
            &&& lra_collapse_indices_fit(sep_tp, *p)
            &&& lra_formula_indices_fit(separated)
            &&& lra_formula_indices_fit(lra_subst_virtual_point(separated, LraVirtualPoint::NegInf, 0, 0))
            &&& forall|i: int| 0 <= i < templates.len() ==> {
                let template = #[trigger] templates[i];
                &&& template.slots <= usize::MAX
                &&& lra_formula_indices_fit(lra_template_candidate(separated, template, false))
                &&& lra_formula_indices_fit(lra_template_candidate(separated, template, true))
            }
        },
        LraFormula::Unary(LraUnary::ExAdom, p)
            | LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::Next(_), p)
            | LraFormula::Unary(LraUnary::Eventually(_), p) => lra_collapse_indices_fit(sep_tp, *p),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q)
            | LraFormula::Binary(LraBinary::Until(_), p, q) => lra_collapse_indices_fit(sep_tp, *p) && lra_collapse_indices_fit(sep_tp, *q),
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => lra_formula_indices_fit(f),
    }
}

/// Compile an affine expression into the polynomial notation of the query
/// view, including the left-constant representation of scalar multiplication.
pub open spec fn lra_compile_affine(p: LraPoly) -> Option<LraPoly>
    decreases p,
{
    match p {
        LraPoly::Const(r) => Some(LraPoly::Const(r)),
        LraPoly::Var(r) => Some(LraPoly::Var(r)),
        LraPoly::Add(l, r) => match (lra_compile_affine(*l), lra_compile_affine(*r)) {
            (Some(a), Some(b)) => Some(LraPoly::Add(Box::new(a), Box::new(b))),
            _ => None,
        },
        LraPoly::Sub(l, r) => match (lra_compile_affine(*l), lra_compile_affine(*r)) {
            (Some(a), Some(b)) => Some(LraPoly::Sub(Box::new(a), Box::new(b))),
            _ => None,
        },
        LraPoly::Mul(l, r) => match lra_poly_constant(*l) {
            Some(c) => match lra_compile_affine(*r) {
                Some(a) => Some(LraPoly::Mul(Box::new(LraPoly::Const(c)), Box::new(a))),
                _ => None,
            },
            None => match (lra_poly_constant(*r), lra_compile_affine(*l)) {
                (Some(c), Some(a)) => Some(LraPoly::Mul(Box::new(LraPoly::Const(c)), Box::new(a))),
                _ => None,
            },
        },
        LraPoly::MalformedConst => None,
    }
}

/// CRV.compileBody, expressed in the structural view of an affine query.
pub open spec fn lra_compile_body(f: LraFormula) -> Option<LraFormula>
    decreases f,
{
    match f {
        LraFormula::Atom(op, l, r) => match (lra_compile_affine(l), lra_compile_affine(r)) {
            (Some(a), Some(b)) => Some(LraFormula::Atom(op, a, b)),
            _ => None,
        },
        LraFormula::Rel(_, _) => Some(f),
        LraFormula::Tp(_) => Some(f),
        LraFormula::Unary(op @ LraUnary::Neg, p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
        LraFormula::Binary(op @ LraBinary::Conj, p, q) => match (lra_compile_body(*p), lra_compile_body(*q)) {
            (Some(a), Some(b)) => Some(LraFormula::Binary(op, Box::new(a), Box::new(b))),
            _ => None,
        },
        LraFormula::Binary(op @ LraBinary::Disj, p, q) => match (lra_compile_body(*p), lra_compile_body(*q)) {
            (Some(a), Some(b)) => Some(LraFormula::Binary(op, Box::new(a), Box::new(b))),
            _ => None,
        },
        LraFormula::Unary(op @ LraUnary::Prev(_), p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
        LraFormula::Unary(op @ LraUnary::Once(_), p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
        LraFormula::Binary(op @ LraBinary::Since(_), p, q) => match (lra_compile_body(*p), lra_compile_body(*q)) {
            (Some(a), Some(b)) => Some(LraFormula::Binary(op, Box::new(a), Box::new(b))),
            _ => None,
        },
        LraFormula::Unary(op @ LraUnary::Next(_), p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
        LraFormula::Unary(op @ LraUnary::Eventually(_), p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
        LraFormula::Binary(op @ LraBinary::Until(_), p, q) => match (lra_compile_body(*p), lra_compile_body(*q)) {
            (Some(a), Some(b)) => Some(LraFormula::Binary(op, Box::new(a), Box::new(b))),
            _ => None,
        },
        LraFormula::Unary(op @ LraUnary::ExAdom, p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
        LraFormula::Unary(op @ LraUnary::ExR, p) => match lra_compile_body(*p) {
            Some(a) => Some(LraFormula::Unary(op, Box::new(a))),
            None => None,
        },
    }
}

/// CRV.rqcCollapseLraPhilly_sound uses trace-wide membership for the collapse
/// itself. The compiler theorem requires the stronger per-snapshot condition.
pub open spec fn lra_collapse_sound_spec(
    sep_tp: bool, source: CoreFormula, collapsed: CoreFormula,
    trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>,
) -> bool {
    (trace.wf_spec()
        && anchor < trace.ts_spec().len()
        && env_rat_wf(env)
        && core_formula_min_env_spec(source) <= env.len()
        && (sep_tp ==> lra_times_in_data_domain_spec(trace))
        ==> (eval_lra_spec(collapsed, trace, anchor, env) == eval_lra_spec(source, trace, anchor, env)))
}

/// The CTRA plan includes the nonnegative, well-formed horizon from Lean.
/// Its two metadata fields preserve the separation and source environment
/// requirements even if the compiled body drops a free variable.
pub open spec fn lra_philly_plan_wf_spec(plan: LraPhillyCollapsedPlan) -> bool {
    plan.plan_spec().wf()
        && plan.requires_times_in_data_domain_spec() == plan.sep_tp_spec()
        && lra_query_min_env_spec(plan.body_spec()) <= plan.min_env_len_spec()
}

/// CRV.evalLraPhillyPlan uses the CTRA evaluator on the window specified by
/// the stored horizon, with the original trace and anchor as inputs.
pub open spec fn eval_lra_philly_plan_spec(
    plan: LraPhillyCollapsedPlan, trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>,
) -> bool {
    eval_plan_spec(plan.plan_spec(), trace, anchor, env)
}

pub open spec fn lra_philly_eval_error_spec(
    plan: LraPhillyCollapsedPlan, trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>,
) -> Option<LraPhillyRqcError> {
    if (!(trace.wf_spec()) || trace.ts_spec().len() <= anchor) {
        Some(LraPhillyRqcError::MalformedTrace)
    } else if !(env_rat_wf(env)) {
        Some(LraPhillyRqcError::MalformedEnv)
    } else if !(lra_philly_plan_wf_spec(plan)) {
        Some(LraPhillyRqcError::InvalidPlan)
    } else if env.len() < plan.min_env_len_spec() {
        Some(LraPhillyRqcError::MalformedEnv)
    } else if (plan.requires_times_in_data_domain_spec() && !(lra_event_times_in_snapshot_spec(trace))) {
        Some(LraPhillyRqcError::TimesNotInDataDomain)
    } else {
        None
    }
}

/// CRV.compileLraPhillyRqc_sound, for each valid trace, anchor and valuation.
pub open spec fn lra_philly_eval_sound_spec(
    source: CoreFormula, plan: LraPhillyCollapsedPlan, trace: IndexedTrace,
    anchor: usize, env: Seq<ExactRat>,
) -> bool {
    (lra_philly_eval_error_spec(plan, trace, anchor, env).is_none()
        && core_formula_min_env_spec(source) <= env.len()
        ==> (eval_lra_philly_plan_spec(plan, trace, anchor, env) == eval_lra_spec(source, trace, anchor, env)))
}

pub open spec fn lra_philly_input_error_spec(sep_tp: bool, f: CoreFormula) -> Option<LraPhillyRqcError> {
    if !(core_formula_all_wf_spec(f)) {
        Some(LraPhillyRqcError::Compile(CompileError::MalformedInterval))
    } else if !(core_formula_guarded_adom_spec(f)) {
        Some(LraPhillyRqcError::Compile(CompileError::UnguardedAdom))
    } else if !(has_linear_ex_r_targets_spec(f)) {
        Some(LraPhillyRqcError::NonLinearExRTarget)
    } else if (!(sep_tp) && !(has_no_bound_real_lra_tp_spec(f))) {
        Some(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain)
    } else {
        let h = lra_formula_horizon(lra_formula_view(f));
        if (!(h.0.is_some()) || !(h.1.is_some())) {
            Some(LraPhillyRqcError::Compile(CompileError::UnboundedHorizon))
        } else if ((match h.0 { Some(bound) => bound, None => (0 as real) }) < (0 as real) || (match h.1 { Some(bound) => bound, None => (0 as real) }) < (0 as real)) {
            Some(LraPhillyRqcError::Compile(CompileError::MalformedInterval))
        } else {
            None
        }
    }
}

pub open spec fn lra_philly_compiled_spec(sep_tp: bool, f: CoreFormula, plan: LraPhillyCollapsedPlan) -> bool {
    let collapsed = rqc_collapse_lra_philly_spec(sep_tp, f);
    let h = lra_formula_horizon(lra_formula_view(f));
    let body = lra_compile_body(collapsed);
    &&& lra_philly_plan_wf_spec(plan)
    &&& plan.sep_tp_spec() == sep_tp
    &&& plan.min_env_len_spec() as nat == core_formula_min_env_spec(f)
    &&& h.0 == Some(lra_rat_value(plan.past_spec().view_rat()))
    &&& h.1 == Some(lra_rat_value(plan.future_spec().view_rat()))
    &&& lra_formula_no_ex_r(collapsed)
    &&& body.is_some()
    &&& lra_affine_query_view(plan.body_spec()) == body
    &&& forall|trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>|
        #[trigger] lra_philly_eval_sound_spec(f, plan, trace, anchor, env)
}

spec fn lra_no_ex_r_formula_size(f: CoreFormula) -> nat
    decreases f,
{
    match f {
        CoreFormula::Neg(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p)
        | CoreFormula::ExAdom(p)
        | CoreFormula::ExR(p) => 1 + lra_no_ex_r_formula_size(*p),
        CoreFormula::Conj(p, q)
        | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q)
        | CoreFormula::Until(_, p, q) => 1 + lra_no_ex_r_formula_size(*p) + lra_no_ex_r_formula_size(*q),
        _ => 1,
    }
}

spec fn lra_no_ex_r_work_size(work: Seq<&CoreFormula>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lra_no_ex_r_work_size(work.drop_last()) + lra_no_ex_r_formula_size(*work.last()) }
}

spec fn lra_no_ex_r_pending(work: Seq<&CoreFormula>) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] is_no_ex_r_spec(*work[i])
}

proof fn lemma_lra_no_ex_r_push(work: Seq<&CoreFormula>, node: &CoreFormula)
    ensures
        lra_no_ex_r_pending(work.push(node)) == (lra_no_ex_r_pending(work) && is_no_ex_r_spec(*node)),
        lra_no_ex_r_work_size(work.push(node)) == lra_no_ex_r_work_size(work) + lra_no_ex_r_formula_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    if lra_no_ex_r_pending(work.push(node)) {
        assert(is_no_ex_r_spec(*work.push(node)[work.len() as int]));
        assert forall|i: int| 0 <= i < work.len() implies #[trigger] is_no_ex_r_spec(*work[i]) by {
            assert(work[i] == work.push(node)[i]);
            assert(is_no_ex_r_spec(*work.push(node)[i]));
        }
    }
}

/// Check whether f contains zero real quantifiers with an explicit work stack.
pub fn is_no_ex_r(f: &CoreFormula) -> (result: bool)
    ensures
        result == is_no_ex_r_spec(*f),
{
    let mut work: Vec<&CoreFormula> = Vec::new();
    work.push(f);
    proof {
        lemma_lra_no_ex_r_push(Seq::empty(), f);
    }
    while work.len() > 0
        invariant
            lra_no_ex_r_pending(work@) == is_no_ex_r_spec(*f),
        decreases lra_no_ex_r_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_lra_no_ex_r_push(remaining, node);
        }
        match node {
            CoreFormula::ExR(_) => return false,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p) => {
                let p = &**p;
                work.push(p);
                proof {
                    lemma_lra_no_ex_r_push(remaining, p);
                }
            },
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_lra_no_ex_r_push(remaining, q);
                    lemma_lra_no_ex_r_push(remaining.push(q), p);
                }
            },
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {},
        }
    }
    true
}

/// Check constant-coefficient linearity in every real binder.
#[verifier::external_body] /* STAGE3_FILL_EXEC_BODY; Lean: CRV::hasLinearExRTargets */
#[allow(unused_variables)]
pub fn has_linear_ex_r_targets(f: &CoreFormula) -> (result: bool)
    ensures result == has_linear_ex_r_targets_spec(*f),
{
    has_linear_ex_r_targets_impl(f)
}

spec fn lra_tp_real_binder(binders: Seq<bool>, index: int) -> bool {
    0 <= index < binders.len() && binders[binders.len() - 1 - index]
}

spec fn lra_tp_under_mask(f: CoreFormula, binders: Seq<bool>) -> bool
    decreases f,
{
    match f {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } => true,
        CoreFormula::Tp(index) => !lra_tp_real_binder(binders, index as int),
        CoreFormula::Neg(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p) => lra_tp_under_mask(*p, binders),
        CoreFormula::ExAdom(p) => lra_tp_under_mask(*p, binders.push(false)),
        CoreFormula::ExR(p) => lra_tp_under_mask(*p, binders.push(true)),
        CoreFormula::Conj(p, q)
        | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q)
        | CoreFormula::Until(_, p, q) => lra_tp_under_mask(*p, binders) && lra_tp_under_mask(*q, binders),
    }
}

// Relate the shared outermost-first mask to the generated de Bruijn predicate.
proof fn lemma_lra_tp_mask(f: CoreFormula, binders: Seq<bool>, is_real: spec_fn(int) -> bool)
    requires
        forall|v: int| #[trigger] lra_tp_real_binder(binders, v) == is_real(v),
    ensures
        lra_tp_under_mask(f, binders) == lra_no_bound_real_tp(lra_formula_view(f), is_real),
    decreases f,
{
    match f {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } => {},
        CoreFormula::Tp(v) => {
            assert(lra_tp_real_binder(binders, v as int) == is_real(v as int));
        },
        CoreFormula::Neg(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p) => lemma_lra_tp_mask(*p, binders, is_real),
        CoreFormula::ExAdom(p) => {
            let extended = binders.push(false);
            let shifted = |v: int| v > 0 && is_real(v - 1);
            assert forall|v: int| #[trigger] lra_tp_real_binder(extended, v) == shifted(v) by {
                if 0 < v < extended.len() {
                    assert(extended[extended.len() - 1 - v] == binders[binders.len() - v]);
                    assert(lra_tp_real_binder(binders, v - 1) == is_real(v - 1));
                }
            };
            lemma_lra_tp_mask(*p, extended, shifted);
        },
        CoreFormula::ExR(p) => {
            let extended = binders.push(true);
            let shifted = |v: int| v == 0 || (v > 0 && is_real(v - 1));
            assert forall|v: int| #[trigger] lra_tp_real_binder(extended, v) == shifted(v) by {
                if 0 < v < extended.len() {
                    assert(extended[extended.len() - 1 - v] == binders[binders.len() - v]);
                    assert(lra_tp_real_binder(binders, v - 1) == is_real(v - 1));
                }
            };
            lemma_lra_tp_mask(*p, extended, shifted);
        },
        CoreFormula::Conj(p, q)
        | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q)
        | CoreFormula::Until(_, p, q) => {
            lemma_lra_tp_mask(*p, binders, is_real);
            lemma_lra_tp_mask(*q, binders, is_real);
        },
    }
}

spec fn lra_tp_pending(work: Seq<(&CoreFormula, usize)>, binders: Seq<bool>) -> bool
    decreases work.len(),
{
    if work.len() == 0 {
        true
    } else {
        lra_tp_under_mask(*work.last().0, binders.take(work.last().1 as int))
            && lra_tp_pending(work.drop_last(), binders)
    }
}

spec fn lra_tp_work_size(work: Seq<(&CoreFormula, usize)>) -> nat
    decreases work.len(),
{
    if work.len() == 0 {
        0
    } else {
        lra_no_ex_r_formula_size(*work.last().0) + lra_tp_work_size(work.drop_last())
    }
}

proof fn lemma_lra_tp_push(
    work: Seq<(&CoreFormula, usize)>, task: (&CoreFormula, usize), binders: Seq<bool>,
)
    ensures
        lra_tp_pending(work.push(task), binders)
            == (lra_tp_under_mask(*task.0, binders.take(task.1 as int)) && lra_tp_pending(work, binders)),
        lra_tp_work_size(work.push(task)) == lra_no_ex_r_formula_size(*task.0) + lra_tp_work_size(work),
{
    assert(work.push(task).drop_last() =~= work);
}

spec fn lra_tp_ordered_depths(work: Seq<(&CoreFormula, usize)>, max_depth: int) -> bool {
    (forall|i: int| 0 <= i < work.len() ==> (#[trigger] work[i]).1 <= max_depth)
        && (forall|i: int, j: int| 0 <= i < j < work.len() ==> (#[trigger] work[i]).1 <= (#[trigger] work[j]).1)
}

proof fn lemma_lra_tp_shared_mask(
    work: Seq<(&CoreFormula, usize)>, before: Seq<bool>, after: Seq<bool>, depth: int,
)
    requires
        0 <= depth <= before.len(),
        depth <= after.len(),
        before.take(depth) == after.take(depth),
        forall|i: int| 0 <= i < work.len() ==> (#[trigger] work[i]).1 <= depth,
    ensures
        lra_tp_pending(work, before) == lra_tp_pending(work, after),
    decreases work.len(),
{
    if work.len() > 0 {
        let d = work.last().1 as int;
        assert(d <= depth);
        assert(before.take(d) =~= after.take(d)) by {
            assert forall|i: int| 0 <= i < d implies before[i] == after[i] by {
                assert(before.take(depth)[i] == before[i]);
                assert(after.take(depth)[i] == after[i]);
                assert(before.take(depth)[i] == after.take(depth)[i]);
            };
        };
        let tail = work.drop_last();
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).1 <= depth by {
            assert(tail[i] == work[i]);
        };
        lemma_lra_tp_shared_mask(tail, before, after, depth);
    }
}

proof fn lemma_lra_tp_ordered_push(
    work: Seq<(&CoreFormula, usize)>, task: (&CoreFormula, usize),
)
    requires
        lra_tp_ordered_depths(work, task.1 as int),
    ensures
        lra_tp_ordered_depths(work.push(task), task.1 as int),
{
    let next = work.push(task);
    assert forall|i: int| 0 <= i < next.len() implies (#[trigger] next[i]).1 <= task.1 by {
        if i < work.len() {
            assert(next[i] == work[i]);
        }
    };
    assert forall|i: int, j: int| 0 <= i < j < next.len() implies
        (#[trigger] next[i]).1 <= (#[trigger] next[j]).1 by {
        assert(next[i] == work[i]);
        if j < work.len() {
            assert(next[j] == work[j]);
        }
    };
}

/// Check that no Tp references a variable bound by a real quantifier.
pub fn has_no_bound_real_lra_tp(f: &CoreFormula) -> (result: bool)
    ensures
        result == has_no_bound_real_lra_tp_spec(*f),
{
    let mut work: Vec<(&CoreFormula, usize)> = Vec::new();
    let mut binders: Vec<bool> = Vec::new();
    work.push((f, 0));
    proof {
        assert(binders@ =~= Seq::<bool>::empty());
        assert(binders@.take(0) =~= binders@);
        let empty_mask = |v: int| false;
        lemma_lra_tp_mask(*f, binders@, empty_mask);
        assert(lra_tp_under_mask(*f, binders@) == has_no_bound_real_lra_tp_spec(*f));
        let empty_work = Seq::<(&CoreFormula, usize)>::empty();
        assert(work@ =~= empty_work.push((f, 0)));
        assert(lra_tp_pending(empty_work, binders@));
        lemma_lra_tp_push(empty_work, (f, 0), binders@);
        lemma_lra_tp_ordered_push(empty_work, (f, 0));
    }
    while work.len() > 0
        invariant
            lra_tp_ordered_depths(work@, binders@.len() as int),
            lra_tp_pending(work@, binders@) == has_no_bound_real_lra_tp_spec(*f),
        decreases lra_tp_work_size(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_mask = binders@;
        let (node, depth) = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(prior_work =~= remaining.push((node, depth)));
            assert(depth <= prior_mask.len());
            assert forall|i: int| 0 <= i < remaining.len() implies (#[trigger] remaining[i]).1 <= depth by {
                assert(remaining[i] == prior_work[i]);
                assert(prior_work[remaining.len() as int] == (node, depth));
            };
            assert forall|i: int, j: int| 0 <= i < j < remaining.len() implies
                (#[trigger] remaining[i]).1 <= (#[trigger] remaining[j]).1 by {
                assert(remaining[i] == prior_work[i]);
                assert(remaining[j] == prior_work[j]);
            };
            lemma_lra_tp_push(remaining, (node, depth), prior_mask);
        }
        // Every still-pending node uses a prefix no longer than this node's.
        binders.truncate(depth);
        let ghost scope = binders@;
        proof {
            assert(scope =~= prior_mask.take(depth as int));
            assert(scope.take(depth as int) =~= scope);
            lemma_lra_tp_shared_mask(remaining, prior_mask, scope, depth as int);
        }
        match node {
            CoreFormula::Tp(index) => {
                if *index < depth && binders[depth - 1 - *index] {
                    return false;
                }
            },
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } => {},
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => {
                let p = &**p;
                work.push((p, depth));
                proof {
                    lemma_lra_tp_push(remaining, (p, depth), scope);
                    lemma_lra_tp_ordered_push(remaining, (p, depth));
                }
            },
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                let p = &**p;
                binders.push(matches!(node, CoreFormula::ExR(_)));
                let child_depth = binders.len();
                work.push((p, child_depth));
                proof {
                    assert(binders@.take(depth as int) =~= scope.take(depth as int));
                    lemma_lra_tp_shared_mask(remaining, scope, binders@, depth as int);
                    assert(binders@.take(child_depth as int) =~= binders@);
                    lemma_lra_tp_push(remaining, (p, child_depth), binders@);
                    lemma_lra_tp_ordered_push(remaining, (p, child_depth));
                }
            },
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                let p = &**p;
                let q = &**q;
                work.push((q, depth));
                work.push((p, depth));
                proof {
                    lemma_lra_tp_push(remaining, (q, depth), scope);
                    lemma_lra_tp_ordered_push(remaining, (q, depth));
                    lemma_lra_tp_push(remaining.push((q, depth)), (p, depth), scope);
                    lemma_lra_tp_ordered_push(remaining.push((q, depth)), (p, depth));
                }
            },
        }
    }
    true
}

/// Bottom-up Philly active-domain RQC collapse for LRA.
#[verifier::external_body] /* STAGE3_FILL_EXEC_BODY; Lean: CRV::rqcCollapseLraPhilly, CRV::rqcCollapseLraPhilly_noExR, CRV::rqcCollapseLraPhilly_sound */
#[allow(unused_variables)]
pub fn rqc_collapse_lra_philly(
    sep_tp: bool,
    f: &CoreFormula,
) -> (result: Result<CoreFormula, LraPhillyRqcError>)
    ensures
        if !has_linear_ex_r_targets_spec(*f) {
            result is Err && result->Err_0 == LraPhillyRqcError::NonLinearExRTarget
        } else if !sep_tp && !has_no_bound_real_lra_tp_spec(*f) {
            result is Err && result->Err_0 == LraPhillyRqcError::BoundRealTpRequiresTimesInDomain
        } else {
            match result {
                Ok(collapsed) => {
                    &&& lra_formula_view(collapsed) == rqc_collapse_lra_philly_spec(sep_tp, *f)
                    &&& is_no_ex_r_spec(collapsed)
                    &&& core_formula_min_env_spec(collapsed) <= core_formula_min_env_spec(*f)
                    &&& (core_formula_all_wf_spec(*f) ==> core_formula_all_wf_spec(collapsed))
                    &&& forall|trace: IndexedTrace, anchor: usize, env: Seq<ExactRat>|
                        #[trigger] lra_collapse_sound_spec(sep_tp, *f, collapsed, trace, anchor, env)
                },
                Err(error) => matches!(error, LraPhillyRqcError::BinderIndexOverflow
                    | LraPhillyRqcError::BinderIndexUnderflow)
                    && !lra_collapse_indices_fit(sep_tp, lra_formula_view(*f)),
            }
        },
{
    check_collapse_inputs(sep_tp, f)?;
    collapse_formula(sep_tp, f)
}

// The runtime records saturated requirements but the Philly compiler checks
// the exact width before converting it to usize, including at the last index.
proof fn lemma_lra_tp_env_limit()
    ensures
        core_formula_min_env_spec(CoreFormula::Tp(usize::MAX)) == usize::MAX,
        core_formula_exact_env_spec(CoreFormula::Tp(usize::MAX)) == (usize::MAX as nat) + 1,
{
}

/// Trace-independent LRA Philly RQC and CTRA compilation.
#[verifier::external_body] /* STAGE3_FILL_EXEC_BODY; Lean: CRV::compileLraPhillyRqc, CRV::compileLraPhillyRqc_sound */
#[allow(unused_variables)]
pub fn compile_lra_philly_rqc(
    sep_tp: bool,
    f: &CoreFormula,
) -> (result: Result<LraPhillyCollapsedPlan, LraPhillyRqcError>)
    ensures
        match lra_philly_input_error_spec(sep_tp, *f) {
            Some(error) => result == Err(error),
            None if core_formula_exact_env_spec(*f) > usize::MAX =>
                result == Err(LraPhillyRqcError::BinderIndexOverflow),
            None => match result {
                Ok(plan) => lra_philly_compiled_spec(sep_tp, *f, plan),
                Err(LraPhillyRqcError::Compile(CompileError::NonAffineProduct)) =>
                    lra_compile_body(rqc_collapse_lra_philly_spec(sep_tp, *f)).is_none(),
                Err(error) => matches!(error, LraPhillyRqcError::BinderIndexOverflow
                    | LraPhillyRqcError::BinderIndexUnderflow)
                    && !lra_collapse_indices_fit(sep_tp, lra_formula_view(*f)),
            },
        },
{
    compile_lra_philly_rqc_impl(sep_tp, f)
}

/// Evaluate the certified plan on the anchor's horizon-local window.
/// When separation is enabled, each event's global index must appear in its snapshot.
#[verifier::external_body] /* STAGE3_FILL_EXEC_BODY; Lean: CRV::evalLraPhillyPlan, CRV::compileLraPhillyRqc_sound */
#[allow(unused_variables)]
pub fn try_eval_lra_philly_plan(
    plan: &LraPhillyCollapsedPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> (result: Result<bool, LraPhillyRqcError>)
    ensures
        result == match lra_philly_eval_error_spec(*plan, *trace, anchor, env@) {
            Some(error) => Err(error),
            None => Ok(eval_lra_philly_plan_spec(*plan, *trace, anchor, env@)),
        },
{
    try_eval_lra_philly_plan_impl(plan, trace, anchor, env)
}

} // verus!

type PhillyResult<T> = Result<T, LraPhillyRqcError>;

#[derive(Clone, Copy)]
enum Unary<'a> {
    Neg,
    Prev(&'a Interval),
    Once(&'a Interval),
    Next(&'a Interval),
    Eventually(&'a Interval),
    ExAdom,
    ExR,
}

impl Unary<'_> {
    fn is_binder(self) -> bool {
        matches!(self, Self::ExAdom | Self::ExR)
    }
}

#[derive(Clone, Copy)]
enum Binary<'a> {
    Conj,
    Disj,
    Since(&'a Interval),
    Until(&'a Interval),
}

enum FormulaBranch<'a, T> {
    Unary(Unary<'a>, T),
    Binary(Binary<'a>, T, T),
}

fn formula_branch(f: &CoreFormula) -> Option<FormulaBranch<'_, &CoreFormula>> {
    use CoreFormula::*;
    Some(match f {
        Atom(_) | Rel { .. } | Tp(_) => return None,
        Neg(p) => FormulaBranch::Unary(Unary::Neg, p),
        Prev(i, p) => FormulaBranch::Unary(Unary::Prev(i), p),
        Once(i, p) => FormulaBranch::Unary(Unary::Once(i), p),
        Next(i, p) => FormulaBranch::Unary(Unary::Next(i), p),
        Eventually(i, p) => FormulaBranch::Unary(Unary::Eventually(i), p),
        ExAdom(p) => FormulaBranch::Unary(Unary::ExAdom, p),
        ExR(p) => FormulaBranch::Unary(Unary::ExR, p),
        Conj(p, q) => FormulaBranch::Binary(Binary::Conj, p, q),
        Disj(p, q) => FormulaBranch::Binary(Binary::Disj, p, q),
        Since(i, p, q) => FormulaBranch::Binary(Binary::Since(i), p, q),
        Until(i, p, q) => FormulaBranch::Binary(Binary::Until(i), p, q),
    })
}

/// Visit left children first and rebuild each branch after its children.
/// A visit that supplies a result skips traversal of the replaced subtree.
fn fold_formula<T>(
    f: &CoreFormula,
    mut visit: impl FnMut(&CoreFormula, usize) -> PhillyResult<Option<T>>,
    mut rebuild: impl FnMut(FormulaBranch<'_, T>) -> PhillyResult<T>,
) -> PhillyResult<T> {
    enum Step<'a> {
        Visit(&'a CoreFormula, usize),
        FinishUnary(Unary<'a>),
        FinishBinary(Binary<'a>),
    }

    let mut work = vec![Step::Visit(f, 0)];
    let mut values = Vec::new();
    while let Some(step) = work.pop() {
        let value = match step {
            Step::Visit(node, depth) => {
                if let Some(value) = visit(node, depth)? {
                    values.push(value);
                    continue;
                }
                match formula_branch(node).expect("visitor must handle formula leaves") {
                    FormulaBranch::Unary(op, body) => {
                        work.push(Step::FinishUnary(op));
                        work.push(Step::Visit(body, depth + usize::from(op.is_binder())));
                    }
                    FormulaBranch::Binary(op, lhs, rhs) => {
                        work.push(Step::FinishBinary(op));
                        work.push(Step::Visit(rhs, depth));
                        work.push(Step::Visit(lhs, depth));
                    }
                }
                continue;
            }
            Step::FinishUnary(op) => rebuild(FormulaBranch::Unary(op, values.pop().unwrap()))?,
            Step::FinishBinary(op) => {
                let rhs = values.pop().unwrap();
                let lhs = values.pop().unwrap();
                rebuild(FormulaBranch::Binary(op, lhs, rhs))?
            }
        };
        values.push(value);
    }
    Ok(values.pop().unwrap())
}

fn rebuild_formula(branch: FormulaBranch<'_, CoreFormula>) -> CoreFormula {
    use CoreFormula::*;
    match branch {
        FormulaBranch::Unary(op, body) => {
            let body = Box::new(body);
            match op {
                Unary::Neg => Neg(body),
                Unary::Prev(i) => Prev(i.clone(), body),
                Unary::Once(i) => Once(i.clone(), body),
                Unary::Next(i) => Next(i.clone(), body),
                Unary::Eventually(i) => Eventually(i.clone(), body),
                Unary::ExAdom => ExAdom(body),
                Unary::ExR => ExR(body),
            }
        }
        FormulaBranch::Binary(op, lhs, rhs) => {
            let lhs = Box::new(lhs);
            let rhs = Box::new(rhs);
            match op {
                Binary::Conj => Conj(lhs, rhs),
                Binary::Disj => Disj(lhs, rhs),
                Binary::Since(i) => Since(i.clone(), lhs, rhs),
                Binary::Until(i) => Until(i.clone(), lhs, rhs),
            }
        }
    }
}

fn check_scoped_formula(
    f: &CoreFormula,
    mut check: impl FnMut(&CoreFormula, &[bool]) -> bool,
) -> bool {
    enum Step<'a> {
        Visit(&'a CoreFormula),
        PopBinder,
    }

    let mut work = vec![Step::Visit(f)];
    // Outermost to innermost. True marks a real binder.
    let mut binders = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::PopBinder => {
                binders.pop();
            }
            Step::Visit(node) => match formula_branch(node) {
                Some(FormulaBranch::Unary(op, body)) => {
                    if op.is_binder() {
                        binders.push(matches!(op, Unary::ExR));
                        work.push(Step::PopBinder);
                    }
                    work.push(Step::Visit(body));
                }
                Some(FormulaBranch::Binary(_, lhs, rhs)) => {
                    work.push(Step::Visit(rhs));
                    work.push(Step::Visit(lhs));
                }
                None => {
                    if !check(node, &binders) {
                        return false;
                    }
                }
            },
        }
    }
    true
}

fn has_linear_ex_r_targets_impl(f: &CoreFormula) -> bool {
    // At the sentinel target (-1), extraction succeeds exactly when the
    // constants are well formed, including in subtrees with no real binder.
    f.all_rats_wf()
        && check_scoped_formula(f, |node, binders| match node {
            CoreFormula::Atom(atom) => {
                binders.iter().rev().enumerate().all(|(target, &is_real)| {
                    !is_real || extract_linear_atom(atom, target).is_some()
                })
            }
            _ => true,
        })
}

#[derive(Clone, Copy)]
enum PolyOp {
    Add,
    Sub,
    Mul,
}

fn fold_poly<T, E>(
    p: &Poly,
    mut leaf: impl FnMut(&Poly) -> Result<T, E>,
    mut rebuild: impl FnMut(PolyOp, T, T) -> Result<T, E>,
) -> Result<T, E> {
    enum Step<'a> {
        Visit(&'a Poly),
        Finish(PolyOp),
    }

    let mut work = vec![Step::Visit(p)];
    let mut values = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(p) => {
                let (op, lhs, rhs) = match p {
                    Poly::Add(lhs, rhs) => (PolyOp::Add, lhs, rhs),
                    Poly::Sub(lhs, rhs) => (PolyOp::Sub, lhs, rhs),
                    Poly::Mul(lhs, rhs) => (PolyOp::Mul, lhs, rhs),
                    Poly::Const(_) | Poly::Var(_) => {
                        values.push(leaf(p)?);
                        continue;
                    }
                };
                work.push(Step::Finish(op));
                work.push(Step::Visit(rhs));
                work.push(Step::Visit(lhs));
            }
            Step::Finish(op) => {
                let rhs = values.pop().unwrap();
                let lhs = values.pop().unwrap();
                values.push(rebuild(op, lhs, rhs)?);
            }
        }
    }
    Ok(values.pop().unwrap())
}

fn extract_linear_poly(p: &Poly, target: usize) -> Option<(ExactRat, Poly)> {
    fold_poly(
        p,
        |leaf| match leaf {
            Poly::Const(q) if !exact_rat_is_wf(q) => Err(()),
            Poly::Var(v) if *v == target => Ok((ExactRat::one(), Poly::Const(ExactRat::zero()))),
            _ => Ok((ExactRat::zero(), leaf.clone())),
        },
        |op, (a, lhs), (b, rhs)| match op {
            PolyOp::Add => Ok((a.add(&b), lhs.add(rhs))),
            PolyOp::Sub => Ok((a.sub(&b), lhs.sub(rhs))),
            PolyOp::Mul if a.is_zero() && b.is_zero() => Ok((a, lhs.mul(rhs))),
            PolyOp::Mul if a.is_zero() => {
                let q = lhs.poly_constant().ok_or(())?;
                Ok((q.mul(&b), Poly::Const(q).mul(rhs)))
            }
            PolyOp::Mul if b.is_zero() => {
                let q = rhs.poly_constant().ok_or(())?;
                Ok((a.mul(&q), lhs.mul(Poly::Const(q))))
            }
            PolyOp::Mul => Err(()),
        },
    )
    .ok()
}

enum LinearAtom {
    Free(ArithAtom),
    Unit(CmpOp, Poly),
}

fn extract_linear_atom(atom: &ArithAtom, target: usize) -> Option<LinearAtom> {
    let (left_slope, lhs) = extract_linear_poly(&atom.lhs, target)?;
    let (right_slope, rhs) = extract_linear_poly(&atom.rhs, target)?;
    let slope = left_slope.sub(&right_slope);
    if slope.is_zero() {
        Some(LinearAtom::Free(ArithAtom::new(atom.op, lhs, rhs)))
    } else {
        let cmp = if slope.lt_rat(&ExactRat::zero()) {
            atom.op.rev()
        } else {
            atom.op
        };
        let inverse = ExactRat::one().div_checked(&slope)?;
        Some(LinearAtom::Unit(
            cmp,
            Poly::Const(inverse).mul(rhs.sub(lhs)),
        ))
    }
}

fn truth_formula(value: bool) -> CoreFormula {
    use Poly::Const;
    let rhs = if value {
        ExactRat::zero()
    } else {
        ExactRat::one()
    };
    CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Const(ExactRat::zero()),
        Const(rhs),
    ))
}

fn equality_guard(target: usize, body: CoreFormula) -> CoreFormula {
    let eq = CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::Var(0), Poly::Var(target)));
    CoreFormula::ExAdom(Box::new(CoreFormula::Conj(Box::new(eq), Box::new(body))))
}

fn lift_index(v: usize, amount: usize) -> PhillyResult<usize> {
    v.checked_add(amount)
        .ok_or(LraPhillyRqcError::BinderIndexOverflow)
}

fn separate_rel(rel: &str, args: &[usize], target: usize) -> PhillyResult<CoreFormula> {
    // Each match advances the target and adds an enclosing guard. Process
    // occurrences backwards, as in separateLraRelGo. The final index of each
    // fresh variable is its occurrence rank from the left.
    let mut guards = Vec::new();
    for &arg in args.iter().rev() {
        if arg == target {
            guards.push(lift_index(target, guards.len() + 1)?);
        }
    }

    let mut rank = 0;
    let mut lifted = Vec::with_capacity(args.len());
    for &arg in args {
        if arg == target {
            lifted.push(rank);
            rank += 1;
        } else {
            lifted.push(lift_index(arg, guards.len())?);
        }
    }

    let mut body = CoreFormula::Rel {
        rel: rel.to_owned(),
        args: lifted,
    };
    while let Some(lifted_target) = guards.pop() {
        body = equality_guard(lifted_target, body);
    }
    Ok(body)
}

fn separate_db(f: &CoreFormula, sep_tp: bool) -> PhillyResult<CoreFormula> {
    fold_formula(
        f,
        |node, target| {
            let separated = match node {
                CoreFormula::Rel { rel, args } => separate_rel(rel, args, target)?,
                CoreFormula::Tp(v) if sep_tp && *v == target => {
                    equality_guard(lift_index(*v, 1)?, CoreFormula::Tp(0))
                }
                CoreFormula::Atom(_) | CoreFormula::Tp(_) => node.clone(),
                _ => return Ok(None),
            };
            Ok(Some(separated))
        },
        |branch| Ok(rebuild_formula(branch)),
    )
}

fn poly_no_target(p: &Poly, target: usize) -> bool {
    let mut work = vec![p];
    while let Some(node) = work.pop() {
        match node {
            Poly::Var(v) if *v == target => return false,
            Poly::Add(lhs, rhs) | Poly::Sub(lhs, rhs) | Poly::Mul(lhs, rhs) => {
                work.push(rhs);
                work.push(lhs);
            }
            Poly::Const(_) | Poly::Var(_) => {}
        }
    }
    true
}

fn lower_index(v: usize) -> PhillyResult<usize> {
    v.checked_sub(1)
        .ok_or(LraPhillyRqcError::BinderIndexUnderflow)
}

fn rename_poly(
    p: &Poly,
    mut rename: impl FnMut(usize) -> PhillyResult<usize>,
) -> PhillyResult<Poly> {
    fold_poly(
        p,
        |leaf| match leaf {
            Poly::Var(v) => Ok(Poly::Var(rename(*v)?)),
            _ => Ok(leaf.clone()),
        },
        |op, lhs, rhs| {
            Ok(match op {
                PolyOp::Add => lhs.add(rhs),
                PolyOp::Sub => lhs.sub(rhs),
                PolyOp::Mul => lhs.mul(rhs),
            })
        },
    )
}

struct Template {
    slots: usize,
    boundary: Poly,
}

fn collect_templates(f: &CoreFormula) -> PhillyResult<Vec<Template>> {
    let mut work = vec![(f, 0)];
    let mut templates = Vec::new();
    while let Some((node, depth)) = work.pop() {
        match formula_branch(node) {
            Some(FormulaBranch::Unary(Unary::ExR, _)) => {}
            Some(FormulaBranch::Unary(Unary::ExAdom, body)) => {
                work.push((body, lift_index(depth, 1)?));
            }
            Some(FormulaBranch::Unary(_, body)) => work.push((body, depth)),
            Some(FormulaBranch::Binary(_, lhs, rhs)) => {
                work.push((rhs, depth));
                work.push((lhs, depth));
            }
            None => {
                if let CoreFormula::Atom(atom) = node
                    && let Some(LinearAtom::Unit(_, bound)) = extract_linear_atom(atom, depth)
                    && poly_no_target(&bound, depth)
                {
                    let boundary = rename_poly(&bound, |v| {
                        if v < depth {
                            Ok(depth - 1 - v)
                        } else {
                            lower_index(v)
                        }
                    })?;
                    templates.push(Template {
                        slots: depth,
                        boundary,
                    });
                }
            }
        }
    }
    Ok(templates)
}

#[derive(Clone, Copy)]
enum VirtualPoint<'a> {
    NegInf,
    Exact(&'a Poly),
    After(&'a Poly),
}

fn project_index(v: usize, slots: usize, depth: usize) -> PhillyResult<usize> {
    if v < depth {
        return Ok(v);
    }
    let projected = (v as u128 + slots as u128)
        .checked_sub(1)
        .ok_or(LraPhillyRqcError::BinderIndexUnderflow)?;
    usize::try_from(projected).map_err(|_| LraPhillyRqcError::BinderIndexOverflow)
}

fn subst_atom(
    atom: &ArithAtom,
    point: VirtualPoint<'_>,
    slots: usize,
    depth: usize,
) -> PhillyResult<CoreFormula> {
    let project = |v| project_index(v, slots, depth);
    let atom = match extract_linear_atom(atom, depth) {
        Some(LinearAtom::Free(a))
            if poly_no_target(&a.lhs, depth) && poly_no_target(&a.rhs, depth) =>
        {
            ArithAtom::new(
                a.op,
                rename_poly(&a.lhs, project)?,
                rename_poly(&a.rhs, project)?,
            )
        }
        Some(LinearAtom::Unit(op, bound)) if poly_no_target(&bound, depth) => match point {
            VirtualPoint::NegInf => return Ok(truth_formula(eval_neg_inf_cmp(op))),
            VirtualPoint::After(_) if op == CmpOp::Eq => return Ok(truth_formula(false)),
            VirtualPoint::After(_) if op == CmpOp::Ne => return Ok(truth_formula(true)),
            VirtualPoint::Exact(t) | VirtualPoint::After(t) => {
                // Project and lift only when these subtrees appear in the result.
                let bound = rename_poly(&bound, project)?;
                let lifted = rename_poly(t, |v| lift_index(v, depth))?;
                match point {
                    VirtualPoint::Exact(_) => ArithAtom::new(op, lifted, bound),
                    _ if matches!(op, CmpOp::Lt | CmpOp::Le) => {
                        ArithAtom::new(CmpOp::Lt, lifted, bound)
                    }
                    _ => ArithAtom::new(CmpOp::Le, bound, lifted),
                }
            }
        },
        _ => return Ok(truth_formula(false)),
    };
    Ok(CoreFormula::Atom(atom))
}

fn subst_virtual_point(
    f: &CoreFormula,
    point: VirtualPoint<'_>,
    slots: usize,
) -> PhillyResult<CoreFormula> {
    fold_formula(
        f,
        |node, depth| {
            let substituted = match node {
                CoreFormula::Atom(atom) => subst_atom(atom, point, slots, depth)?,
                CoreFormula::Rel { args, .. } if args.contains(&depth) => truth_formula(false),
                CoreFormula::Rel { rel, args } => CoreFormula::Rel {
                    rel: rel.clone(),
                    args: args
                        .iter()
                        .map(|&v| project_index(v, slots, depth))
                        .collect::<PhillyResult<_>>()?,
                },
                CoreFormula::Tp(v) if *v == depth => truth_formula(false),
                CoreFormula::Tp(v) => CoreFormula::Tp(project_index(*v, slots, depth)?),
                CoreFormula::ExR(_) => truth_formula(false),
                _ => return Ok(None),
            };
            Ok(Some(substituted))
        },
        |branch| Ok(rebuild_formula(branch)),
    )
}

/// Bind the newest candidate on the work stack, starting with slot zero.
fn bind_active_slots(slots: usize, candidates: &mut Vec<CoreFormula>) {
    let mut body = candidates.pop().unwrap();
    for _ in 0..slots {
        body = CoreFormula::ExAdom(Box::new(body));
    }
    candidates.push(body);
}

fn disjoin(mut candidates: Vec<CoreFormula>) -> CoreFormula {
    let mut result = truth_formula(false);
    while let Some(candidate) = candidates.pop() {
        result = CoreFormula::Disj(Box::new(candidate), Box::new(result));
    }
    result
}

fn eliminate_one_ex_r(f: &CoreFormula, sep_tp: bool) -> PhillyResult<CoreFormula> {
    let body = separate_db(f, sep_tp)?;
    let templates = collect_templates(&body)?;
    let mut candidates = vec![subst_virtual_point(&body, VirtualPoint::NegInf, 0)?];
    for make_point in [VirtualPoint::Exact, VirtualPoint::After] {
        for template in &templates {
            let point = make_point(&template.boundary);
            candidates.push(subst_virtual_point(&body, point, template.slots)?);
            bind_active_slots(template.slots, &mut candidates);
        }
    }
    Ok(disjoin(candidates))
}

fn check_collapse_inputs(sep_tp: bool, f: &CoreFormula) -> PhillyResult<()> {
    if !has_linear_ex_r_targets_impl(f) {
        return Err(LraPhillyRqcError::NonLinearExRTarget);
    }
    if !sep_tp && !has_no_bound_real_lra_tp(f) {
        return Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain);
    }
    Ok(())
}

fn collapse_formula(sep_tp: bool, f: &CoreFormula) -> PhillyResult<CoreFormula> {
    fold_formula(
        f,
        |node, _| {
            Ok(match node {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                    Some(node.clone())
                }
                _ => None,
            })
        },
        |branch| match branch {
            FormulaBranch::Unary(Unary::ExR, body) => eliminate_one_ex_r(&body, sep_tp),
            _ => Ok(rebuild_formula(branch)),
        },
    )
}

fn compile_affine_direct(p: &Poly) -> Result<ConstAffineExpr, CompileError> {
    enum Step<'a> {
        Visit(&'a Poly),
        FinishAdd,
        FinishSub,
        FinishSmul(ExactRat),
    }

    use ConstAffineExpr as Affine;
    let mut work = vec![Step::Visit(p)];
    let mut values = Vec::new();
    while let Some(step) = work.pop() {
        let value = match step {
            Step::Visit(Poly::Const(q)) if exact_rat_is_wf(q) => Affine::Const(q.clone()),
            Step::Visit(Poly::Const(_)) => return Err(CompileError::NonAffineProduct),
            Step::Visit(Poly::Var(v)) => Affine::Var(*v),
            Step::Visit(Poly::Add(lhs, rhs)) => {
                work.push(Step::FinishAdd);
                work.push(Step::Visit(rhs));
                work.push(Step::Visit(lhs));
                continue;
            }
            Step::Visit(Poly::Sub(lhs, rhs)) => {
                work.push(Step::FinishSub);
                work.push(Step::Visit(rhs));
                work.push(Step::Visit(lhs));
                continue;
            }
            Step::Visit(Poly::Mul(lhs, rhs)) => {
                let (factor, expr) = if let Some(q) = lhs.poly_constant() {
                    (q, rhs)
                } else if let Some(q) = rhs.poly_constant() {
                    (q, lhs)
                } else {
                    return Err(CompileError::NonAffineProduct);
                };
                work.push(Step::FinishSmul(factor));
                work.push(Step::Visit(expr));
                continue;
            }
            Step::FinishAdd => {
                let rhs = Box::new(values.pop().unwrap());
                let lhs = Box::new(values.pop().unwrap());
                Affine::Add(lhs, rhs)
            }
            Step::FinishSub => {
                let rhs = Box::new(values.pop().unwrap());
                let lhs = Box::new(values.pop().unwrap());
                Affine::Sub(lhs, rhs)
            }
            Step::FinishSmul(q) => Affine::Smul(q, Box::new(values.pop().unwrap())),
        };
        values.push(value);
    }
    Ok(values.pop().unwrap())
}

fn compile_body_direct(f: &CoreFormula) -> PhillyResult<ExecutableQuery> {
    let query = fold_formula(
        f,
        |node, _| {
            let query = match node {
                CoreFormula::Atom(atom) => QueryPlan::Atom(ConstAffineAtom {
                    op: atom.op,
                    lhs: compile_affine_direct(&atom.lhs)?,
                    rhs: compile_affine_direct(&atom.rhs)?,
                }),
                CoreFormula::Rel { rel, args } => QueryPlan::Rel {
                    rel: rel.clone(),
                    args: args.iter().map(|&v| ConstAffineExpr::Var(v)).collect(),
                },
                CoreFormula::Tp(v) => QueryPlan::Tp(*v),
                CoreFormula::ExR(_) => return Err(CompileError::NonAffineProduct.into()),
                _ => return Ok(None),
            };
            Ok(Some(query))
        },
        |branch| {
            Ok(match branch {
                FormulaBranch::Unary(op, body) => {
                    let body = Box::new(body);
                    match op {
                        Unary::Neg => QueryPlan::Neg(body),
                        Unary::Prev(i) => QueryPlan::Prev(i.clone(), body),
                        Unary::Once(i) => QueryPlan::Once(i.clone(), body),
                        Unary::Next(i) => QueryPlan::Next(i.clone(), body),
                        Unary::Eventually(i) => QueryPlan::Eventually(i.clone(), body),
                        Unary::ExAdom => QueryPlan::Adom(body),
                        Unary::ExR => return Err(CompileError::NonAffineProduct.into()),
                    }
                }
                FormulaBranch::Binary(op, lhs, rhs) => {
                    let lhs = Box::new(lhs);
                    let rhs = Box::new(rhs);
                    match op {
                        Binary::Conj => QueryPlan::Conj(lhs, rhs),
                        Binary::Disj => QueryPlan::Disj(lhs, rhs),
                        Binary::Since(i) => QueryPlan::Since(i.clone(), lhs, rhs),
                        Binary::Until(i) => QueryPlan::Until(i.clone(), lhs, rhs),
                    }
                }
            })
        },
    )?;
    Ok(ExecutableQuery::Affine(query))
}

fn min_env_len_exact(f: &CoreFormula) -> u128 {
    let mut work = vec![(f, 0u128)];
    let mut required = 0;
    while let Some((node, depth)) = work.pop() {
        match formula_branch(node) {
            Some(FormulaBranch::Unary(op, body)) => {
                work.push((body, depth + u128::from(op.is_binder())));
            }
            Some(FormulaBranch::Binary(_, lhs, rhs)) => {
                work.push((rhs, depth));
                work.push((lhs, depth));
            }
            None => {
                let raw = match node {
                    CoreFormula::Atom(atom) => atom.min_env_raw_u128(),
                    CoreFormula::Rel { args, .. } => {
                        args.iter().max().map_or(0, |&v| v as u128 + 1)
                    }
                    CoreFormula::Tp(v) => *v as u128 + 1,
                    _ => unreachable!("formula branch already visited"),
                };
                required = required.max(raw.saturating_sub(depth));
            }
        }
    }
    required
}

fn compile_lra_philly_rqc_impl(
    sep_tp: bool,
    f: &CoreFormula,
) -> PhillyResult<LraPhillyCollapsedPlan> {
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
        return Err(CompileError::MalformedInterval.into());
    }
    if !f.event_guarded_adom() {
        return Err(CompileError::UnguardedAdom.into());
    }
    check_collapse_inputs(sep_tp, f)?;

    let horizon = f.horizon_wf();
    let (Some(past), Some(future)) = (horizon.past, horizon.future) else {
        return Err(CompileError::UnboundedHorizon.into());
    };
    let zero = ExactRat::zero();
    if past.lt_rat(&zero) || future.lt_rat(&zero) {
        return Err(CompileError::MalformedInterval.into());
    }

    let min_env_len = usize::try_from(min_env_len_exact(f))
        .map_err(|_| LraPhillyRqcError::BinderIndexOverflow)?;
    let collapsed = collapse_formula(sep_tp, f)?;
    let body = compile_body_direct(&collapsed)?;
    Ok(LraPhillyCollapsedPlan {
        plan: CTRAPlan { body, past, future },
        sep_tp,
        requires_times_in_data_domain: sep_tp,
        min_env_len,
    })
}

fn event_times_in_snapshots(trace: &IndexedTrace) -> bool {
    trace.snapshots().iter().enumerate().all(|(i, snapshot)| {
        let timepoint = ExactRat::from_i128((trace.base_idx() + i) as i128);
        snapshot.relations().iter().any(|(_, tuples)| {
            tuples
                .iter()
                .flatten()
                .any(|value| value.eq_rat(&timepoint))
        })
    })
}

fn try_eval_lra_philly_plan_impl(
    plan: &LraPhillyCollapsedPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> PhillyResult<bool> {
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(LraPhillyRqcError::MalformedTrace);
    }
    if !env.iter().all(exact_rat_is_wf) {
        return Err(LraPhillyRqcError::MalformedEnv);
    }
    if !plan.is_wf() {
        return Err(LraPhillyRqcError::InvalidPlan);
    }
    if env.len() < plan.min_env_len() {
        return Err(LraPhillyRqcError::MalformedEnv);
    }
    if plan.requires_times_in_data_domain() && !event_times_in_snapshots(trace) {
        return Err(LraPhillyRqcError::TimesNotInDataDomain);
    }

    crate::compiler::try_eval_plan(&plan.plan, trace, anchor, env).map_err(|err| match err {
        NraEvalError::MalformedTrace => LraPhillyRqcError::MalformedTrace,
        NraEvalError::MalformedEnv => LraPhillyRqcError::MalformedEnv,
        NraEvalError::InvalidPlan => LraPhillyRqcError::InvalidPlan,
        NraEvalError::Compile(err) => LraPhillyRqcError::Compile(err),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interval::RightBound;
    use crate::trace::Snapshot;

    fn rat(n: i64) -> ExactRat {
        ExactRat::from_i64(n)
    }

    fn constant(n: i64) -> Poly {
        Poly::Const(rat(n))
    }

    fn atom(op: CmpOp, lhs: Poly, rhs: Poly) -> CoreFormula {
        CoreFormula::Atom(ArithAtom::new(op, lhs, rhs))
    }

    fn relation(rel: &str, args: Vec<usize>) -> CoreFormula {
        CoreFormula::Rel {
            rel: rel.to_owned(),
            args,
        }
    }

    fn ex_r(body: CoreFormula) -> CoreFormula {
        CoreFormula::ExR(Box::new(body))
    }

    fn adom(body: CoreFormula) -> CoreFormula {
        CoreFormula::ExAdom(Box::new(body))
    }

    fn conj(lhs: CoreFormula, rhs: CoreFormula) -> CoreFormula {
        CoreFormula::Conj(Box::new(lhs), Box::new(rhs))
    }

    fn trace_with_timepoints(timepoints: [i64; 3]) -> IndexedTrace {
        let snapshots = timepoints
            .into_iter()
            .enumerate()
            .map(|(i, timepoint)| {
                let mut snapshot = Snapshot::new();
                snapshot.insert("T", vec![vec![rat(timepoint)]]);
                if i == 1 {
                    snapshot.insert("Gate", vec![vec![rat(4)]]);
                    snapshot.insert("R", vec![vec![rat(11), rat(7), rat(4), rat(11)]]);
                }
                snapshot
            })
            .collect();

        IndexedTrace::from_parts(vec![rat(0), rat(1), rat(2)], snapshots, 10).unwrap()
    }

    #[test]
    fn checks_quantifiers_linearity_and_timepoint_scope() {
        let nonlinear = atom(CmpOp::Eq, Poly::Var(1).mul(Poly::Var(0)), constant(0));
        assert!(is_no_ex_r(&nonlinear));
        assert!(has_linear_ex_r_targets(&nonlinear));
        let bound_nonlinear = ex_r(adom(nonlinear));
        assert!(!is_no_ex_r(&bound_nonlinear));
        assert!(!has_linear_ex_r_targets(&bound_nonlinear));

        let cancelled = ex_r(atom(CmpOp::Eq, constant(0).mul(Poly::Var(0)), constant(0)));
        assert!(has_linear_ex_r_targets(&cancelled));
        let malformed = atom(
            CmpOp::Eq,
            Poly::Const(ExactRat::Small { num: 1, den: 0 }),
            constant(0),
        );
        assert!(!has_linear_ex_r_targets(&malformed));
        assert!(!has_linear_ex_r_targets(&ex_r(malformed)));

        assert!(!has_no_bound_real_lra_tp(&ex_r(adom(CoreFormula::Tp(1)))));
        assert!(has_no_bound_real_lra_tp(&ex_r(adom(CoreFormula::Tp(0)))));
        assert!(has_no_bound_real_lra_tp(&conj(
            ex_r(CoreFormula::Tp(1)),
            CoreFormula::Tp(0)
        )));
        assert!(!has_no_bound_real_lra_tp(&adom(ex_r(CoreFormula::Tp(0)))));
    }

    #[test]
    fn preserves_separation_and_virtual_substitution_structure() {
        let separated = separate_rel("R", &[0, 3, 0], 0).unwrap();
        let expected = equality_guard(1, equality_guard(2, relation("R", vec![0, 5, 1])));
        assert_eq!(separated, expected);

        let source = ex_r(atom(CmpOp::Eq, Poly::Var(0), constant(1)));
        let boundary = constant(1).mul(constant(1).sub(constant(0)));
        let exact = atom(CmpOp::Eq, boundary.clone(), boundary);
        let false_formula = truth_formula(false);
        let expected = CoreFormula::Disj(
            Box::new(false_formula.clone()),
            Box::new(CoreFormula::Disj(
                Box::new(exact),
                Box::new(CoreFormula::Disj(
                    Box::new(false_formula.clone()),
                    Box::new(false_formula),
                )),
            )),
        );
        assert_eq!(rqc_collapse_lra_philly(false, &source), Ok(expected));
    }

    #[test]
    fn compiles_direct_affine_shape_without_folding() {
        let source = CoreFormula::Neg(Box::new(adom(conj(
            relation("R", vec![0]),
            atom(
                CmpOp::Eq,
                constant(0).add(constant(1).mul(Poly::Var(0))),
                constant(2).mul(constant(3)),
            ),
        ))));
        let plan = compile_lra_philly_rqc(false, &source).unwrap();
        use ConstAffineExpr::{Add, Const, Smul, Var};
        let expected = QueryPlan::Neg(Box::new(QueryPlan::Adom(Box::new(QueryPlan::Conj(
            Box::new(QueryPlan::Rel {
                rel: "R".into(),
                args: vec![Var(0)],
            }),
            Box::new(QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: Add(
                    Box::new(Const(rat(0))),
                    Box::new(Smul(rat(1), Box::new(Var(0)))),
                ),
                rhs: Smul(rat(2), Box::new(Const(rat(3)))),
            })),
        )))));
        assert_eq!(plan.body(), &ExecutableQuery::Affine(expected));

        let product = atom(CmpOp::Eq, Poly::Var(0).mul(Poly::Var(1)), constant(0));
        assert_eq!(
            compile_lra_philly_rqc(false, &product),
            Err(LraPhillyRqcError::Compile(CompileError::NonAffineProduct)),
        );
    }

    fn temporal_with_binders(tp_var: usize) -> CoreFormula {
        let within_one = Interval::closed(rat(0), rat(1));
        let one = Interval::closed_point(rat(1));
        let past = CoreFormula::Since(
            within_one.clone(),
            Box::new(truth_formula(true)),
            Box::new(CoreFormula::Once(
                within_one.clone(),
                Box::new(relation("R", vec![1, 0, 2, 1])),
            )),
        );
        let future = CoreFormula::Until(
            within_one.clone(),
            Box::new(truth_formula(true)),
            Box::new(CoreFormula::Eventually(
                within_one,
                Box::new(CoreFormula::Next(
                    one.clone(),
                    Box::new(truth_formula(true)),
                )),
            )),
        );
        let prev = CoreFormula::Prev(one, Box::new(truth_formula(true)));
        let math = atom(CmpOp::Gt, Poly::Var(1), Poly::Var(0));
        adom(conj(
            relation("Gate", vec![0]),
            ex_r(adom(conj(
                past,
                conj(future, conj(prev, conj(CoreFormula::Tp(tp_var), math))),
            ))),
        ))
    }

    #[test]
    fn collapses_compiles_and_evaluates_nested_temporal_queries() {
        let trace = trace_with_timepoints([10, 11, 12]);

        let bound_tp = temporal_with_binders(1);
        assert_eq!(
            rqc_collapse_lra_philly(false, &bound_tp),
            Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain),
        );
        assert_eq!(
            compile_lra_philly_rqc(false, &bound_tp),
            Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain),
        );

        let free_tp = temporal_with_binders(3);
        for (sep_tp, source, env) in [(false, &free_tp, vec![rat(11)]), (true, &bound_tp, vec![])] {
            let collapsed = rqc_collapse_lra_philly(sep_tp, source).unwrap();
            assert!(is_no_ex_r(&collapsed));
            let plan = compile_lra_philly_rqc(sep_tp, source).unwrap();
            assert_eq!(plan.body(), &compile_body_direct(&collapsed).unwrap());
            assert!(plan.is_wf());
            assert_eq!(plan.past(), &rat(2));
            assert_eq!(plan.future(), &rat(3));
            assert_eq!(plan.sep_tp(), sep_tp);
            assert_eq!(plan.requires_times_in_data_domain(), sep_tp);
            assert_eq!(plan.min_env_len(), env.len());
            assert_eq!(try_eval_lra_philly_plan(&plan, &trace, 1, &env), Ok(true));
            assert_eq!(try_eval_lra_philly_plan(&plan, &trace, 0, &env), Ok(false));
        }
    }

    #[test]
    fn evaluates_open_cells_and_nested_real_quantifiers() {
        let trace = trace_with_timepoints([10, 11, 12]);
        let x = Poly::Var(0);
        let open_cell = ex_r(conj(
            atom(CmpOp::Lt, constant(1).sub(x.clone()), constant(0)),
            atom(CmpOp::Lt, x, constant(2)),
        ));
        let nested = ex_r(ex_r(atom(
            CmpOp::Eq,
            Poly::Var(1),
            Poly::Var(0).add(constant(1)),
        )));
        for source in [open_cell, nested] {
            let plan = compile_lra_philly_rqc(false, &source).unwrap();
            assert_eq!(try_eval_lra_philly_plan(&plan, &trace, 0, &[]), Ok(true));
        }
    }

    #[test]
    fn checks_compile_error_precedence() {
        use LraPhillyRqcError::*;
        let nonlinear = ex_r(atom(CmpOp::Eq, Poly::Var(0).mul(Poly::Var(1)), constant(0)));
        let unguarded = adom(nonlinear.clone());
        let malformed = atom(
            CmpOp::Eq,
            Poly::Const(ExactRat::Small { num: 1, den: 0 }),
            constant(0),
        );
        assert_eq!(
            compile_lra_philly_rqc(false, &conj(unguarded.clone(), malformed)),
            Err(Compile(CompileError::MalformedInterval)),
        );
        assert_eq!(
            compile_lra_philly_rqc(false, &unguarded),
            Err(Compile(CompileError::UnguardedAdom))
        );

        let bound_tp = ex_r(CoreFormula::Tp(0));
        let unbounded = CoreFormula::Once(
            Interval {
                left: rat(0),
                right: RightBound::Infinite,
                left_open: false,
                right_open: false,
            },
            Box::new(bound_tp),
        );
        assert_eq!(
            compile_lra_philly_rqc(false, &conj(nonlinear, unbounded.clone())),
            Err(NonLinearExRTarget),
        );
        assert_eq!(
            compile_lra_philly_rqc(false, &unbounded),
            Err(BoundRealTpRequiresTimesInDomain)
        );
        assert_eq!(
            compile_lra_philly_rqc(true, &unbounded),
            Err(Compile(CompileError::UnboundedHorizon))
        );
    }

    #[test]
    fn checks_eval_error_precedence_and_per_snapshot_membership() {
        use LraPhillyRqcError::*;
        let union_only = trace_with_timepoints([11, 10, 12]);
        assert!(
            [10, 11, 12]
                .into_iter()
                .all(|i| union_only.active_domain_values().contains(&rat(i)))
        );
        let source = ex_r(conj(
            CoreFormula::Tp(0),
            atom(CmpOp::Ge, Poly::Var(1), constant(0)),
        ));
        let mut plan = compile_lra_philly_rqc(true, &source).unwrap();
        assert_eq!(
            try_eval_lra_philly_plan(&plan, &union_only, 0, &[rat(1)]),
            Err(TimesNotInDataDomain)
        );
        assert_eq!(
            try_eval_lra_philly_plan(&plan, &union_only, 0, &[]),
            Err(MalformedEnv)
        );

        plan.requires_times_in_data_domain = false;
        assert_eq!(
            try_eval_lra_philly_plan(&plan, &union_only, 0, &[]),
            Err(InvalidPlan)
        );
        let bad_env = [ExactRat::Small { num: 1, den: 0 }];
        assert_eq!(
            try_eval_lra_philly_plan(&plan, &union_only, 0, &bad_env),
            Err(MalformedEnv)
        );
        assert_eq!(
            try_eval_lra_philly_plan(&plan, &union_only, 3, &bad_env),
            Err(MalformedTrace)
        );
    }

    #[test]
    fn distinguishes_projected_indices_from_source_environment_size() {
        use LraPhillyRqcError::*;
        assert_eq!(project_index(usize::MAX, 0, 0), Ok(usize::MAX - 1));
        assert_eq!(project_index(usize::MAX, 1, 0), Ok(usize::MAX));
        assert_eq!(project_index(usize::MAX, 2, 0), Err(BinderIndexOverflow));
        assert_eq!(project_index(0, 0, 0), Err(BinderIndexUnderflow));

        let source = ex_r(CoreFormula::Tp(usize::MAX));
        let plan = compile_lra_philly_rqc(false, &source).unwrap();
        assert_eq!(plan.min_env_len(), usize::MAX);
        assert_eq!(
            rqc_collapse_lra_philly(false, &source),
            Ok(CoreFormula::Disj(
                Box::new(CoreFormula::Tp(usize::MAX - 1)),
                Box::new(truth_formula(false))
            )),
        );
        assert_eq!(
            compile_lra_philly_rqc(false, &CoreFormula::Tp(usize::MAX)),
            Err(BinderIndexOverflow)
        );
        let needs_lift = ex_r(relation("R", vec![0, usize::MAX]));
        assert_eq!(
            rqc_collapse_lra_philly(false, &needs_lift),
            Err(BinderIndexOverflow)
        );
    }

    #[test]
    fn bound_real_tp_tracks_deep_binders_and_restores_sibling_scope() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                const DEPTH: usize = 16_384;
                let nested = |index| {
                    let mut f = CoreFormula::Tp(index);
                    for i in 0..DEPTH {
                        f = if i % 2 == 0 { adom(f) } else { ex_r(f) };
                    }
                    f
                };
                assert!(has_no_bound_real_lra_tp(&nested(0)));
                assert!(!has_no_bound_real_lra_tp(&nested(DEPTH - 1)));
                let free = conj(nested(DEPTH), CoreFormula::Tp(DEPTH - 1));
                assert!(has_no_bound_real_lra_tp(&free));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn deep_formulas_and_polynomials_fit_a_two_mib_stack() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut polynomial = Poly::Var(0);
                for _ in 0..8192 {
                    polynomial = polynomial.add(constant(0));
                }
                let mut body = atom(CmpOp::Lt, polynomial, constant(1));
                for _ in 0..8192 {
                    body = CoreFormula::Neg(Box::new(conj(truth_formula(true), body)));
                }

                let source = ex_r(body);
                assert!(!is_no_ex_r(&source));
                assert!(has_linear_ex_r_targets(&source));
                assert!(has_no_bound_real_lra_tp(&source));
                let collapsed = rqc_collapse_lra_philly(false, &source).unwrap();
                assert!(is_no_ex_r(&collapsed));
                assert!(compile_lra_philly_rqc(false, &source).unwrap().is_wf());
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
