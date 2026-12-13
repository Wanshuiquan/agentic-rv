//! Active-domain Restricted Quantifier Collapse (RQC) and bounded-horizon
//! compilation for two-sided LRA Extended MFOLTL (`CrvBlock3/RqcLRA.lean`).
//!
//! Verus specifications follow the Lean definitions. Collapse and compilation
//! use heap work stacks, and evaluation delegates to the horizon-local evaluator.

use std::fmt;
use vstd::prelude::*;

use crate::compiler::{CTRAPlan, CompileError, ExecutableQuery};
use crate::compiler::{
    ConstAffineAtom, ConstAffineExpr, NraEvalError, ParametricMatrix, QueryPlan, lra_query_is_wf,
};
#[cfg(verus_keep_ghost)]
use crate::compiler::{
    LraEvalTree, lra_affine_eval_tree, lra_eval_tree_need, lra_matrix_need, lra_need_max, lra_needs_max,
    lra_poly_need, lra_query_eval_tree, lra_var_need, core_formula_exact_env_spec, core_formula_min_env_spec, env_rat_wf, eval_lra_spec, eval_plan_spec, lra_query_min_env_spec,
};
use crate::formula::{ArithAtom, CoreFormula, Poly};
use crate::interval::Interval;
#[cfg(verus_keep_ghost)]
use crate::interval::RightBound;
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_eq, rat_le, rat_lt, rat_mul, rat_sub, rat_wf};
use crate::rqc::CmpOp;
use crate::trace::{IndexedTrace, Snapshot, exact_rat_is_wf};
#[cfg(verus_keep_ghost)]
use crate::trace::{snapshot_contains_rat, snapshot_wf_spec, trace_active_domain_contains};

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
        lra_philly_plan_is_wf(self)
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

proof fn lemma_lra_extract_poly_wf(p: LraPoly, target: int)
    ensures match lra_extract_linear_poly(p,target) {
        Some((_,q)) => lra_poly_wf(q),
        None => true,
    },
    decreases p,
{
    reveal_with_fuel(lra_poly_wf,3);
    match p {
        LraPoly::Add(l,r) => {
            lemma_lra_extract_poly_wf(*l,target);
            lemma_lra_extract_poly_wf(*r,target);
        },
        LraPoly::Sub(l,r) => {
            lemma_lra_extract_poly_wf(*l,target);
            lemma_lra_extract_poly_wf(*r,target);
        },
        LraPoly::Mul(l,r) => {
            lemma_lra_extract_poly_wf(*l,target);
            lemma_lra_extract_poly_wf(*r,target);
        },
        _ => {},
    }
}

proof fn lemma_lra_extract_atom_wf(op: CmpOp, l: LraPoly, r: LraPoly, target: int)
    ensures match lra_extract_linear_atom(op,l,r,target) {
        Some(LraLinearAtom::Free(_,a,b)) => lra_poly_wf(a) && lra_poly_wf(b),
        Some(LraLinearAtom::Unit(_,b)) => lra_poly_wf(b),
        None => true,
    },
{
    lemma_lra_extract_poly_wf(l,target);
    lemma_lra_extract_poly_wf(r,target);
    reveal_with_fuel(lra_poly_wf,3);
}

proof fn lemma_lra_rename_poly_wf(poly: LraPoly, rename: spec_fn(int) -> int)
    requires lra_poly_wf(poly),
    ensures lra_poly_wf(lra_rename_poly(poly,rename)),
    decreases poly,
{
    match poly {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_rename_poly_wf(*l,rename);
            lemma_lra_rename_poly_wf(*r,rename);
        },
        _ => {},
    }
}

proof fn lemma_lra_rel_separate_wf(rel: Seq<char>, args: Seq<int>, target: int, n: nat)
    ensures lra_formula_wf(lra_separate_rel(rel,args,target,n)),
    decreases n,
{
    if n > 0 {
        let i = n-1;
        if i >= args.len() || args[i] != target {
            lemma_lra_rel_separate_wf(rel,args,target,i as nat);
        } else {
            let lifted = Seq::new(args.len(),|j: int| if j==i {0} else {args[j]+1});
            lemma_lra_rel_separate_wf(rel,lifted,lra_lift_target(target),i as nat);
            reveal_with_fuel(lra_formula_wf,4);
        }
    }
}

proof fn lemma_lra_separate_wf(f: LraFormula, target: int, sep_tp: bool)
    requires lra_formula_wf(f),
    ensures lra_formula_wf(lra_separate_db(f,target,sep_tp)),
    decreases f,
{
    match f {
        LraFormula::Rel(rel,args) => lemma_lra_rel_separate_wf(rel,args,target,args.len()),
        LraFormula::Tp(_) => { reveal_with_fuel(lra_formula_wf,4); },
        LraFormula::Unary(op,p) => {
            let d = if op is ExAdom || op is ExR { lra_lift_target(target) } else { target };
            lemma_lra_separate_wf(*p,d,sep_tp);
            match op { LraUnary::Neg | LraUnary::Prev(_) | LraUnary::Next(_) | LraUnary::Once(_)
                | LraUnary::Eventually(_) | LraUnary::ExAdom | LraUnary::ExR => {} }
        },
        LraFormula::Binary(op,p,q) => {
            lemma_lra_separate_wf(*p,target,sep_tp);
            lemma_lra_separate_wf(*q,target,sep_tp);
            match op { LraBinary::Conj | LraBinary::Disj | LraBinary::Since(_) | LraBinary::Until(_) => {} }
        },
        _ => {},
    }
}

proof fn lemma_lra_templates_wf(f: LraFormula, depth: nat)
    ensures forall|i: int| 0<=i<lra_collect_templates(f,depth).len() ==>
        lra_poly_wf(#[trigger] lra_collect_templates(f,depth)[i].boundary),
    decreases f,
{
    let templates = lra_collect_templates(f,depth);
    match f {
        LraFormula::Atom(op,l,r) => {
            lemma_lra_extract_atom_wf(op,l,r,depth as int);
            if let Some(LraLinearAtom::Unit(_,b)) = lra_extract_linear_atom(op,l,r,depth as int) {
                lemma_lra_rename_poly_wf(b,|v: int| if v<depth { depth-1-v } else { v-1 });
            }
        },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                lemma_lra_templates_wf(*p,if op is ExAdom { depth+1 } else { depth });
            }
        },
        LraFormula::Binary(op,p,q) => {
            lemma_lra_templates_wf(*p,depth);
            lemma_lra_templates_wf(*q,depth);
            let left = lra_collect_templates(*p,depth);
            let right = lra_collect_templates(*q,depth);
            assert(templates==left+right);
            assert forall|i: int| 0<=i<templates.len() implies lra_poly_wf(#[trigger] templates[i].boundary) by {
                if i < left.len() { assert(templates[i]==left[i]); }
                else { assert(templates[i]==right[i-left.len()]); }
            }
        },
        _ => {},
    }
}

spec fn lra_point_wf(point: LraVirtualPoint) -> bool {
    match point {
        LraVirtualPoint::NegInf => true,
        LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => lra_poly_wf(p),
    }
}

proof fn lemma_lra_substitution_wf(f: LraFormula, point: LraVirtualPoint, slots: nat, depth: int)
    requires lra_formula_wf(f), lra_point_wf(point),
    ensures lra_formula_wf(lra_subst_virtual_point(f,point,slots,depth)),
    decreases f,
{
    match f {
        LraFormula::Atom(op,l,r) => {
            let project = |v: int| if v<depth {v} else {v+slots-1};
            match lra_extract_linear_atom(op,l,r,depth) {
                Some(LraLinearAtom::Free(_,a,b)) => {
                    lemma_lra_extract_atom_wf(op,l,r,depth);
                    lemma_lra_rename_poly_wf(a,project);
                    lemma_lra_rename_poly_wf(b,project);
                },
                Some(LraLinearAtom::Unit(cmp,b)) => {
                    lemma_lra_extract_atom_wf(op,l,r,depth);
                    lemma_lra_rename_poly_wf(b,project);
                    if let LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) = point {
                        lemma_lra_rename_poly_wf(p,|v: int| v+depth);
                    }
                    match cmp { CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {} }
                },
                _ => {},
            }
        },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                lemma_lra_substitution_wf(*p,point,slots,if op is ExAdom { depth+1 } else { depth });
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_substitution_wf(*p,point,slots,depth);
            lemma_lra_substitution_wf(*q,point,slots,depth);
        },
        _ => {},
    }
}

proof fn lemma_lra_bind_slots_wf(slots: nat, f: LraFormula)
    requires lra_formula_wf(f),
    ensures lra_formula_wf(lra_bind_active_slots(slots,f)),
    decreases slots,
{
    if slots>0 {
        lemma_lra_bind_slots_wf((slots-1) as nat,lra_ex_adom(f));
    }
}

proof fn lemma_lra_disjoin_wf(fs: Seq<LraFormula>)
    requires forall|i: int| 0<=i<fs.len() ==> #[trigger] lra_formula_wf(fs[i]),
    ensures lra_formula_wf(lra_disjoin(fs)),
    decreases fs.len(),
{
    if fs.len()>0 {
        let tail = fs.drop_first();
        assert forall|i: int| 0<=i<tail.len() implies #[trigger] lra_formula_wf(tail[i]) by {
            assert(tail[i]==fs[i+1]);
        }
        assert(lra_formula_wf(fs[0]));
        lemma_lra_disjoin_wf(tail);
    } else {
        reveal_with_fuel(lra_poly_wf,2);
    }
}

proof fn lemma_lra_elimination_wf(sep_tp: bool, f: LraFormula)
    requires lra_formula_wf(f),
    ensures lra_formula_wf(lra_elim_one_ex_r(sep_tp,f)),
{
    lemma_lra_separate_wf(f,0,sep_tp);
    let b = lra_separate_db(f,0,sep_tp);
    let ts = lra_collect_templates(b,0);
    lemma_lra_templates_wf(b,0);
    let nf = lra_subst_virtual_point(b,LraVirtualPoint::NegInf,0,0);
    lemma_lra_substitution_wf(b,LraVirtualPoint::NegInf,0,0);
    let exact = Seq::new(ts.len(), |i: int| lra_template_candidate(b,ts[i],false));
    let after = Seq::new(ts.len(), |i: int| lra_template_candidate(b,ts[i],true));
    let cs = seq![nf]+exact+after;
    assert forall|i: int| 0<=i<cs.len() implies #[trigger] lra_formula_wf(cs[i]) by {
        if i==0 { assert(cs[i]==nf); } else {
            let late = i>ts.len();
            let j = if late {i-1-ts.len()} else {i-1};
            let t = ts[j];
            let point = if late {LraVirtualPoint::After(t.boundary)} else {LraVirtualPoint::Exact(t.boundary)};
            lemma_lra_substitution_wf(b,point,t.slots,0);
            let sub = lra_subst_virtual_point(b,point,t.slots,0);
            lemma_lra_bind_slots_wf(t.slots,sub);
            assert(cs[i]==lra_bind_active_slots(t.slots,sub));
        }
    }
    lemma_lra_disjoin_wf(cs);
}

proof fn lemma_lra_collapse_wf(sep_tp: bool, f: LraFormula)
    requires lra_formula_wf(f),
    ensures lra_formula_wf(lra_collapse_formula(sep_tp,f)),
    decreases f,
{
    match f {
        LraFormula::Unary(op,p) => {
            lemma_lra_collapse_wf(sep_tp,*p);
            if op is ExR { lemma_lra_elimination_wf(sep_tp,lra_collapse_formula(sep_tp,*p)); }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_collapse_wf(sep_tp,*p);
            lemma_lra_collapse_wf(sep_tp,*q);
        },
        _ => {},
    }
}

spec fn lra_poly_scoped(p: LraPoly, end: int) -> bool
    decreases p,
{
    match p {
        LraPoly::Var(v) => 0<=v<end,
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) =>
            lra_poly_scoped(*l,end) && lra_poly_scoped(*r,end),
        _ => true,
    }
}

spec fn lra_formula_scoped(f: LraFormula, end: int) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_,l,r) => lra_poly_scoped(l,end) && lra_poly_scoped(r,end),
        LraFormula::Tp(v) => 0<=v<end,
        LraFormula::Rel(_,args) => forall|i: int| 0<=i<args.len() ==> 0<=#[trigger] args[i]<end,
        LraFormula::Unary(op,p) =>
            lra_formula_scoped(*p,if op is ExAdom || op is ExR {end+1} else {end}),
        LraFormula::Binary(_,p,q) => lra_formula_scoped(*p,end) && lra_formula_scoped(*q,end),
    }
}

proof fn lemma_lra_extract_poly_scoped(p: LraPoly, target: int, end: int)
    requires lra_poly_scoped(p,end),
    ensures match lra_extract_linear_poly(p,target) {
        Some((_,q)) => lra_poly_scoped(q,end) && lra_poly_no_target(q,target),
        None => true,
    },
    decreases p,
{
    reveal_with_fuel(lra_poly_scoped,3);
    reveal_with_fuel(lra_poly_no_target,3);
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_extract_poly_scoped(*l,target,end);
            lemma_lra_extract_poly_scoped(*r,target,end);
        },
        _ => {},
    }
}

proof fn lemma_lra_extract_atom_scoped(op: CmpOp, l: LraPoly, r: LraPoly, target: int, end: int)
    requires lra_poly_scoped(l,end), lra_poly_scoped(r,end),
    ensures match lra_extract_linear_atom(op,l,r,target) {
        Some(LraLinearAtom::Free(_,a,b)) =>
            lra_poly_scoped(a,end) && lra_poly_scoped(b,end)
            && lra_poly_no_target(a,target) && lra_poly_no_target(b,target),
        Some(LraLinearAtom::Unit(_,b)) => lra_poly_scoped(b,end) && lra_poly_no_target(b,target),
        None => true,
    },
{
    lemma_lra_extract_poly_scoped(l,target,end);
    lemma_lra_extract_poly_scoped(r,target,end);
    reveal_with_fuel(lra_poly_scoped,3);
    reveal_with_fuel(lra_poly_no_target,3);
}

proof fn lemma_lra_rename_poly_scoped(p: LraPoly, rename: spec_fn(int) -> int, target: int, before: int, after: int)
    requires lra_poly_scoped(p,before), lra_poly_no_target(p,target),
        forall|v: int| 0<=v<before && v!=target ==> 0<=#[trigger] rename(v)<after,
    ensures lra_poly_scoped(lra_rename_poly(p,rename),after),
    decreases p,
{
    match p {
        LraPoly::Var(v) => { assert(0<=rename(v)<after); },
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_rename_poly_scoped(*l,rename,target,before,after);
            lemma_lra_rename_poly_scoped(*r,rename,target,before,after);
        },
        _ => {},
    }
}

proof fn lemma_lra_lift_poly_scoped(p: LraPoly, shift: int, before: int)
    requires lra_poly_scoped(p,before), shift>=0,
    ensures lra_poly_scoped(lra_rename_poly(p,|v: int| v+shift),before+shift),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_lift_poly_scoped(*l,shift,before);
            lemma_lra_lift_poly_scoped(*r,shift,before);
        },
        _ => {},
    }
}

proof fn lemma_lra_rel_separate_scoped(rel: Seq<char>, args: Seq<int>, target: int, n: nat, end: int)
    requires 0<=target<end, forall|i: int| 0<=i<args.len() ==> 0<=#[trigger] args[i]<end,
    ensures lra_formula_scoped(lra_separate_rel(rel,args,target,n),end),
    decreases n,
{
    if n > 0 {
        let i = n-1;
        if i >= args.len() || args[i] != target {
            lemma_lra_rel_separate_scoped(rel,args,target,i as nat,end);
        } else {
            let lifted = Seq::new(args.len(),|j: int| if j==i {0} else {args[j]+1});
            assert forall|j: int| 0<=j<lifted.len() implies 0<=#[trigger] lifted[j]<end+1 by {
                assert(lifted[j]==if j==i {0} else {args[j]+1});
            }
            lemma_lra_rel_separate_scoped(rel,lifted,target+1,i as nat,end+1);
            reveal_with_fuel(lra_formula_scoped,4);
        }
    }
}

proof fn lemma_lra_separate_scoped(f: LraFormula, target: int, end: int, sep_tp: bool)
    requires 0<=target<end, lra_formula_scoped(f,end),
    ensures lra_formula_scoped(lra_separate_db(f,target,sep_tp),end),
    decreases f,
{
    match f {
        LraFormula::Rel(rel,args) => lemma_lra_rel_separate_scoped(rel,args,target,args.len(),end),
        LraFormula::Tp(_) => { reveal_with_fuel(lra_formula_scoped,4); },
        LraFormula::Unary(op,p) => {
            let b = if op is ExAdom || op is ExR {1int} else {0int};
            lemma_lra_separate_scoped(*p,target+b,end+b,sep_tp);
            match op { LraUnary::Neg | LraUnary::Prev(_) | LraUnary::Next(_) | LraUnary::Once(_)
                | LraUnary::Eventually(_) | LraUnary::ExAdom | LraUnary::ExR => {} }
        },
        LraFormula::Binary(op,p,q) => {
            lemma_lra_separate_scoped(*p,target,end,sep_tp);
            lemma_lra_separate_scoped(*q,target,end,sep_tp);
            match op { LraBinary::Conj | LraBinary::Disj | LraBinary::Since(_) | LraBinary::Until(_) => {} }
        },
        _ => {},
    }
}

proof fn lemma_lra_templates_scoped(f: LraFormula, local: nat, outer: nat)
    requires lra_formula_scoped(f,(local+outer+1) as int),
    ensures forall|i: int| 0<=i<lra_collect_templates(f,local).len() ==>
        lra_poly_scoped(#[trigger] lra_collect_templates(f,local)[i].boundary,
            (outer+lra_collect_templates(f,local)[i].slots) as int),
    decreases f,
{
    let templates = lra_collect_templates(f,local);
    match f {
        LraFormula::Atom(op,l,r) => {
            lemma_lra_extract_atom_scoped(op,l,r,local as int,(local+outer+1) as int);
            if let Some(LraLinearAtom::Unit(_,b)) = lra_extract_linear_atom(op,l,r,local as int) {
                let rename = |v: int| if v<local {local-1-v} else {v-1};
                assert forall|v: int| 0<=v<(local+outer+1) as int && v!=local implies
                    0<=#[trigger] rename(v)<outer+local by {}
                lemma_lra_rename_poly_scoped(b,rename,local as int,(local+outer+1) as int,(local+outer) as int);
            }
        },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                lemma_lra_templates_scoped(*p,if op is ExAdom {local+1} else {local},outer);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_templates_scoped(*p,local,outer);
            lemma_lra_templates_scoped(*q,local,outer);
            let left = lra_collect_templates(*p,local);
            let right = lra_collect_templates(*q,local);
            assert(templates==left+right);
            assert forall|i: int| 0<=i<templates.len() implies
                lra_poly_scoped(#[trigger] templates[i].boundary,(outer+templates[i].slots) as int) by {
                if i < left.len() { assert(templates[i]==left[i]); }
                else { assert(templates[i]==right[i-left.len()]); }
            }
        },
        _ => {},
    }
}

proof fn lemma_lra_substitution_scoped(f: LraFormula, point: LraVirtualPoint, slots: nat, local: nat, outer: nat)
    requires lra_formula_scoped(f,(local+outer+1) as int), match point {
        LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => lra_poly_scoped(p,(slots+outer) as int),
        _ => true,
    },
    ensures lra_formula_scoped(lra_subst_virtual_point(f,point,slots,local as int),(local+outer+slots) as int),
    decreases f,
{
    let project = |v: int| if v<local {v} else {v+slots-1};
    assert forall|v: int| 0<=v<(local+outer+1) as int && v!=local implies
        0<=#[trigger] project(v)<(local+outer+slots) as int by {}
    match f {
        LraFormula::Atom(op,l,r) => {
            lemma_lra_extract_atom_scoped(op,l,r,local as int,(local+outer+1) as int);
            match lra_extract_linear_atom(op,l,r,local as int) {
                Some(LraLinearAtom::Free(_,a,b)) => {
                    lemma_lra_rename_poly_scoped(a,project,local as int,(local+outer+1) as int,(local+outer+slots) as int);
                    lemma_lra_rename_poly_scoped(b,project,local as int,(local+outer+1) as int,(local+outer+slots) as int);
                },
                Some(LraLinearAtom::Unit(cmp,b)) => {
                    lemma_lra_rename_poly_scoped(b,project,local as int,(local+outer+1) as int,(local+outer+slots) as int);
                    if let LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) = point {
                        lemma_lra_lift_poly_scoped(p,local as int,(slots+outer) as int);
                    }
                    match cmp { CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {} }
                },
                _ => {},
            }
        },
        LraFormula::Rel(_,args) => {
            if !args.contains(local as int) {
                let renamed = Seq::new(args.len(), |i: int| project(args[i]));
                assert forall|i: int| 0<=i<renamed.len() implies 0<=#[trigger] renamed[i]<(local+outer+slots) as int by {
                    assert(args[i]!=local);
                    assert(0<=project(args[i])<(local+outer+slots) as int);
                }
            }
        },
        LraFormula::Tp(v) => { if v!=local { assert(0<=project(v)<(local+outer+slots) as int); } },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                lemma_lra_substitution_scoped(*p,point,slots,if op is ExAdom {local+1} else {local},outer);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_substitution_scoped(*p,point,slots,local,outer);
            lemma_lra_substitution_scoped(*q,point,slots,local,outer);
        },
    }
}

proof fn lemma_lra_bind_slots_scoped(slots: nat, f: LraFormula, outer: nat)
    requires lra_formula_scoped(f,(slots+outer) as int),
    ensures lra_formula_scoped(lra_bind_active_slots(slots,f),outer as int),
    decreases slots,
{
    if slots>0 { lemma_lra_bind_slots_scoped((slots-1) as nat,lra_ex_adom(f),outer); }
}

proof fn lemma_lra_disjoin_scoped(fs: Seq<LraFormula>, end: int)
    requires forall|i: int| 0<=i<fs.len() ==> #[trigger] lra_formula_scoped(fs[i],end),
    ensures lra_formula_scoped(lra_disjoin(fs),end),
    decreases fs.len(),
{
    if fs.len()>0 {
        let tail = fs.drop_first();
        assert forall|i: int| 0<=i<tail.len() implies #[trigger] lra_formula_scoped(tail[i],end) by {
            assert(tail[i]==fs[i+1]);
        }
        assert(lra_formula_scoped(fs[0],end));
        lemma_lra_disjoin_scoped(tail,end);
    } else {
        reveal_with_fuel(lra_poly_scoped,2);
    }
}

proof fn lemma_lra_elimination_scoped(sep_tp: bool, f: LraFormula, end: nat)
    requires lra_formula_scoped(f,(end+1) as int),
    ensures lra_formula_scoped(lra_elim_one_ex_r(sep_tp,f),end as int),
{
    lemma_lra_separate_scoped(f,0,(end+1) as int,sep_tp);
    let b = lra_separate_db(f,0,sep_tp);
    let ts = lra_collect_templates(b,0);
    lemma_lra_templates_scoped(b,0,end);
    let nf = lra_subst_virtual_point(b,LraVirtualPoint::NegInf,0,0);
    lemma_lra_substitution_scoped(b,LraVirtualPoint::NegInf,0,0,end);
    let exact = Seq::new(ts.len(), |i: int| lra_template_candidate(b,ts[i],false));
    let after = Seq::new(ts.len(), |i: int| lra_template_candidate(b,ts[i],true));
    let cs = seq![nf]+exact+after;
    assert forall|i: int| 0<=i<cs.len() implies #[trigger] lra_formula_scoped(cs[i],end as int) by {
        if i==0 { assert(cs[i]==nf); } else {
            let late = i>ts.len();
            let j = if late {i-1-ts.len()} else {i-1};
            let t = ts[j];
            let point = if late {LraVirtualPoint::After(t.boundary)} else {LraVirtualPoint::Exact(t.boundary)};
            lemma_lra_substitution_scoped(b,point,t.slots,0,end);
            let sub = lra_subst_virtual_point(b,point,t.slots,0);
            lemma_lra_bind_slots_scoped(t.slots,sub,end);
            assert(cs[i]==lra_bind_active_slots(t.slots,sub));
        }
    }
    lemma_lra_disjoin_scoped(cs,end as int);
}

proof fn lemma_lra_collapse_scoped(sep_tp: bool, f: LraFormula, end: nat)
    requires lra_formula_scoped(f,end as int),
    ensures lra_formula_scoped(lra_collapse_formula(sep_tp,f),end as int),
    decreases f,
{
    match f {
        LraFormula::Unary(op,p) => {
            lemma_lra_collapse_scoped(sep_tp,*p,if op is ExAdom || op is ExR {end+1} else {end});
            if op is ExR {
                lemma_lra_elimination_scoped(sep_tp,lra_collapse_formula(sep_tp,*p),end);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_collapse_scoped(sep_tp,*p,end);
            lemma_lra_collapse_scoped(sep_tp,*q,end);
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

pub open spec fn lra_rel_indices_fit(args: Seq<int>) -> bool {
    forall|i: int| 0 <= i < args.len() ==> 0 <= (#[trigger] args[i]) <= usize::MAX
}

pub open spec fn lra_formula_indices_fit(f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, l, r) => lra_poly_indices_fit(l) && lra_poly_indices_fit(r),
        LraFormula::Rel(_, args) => lra_rel_indices_fit(args),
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

proof fn lemma_lra_poly_view_fits(p: Poly)
    ensures lra_poly_indices_fit(lra_poly_view(p)),
    decreases p,
{
    match p {
        Poly::Add(l,r) | Poly::Sub(l,r) | Poly::Mul(l,r) => {
            lemma_lra_poly_view_fits(*l);
            lemma_lra_poly_view_fits(*r);
        },
        _ => {},
    }
}

proof fn lemma_lra_view_fits(f: CoreFormula)
    ensures lra_formula_indices_fit(lra_formula_view(f)),
    decreases f,
{
    match f {
        CoreFormula::Atom(a) => {
            lemma_lra_poly_view_fits(a.lhs);
            lemma_lra_poly_view_fits(a.rhs);
        },
        CoreFormula::Rel { args, .. } => {
            let indices = Seq::new(args@.len(),|i: int| args@[i] as int);
            assert forall|i: int| 0<=i<indices.len() implies 0<=#[trigger] indices[i]<=usize::MAX by {}
        },
        CoreFormula::Neg(p) | CoreFormula::Prev(_,p) | CoreFormula::Next(_,p)
        | CoreFormula::Once(_,p) | CoreFormula::Eventually(_,p)
        | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) =>
            lemma_lra_view_fits(*p),
        CoreFormula::Conj(p,q) | CoreFormula::Disj(p,q)
        | CoreFormula::Since(_,p,q) | CoreFormula::Until(_,p,q) => {
            lemma_lra_view_fits(*p);
            lemma_lra_view_fits(*q);
        },
        CoreFormula::Tp(_) => {},
    }
}

proof fn lemma_lra_poly_need_scoped(p: LraPoly, d: nat, width: nat, cap: nat)
    requires lra_poly_indices_fit(p), width<cap,
    ensures lra_poly_scoped(p,(d+width) as int) == (lra_poly_need(p,d,cap)<=width),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_poly_need_scoped(*l,d,width,cap);
            lemma_lra_poly_need_scoped(*r,d,width,cap);
        },
        _ => {},
    }
}

proof fn lemma_lra_needs_bound(values: Seq<nat>, width: nat)
    ensures
        (crate::compiler::lra_needs_max(values)<=width) ==
            (forall|j: int| 0<=j<values.len() ==> #[trigger] values[j]<=width),
    decreases values.len(),
{
    if values.len()>0 {
        let tail = values.drop_first();
        lemma_lra_needs_bound(tail,width);
        if crate::compiler::lra_needs_max(values)<=width {
            assert forall|i: int| 0<=i<values.len() implies #[trigger] values[i]<=width by {
                if i>0 {
                    assert(values[i]==tail[i-1]);
                }
            }
        } else if forall|i: int| 0<=i<values.len() ==> #[trigger] values[i]<=width {
            assert(values[0]<=width);
            assert forall|i: int| 0<=i<tail.len() implies #[trigger] tail[i]<=width by {
                assert(tail[i]==values[i+1]);
            }
        }
    }
}

proof fn lemma_lra_formula_need_scoped(f: LraFormula, d: nat, width: nat, cap: nat)
    requires lra_formula_indices_fit(f), width<cap,
    ensures lra_formula_scoped(f,(d+width) as int)
        == (lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(f),d,cap)<=width),
    decreases f,
{
    match f {
        LraFormula::Atom(_,l,r) => {
            lemma_lra_poly_need_scoped(l,d,width,cap);
            lemma_lra_poly_need_scoped(r,d,width,cap);
        },
        LraFormula::Rel(rel,args) => {
            let vars = Seq::new(args.len(),|i: int| LraPoly::Var(args[i]));
            let ns = Seq::new(vars.len(),|i: int| lra_poly_need(vars[i],d,cap));
            lemma_lra_needs_bound(ns,width);
            assert forall|i: int| 0<=i<args.len() implies (#[trigger] ns[i]<=width)==(0<=args[i]<d+width) by {
                assert(0<=args[i]<=usize::MAX);
                assert(ns[i]==lra_var_need(args[i],d,cap));
            }
            if lra_formula_scoped(f,(d+width) as int) {
                assert forall|i: int| 0<=i<ns.len() implies #[trigger] ns[i]<=width by {
                    assert(0<=args[i]<d+width);
                }
            }
            if lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(f),d,cap)<=width {
                assert(crate::compiler::lra_needs_max(ns)<=width);
                assert forall|i: int| 0<=i<args.len() implies 0<=#[trigger] args[i]<d+width by {
                    assert(ns[i]<=width);
                }
                assert(lra_formula_scoped(f,(d+width) as int));
            }
        },
        LraFormula::Unary(op,p) => {
            let next = if op is ExAdom || op is ExR {d+1} else {d};
            lemma_lra_formula_need_scoped(*p,next,width,cap);
            match op { LraUnary::Neg | LraUnary::Prev(_) | LraUnary::Next(_) | LraUnary::Once(_)
                | LraUnary::Eventually(_) | LraUnary::ExAdom | LraUnary::ExR => {} }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_formula_need_scoped(*p,d,width,cap);
            lemma_lra_formula_need_scoped(*q,d,width,cap);
        },
        _ => {},
    }
}

proof fn lemma_lra_poly_need_cap(p: LraPoly, d: nat, cap: nat)
    ensures lra_poly_need(p,d,cap)<=cap,
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_poly_need_cap(*l,d,cap);
            lemma_lra_poly_need_cap(*r,d,cap);
        },
        _ => {},
    }
}

proof fn lemma_lra_formula_need_cap(f: LraFormula, d: nat, cap: nat)
    ensures lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(f),d,cap)<=cap,
    decreases f,
{
    match f {
        LraFormula::Atom(_,l,r) => {
            lemma_lra_poly_need_cap(l,d,cap);
            lemma_lra_poly_need_cap(r,d,cap);
        },
        LraFormula::Rel(rel,args) => {
            let vars = Seq::new(args.len(),|i: int| LraPoly::Var(args[i]));
            let ns = Seq::new(vars.len(),|i: int| lra_poly_need(vars[i],d,cap));
            assert forall|i: int| 0<=i<ns.len() implies #[trigger] ns[i]<=cap by {
                lemma_lra_poly_need_cap(vars[i],d,cap);
            }
            lemma_lra_needs_bound(ns,cap);
        },
        LraFormula::Unary(op,p) => {
            let next = if op is ExAdom || op is ExR {d+1} else {d};
            lemma_lra_formula_need_cap(*p,next,cap);
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lra_formula_need_cap(*p,d,cap);
            lemma_lra_formula_need_cap(*q,d,cap);
        },
        _ => {},
    }
}

proof fn lemma_lra_collapse_width(sep_tp: bool, f: CoreFormula, p: CoreFormula)
    requires lra_formula_view(p)==lra_collapse_formula(sep_tp,lra_formula_view(f)),
    ensures core_formula_min_env_spec(p)<=core_formula_min_env_spec(f),
{
    let cap = usize::MAX as nat;
    let width = core_formula_min_env_spec(f);
    let source = lra_formula_view(f);
    let result = lra_formula_view(p);
    if width<cap {
        lemma_lra_view_fits(f);
        lemma_lra_view_fits(p);
        lemma_lra_formula_need_scoped(source,0,width,cap);
        lemma_lra_collapse_scoped(sep_tp,source,width);
        lemma_lra_formula_need_scoped(result,0,width,cap);
    } else {
        lemma_lra_formula_need_cap(result,0,cap);
    }
}

spec fn philly_model_eval(f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int) -> bool {
    crate::compiler::lra_eval_tree(crate::compiler::lra_formula_eval_tree(f),t,i,env,lo,hi)
}

spec fn philly_arg_values(args: Seq<int>, env: Seq<real>) -> Seq<real> {
    Seq::new(args.len(), |j: int| env[args[j]])
}

proof fn lemma_philly_relation_eval(
    rel: Seq<char>, args: Seq<int>, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires forall|j: int| 0<=j<args.len() ==> 0<=#[trigger] args[j]<env.len(),
    ensures philly_model_eval(LraFormula::Rel(rel,args),t,i,env,lo,hi)
        == crate::trace::snapshot_holds_spec(t.snapshots_spec()[i],rel,philly_arg_values(args,env)),
{
    use crate::compiler::lra_real_poly_eval;
    let vars = Seq::new(args.len(), |j: int| LraPoly::Var(args[j]));
    assert forall|j: int| 0<=j<vars.len() implies #[trigger] lra_real_poly_eval(vars[j],env)==Some(env[args[j]]) by {}
    assert(Seq::new(vars.len(), |j: int| lra_real_poly_eval(vars[j],env).unwrap()) =~= philly_arg_values(args,env));
}

proof fn lemma_philly_tuple_value_in_domain(
    rel: Seq<char>, values: Seq<real>, t: IndexedTrace, i: int, lo: int, hi: int, at: int,
)
    requires 0<=lo<=i<hi<=t.snapshots_spec().len(), 0<=at<values.len(),
        crate::trace::snapshot_holds_spec(t.snapshots_spec()[i],rel,values),
    ensures crate::compiler::lra_eval_active_domain(t,values[at],lo,hi),
{
    use crate::trace::{snapshot_contains_rat,snapshot_holds_spec};
    let snap = t.snapshots_spec()[i];
    let (a,b) = choose|a: int,b: int|
        0<=a<snap.relations_spec().len()
        && 0<=b<snap.relations_spec()[a].1@.len()
        && snap.relations_spec()[a].0@==rel
        && (forall|h: int| 0<=h<a ==> (#[trigger] snap.relations_spec()[h].0@)!=rel)
        && (#[trigger] snap.relations_spec()[a].1@[b]@).len()==values.len()
        && (forall|j: int| 0<=j<values.len() ==> {
            let v=#[trigger] snap.relations_spec()[a].1@[b]@[j];
            v.wf() && lra_rat_value(v.view_rat())==values[j]
        });
    let x = snap.relations_spec()[a].1@[b]@[at];
    assert(x.wf());
    assert(lra_rat_value(x.view_rat())==values[at]);
    assert(snapshot_contains_rat(snap,x.view_rat()));
    assert(crate::trace::snapshot_contains_real(snap,values[at]));
}

proof fn lemma_philly_rel_separate_eval(
    rel: Seq<char>, args: Seq<int>, target: int, remaining: nat, t: IndexedTrace, i: int,
    env: Seq<real>, lo: int, hi: int,
)
    requires 0<=lo<=i<hi<=t.snapshots_spec().len(),
        0<=target<env.len(),
        forall|j: int| 0<=j<args.len() ==> 0<=#[trigger] args[j]<env.len(),
    ensures philly_model_eval(lra_separate_rel(rel,args,target,remaining),t,i,env,lo,hi)
        == philly_model_eval(LraFormula::Rel(rel,args),t,i,env,lo,hi),
    decreases remaining,
{
    use crate::compiler::{lra_eval_active_domain,lra_eval_tree,lra_formula_eval_tree};
    if remaining>0 {
        let at = remaining-1;
        if at>=args.len() || args[at]!=target {
            lemma_philly_rel_separate_eval(rel,args,target,at as nat,t,i,env,lo,hi);
        } else {
            let lifted = Seq::new(args.len(),|j: int| if j==at {0} else {args[j]+1});
            let body = lra_separate_rel(rel,lifted,target+1,at as nat);
            let guard = lra_eq_vars(0,target+1);
            let orig = LraFormula::Rel(rel,args);
            let new = lra_conj(guard,body);
            let joined = lra_ex_adom(new);
            let value = env[target];
            let extended = seq![value]+env;
            assert forall|j: int| 0<=j<lifted.len() implies 0<=#[trigger] lifted[j]<extended.len() by {
                assert(lifted[j]==if j==at {0} else {args[j]+1});
            }
            lemma_philly_relation_eval(rel,args,t,i,env,lo,hi);
            lemma_philly_relation_eval(rel,lifted,t,i,extended,lo,hi);
            lemma_philly_rel_separate_eval(rel,lifted,target+1,at as nat,t,i,extended,lo,hi);
            assert(philly_arg_values(args,env) =~= philly_arg_values(lifted,extended));
            assert(philly_model_eval(guard,t,i,extended,lo,hi));
            assert(philly_model_eval(new,t,i,extended,lo,hi)==philly_model_eval(orig,t,i,env,lo,hi));
            if philly_model_eval(orig,t,i,env,lo,hi) {
                lemma_philly_tuple_value_in_domain(rel,philly_arg_values(args,env),t,i,lo,hi,at);
                assert(lra_eval_active_domain(t,value,lo,hi));
                assert(philly_model_eval(joined,t,i,env,lo,hi));
            }
            if philly_model_eval(joined,t,i,env,lo,hi) {
                let w = choose|w: real| #![trigger Seq::<real>::empty().push(w)] lra_eval_active_domain(t,w,lo,hi)
                    && lra_eval_tree(lra_formula_eval_tree(new),t,i,seq![w]+env,lo,hi);
                assert(philly_model_eval(guard,t,i,seq![w]+env,lo,hi));
                assert(w==value);
                assert(philly_model_eval(orig,t,i,env,lo,hi));
            }
            assert(lra_separate_rel(rel,args,target,remaining)==joined);
        }
    }
}

spec fn philly_window_times_in_domain(t: IndexedTrace, lo: int, hi: int) -> bool {
    forall|j: int| #[trigger] crate::compiler::lra_eval_in_range(j,lo,hi) ==>
        crate::compiler::lra_eval_active_domain(t,((t.base_idx_spec() as int+j) as real),lo,hi)
}

proof fn lemma_philly_tp_separate_eval(
    v: int, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires 0<=lo<=i<hi<=t.snapshots_spec().len(), 0<=v<env.len(),
        philly_window_times_in_domain(t,lo,hi),
    ensures philly_model_eval(lra_separate_db(LraFormula::Tp(v),v,true),t,i,env,lo,hi)
        == philly_model_eval(LraFormula::Tp(v),t,i,env,lo,hi),
{
    use crate::compiler::{lra_eval_active_domain,lra_eval_in_range,lra_eval_tree,lra_formula_eval_tree};
    let guard = lra_eq_vars(0,v+1);
    let new = lra_conj(guard,LraFormula::Tp(0));
    let joined = lra_ex_adom(new);
    let value = env[v];
    let stamp = ((t.base_idx_spec() as int+i) as real);
    if value==stamp {
        let extended = seq![stamp]+env;
        assert(lra_eval_in_range(i,lo,hi));
        assert(lra_eval_active_domain(t,stamp,lo,hi));
        assert(extended[0]==stamp);
        assert(extended[v+1]==value);
        assert(philly_model_eval(guard,t,i,extended,lo,hi));
        assert(philly_model_eval(LraFormula::Tp(0),t,i,extended,lo,hi));
        assert(philly_model_eval(new,t,i,extended,lo,hi));
        assert(philly_model_eval(joined,t,i,env,lo,hi));
    }
    if philly_model_eval(joined,t,i,env,lo,hi) {
        let w = choose|w: real| #![trigger Seq::<real>::empty().push(w)] lra_eval_active_domain(t,w,lo,hi)
            && lra_eval_tree(lra_formula_eval_tree(new),t,i,seq![w]+env,lo,hi);
        assert(philly_model_eval(guard,t,i,seq![w]+env,lo,hi));
        assert(philly_model_eval(LraFormula::Tp(0),t,i,seq![w]+env,lo,hi));
        assert(value==stamp);
    }
    assert(lra_separate_db(LraFormula::Tp(v),v,true)==joined);
}

#[verifier::spinoff_prover]
proof fn lemma_philly_separate_eval(
    f: LraFormula, target: int, sep_tp: bool, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires 0<=lo<=i<hi<=t.snapshots_spec().len(),
        0<=target<env.len(), lra_formula_scoped(f,env.len() as int),
        sep_tp ==> philly_window_times_in_domain(t,lo,hi),
    ensures philly_model_eval(lra_separate_db(f,target,sep_tp),t,i,env,lo,hi)
        == philly_model_eval(f,t,i,env,lo,hi),
    decreases f,
{
    use crate::compiler::{lra_eval_in_range,lra_eval_tree,lra_formula_eval_tree,lra_eval_active_domain};
    let changed = lra_separate_db(f,target,sep_tp);
    match f {
        LraFormula::Rel(rel,args) => lemma_philly_rel_separate_eval(rel,args,target,args.len(),t,i,env,lo,hi),
        LraFormula::Tp(v) => { if sep_tp && v==target { lemma_philly_tp_separate_eval(v,t,i,env,lo,hi); } },
        LraFormula::Unary(op,p) => {
            let at = if op is ExAdom || op is ExR {target+1} else {target};
            let after = lra_separate_db(*p,at,sep_tp);
            match op {
                LraUnary::Neg => lemma_philly_separate_eval(*p,at,sep_tp,t,i,env,lo,hi),
                LraUnary::Prev(_) => { if lo<i { lemma_philly_separate_eval(*p,at,sep_tp,t,i-1,env,lo,hi); } },
                LraUnary::Next(_) => { if i+1<hi { lemma_philly_separate_eval(*p,at,sep_tp,t,i+1,env,lo,hi); } },
                LraUnary::Once(_) | LraUnary::Eventually(_) => {
                    let ls = lra_formula_eval_tree(*p);
                    let rs = lra_formula_eval_tree(after);
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo<=j<hi implies
                        lra_eval_tree(ls,t,j,env,lo,hi)==lra_eval_tree(rs,t,j,env,lo,hi) by {
                        lemma_philly_separate_eval(*p,at,sep_tp,t,j,env,lo,hi);
                    }
                },
                LraUnary::ExAdom | LraUnary::ExR => {
                    let ls = lra_formula_eval_tree(*p);
                    let rs = lra_formula_eval_tree(after);
                    assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                        lra_eval_tree(ls,t,i,seq![a]+env,lo,hi)==lra_eval_tree(rs,t,i,seq![a]+env,lo,hi) by {
                        lemma_philly_separate_eval(*p,at,sep_tp,t,i,seq![a]+env,lo,hi);
                    }
                },
            }
        },
        LraFormula::Binary(op,p,q) => {
            let ap = lra_formula_eval_tree(lra_separate_db(*p,target,sep_tp));
            let aq = lra_formula_eval_tree(lra_separate_db(*q,target,sep_tp));
            let bp = lra_formula_eval_tree(*p);
            let bq = lra_formula_eval_tree(*q);
            match op {
                LraBinary::Conj | LraBinary::Disj => {
                    lemma_philly_separate_eval(*p,target,sep_tp,t,i,env,lo,hi);
                    lemma_philly_separate_eval(*q,target,sep_tp,t,i,env,lo,hi);
                },
                LraBinary::Since(_) | LraBinary::Until(_) => {
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo<=j<hi implies
                        lra_eval_tree(aq,t,j,env,lo,hi)==lra_eval_tree(bq,t,j,env,lo,hi) by {
                        lemma_philly_separate_eval(*q,target,sep_tp,t,j,env,lo,hi);
                    }
                    assert forall|j: int| #[trigger] lra_eval_in_range(j,lo,hi) implies
                        lra_eval_tree(ap,t,j,env,lo,hi)==lra_eval_tree(bp,t,j,env,lo,hi) by {
                        lemma_philly_separate_eval(*p,target,sep_tp,t,j,env,lo,hi);
                    }
                },
            }
        },
        _ => {},
    }
}


// Extraction or renaming at a different index preserves the observed
// coefficient. The constant part may become simpler, but an already
// constant remainder must keep its value for the multiplication case.
spec fn coefficient_preserved(p: LraPoly,q: LraPoly,t: int,u: int) -> bool {
    match lra_extract_linear_poly(p,t) {
        None => true,
        Some((a,x)) => match lra_extract_linear_poly(q,u) {
            None => false,
            Some((b,y)) => a == b && (lra_poly_constant(x).is_some() ==>
                lra_poly_constant(y) == lra_poly_constant(x)),
        }
    }
}

proof fn lemma_coeff_constant(p: LraPoly,t: int)
    requires lra_poly_constant(p).is_some(),
    ensures lra_extract_linear_poly(p,t) == Some((0real,p)),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_coeff_constant(*l,t);
            lemma_coeff_constant(*r,t);
        },
        _ => {},
    }
}

proof fn lemma_coeff_fold(p: LraPoly,q: LraPoly,t: int,c: real)
    requires coefficient_preserved(p,q,t,t), lra_poly_constant(q)==Some(c),
    ensures coefficient_preserved(p,LraPoly::Const(c),t,t),
{
    lemma_coeff_constant(q,t);
}

#[verifier::spinoff_prover]
proof fn lemma_coeff_pair(a: LraPoly,b: LraPoly,p: LraPoly,q: LraPoly,t: int,u: int)
    requires coefficient_preserved(a,p,t,u), coefficient_preserved(b,q,t,u),
    ensures
        coefficient_preserved(LraPoly::Add(Box::new(a),Box::new(b)),LraPoly::Add(Box::new(p),Box::new(q)),t,u),
        coefficient_preserved(LraPoly::Sub(Box::new(a),Box::new(b)),LraPoly::Sub(Box::new(p),Box::new(q)),t,u),
        coefficient_preserved(LraPoly::Mul(Box::new(a),Box::new(b)),LraPoly::Mul(Box::new(p),Box::new(q)),t,u),
{
    reveal_with_fuel(lra_poly_constant,3);
}

proof fn lemma_coeff_rest(p: LraPoly,x: int,t: int)
    requires t!=x, lra_extract_linear_poly(p,x).is_some(),
    ensures coefficient_preserved(p,lra_extract_linear_poly(p,x).unwrap().1,t,t),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_coeff_rest(*l,x,t);
            lemma_coeff_rest(*r,x,t);
            let (a,b) = lra_extract_linear_poly(*l,x).unwrap();
            let (c,d) = lra_extract_linear_poly(*r,x).unwrap();
            if p is Mul && a != 0real {
                let v = lra_poly_constant(d).unwrap();
                lemma_coeff_fold(*r,d,t,v);
                lemma_coeff_pair(*l,*r,b,LraPoly::Const(v),t,t);
            } else if p is Mul && c != 0real {
                let v = lra_poly_constant(b).unwrap();
                lemma_coeff_fold(*l,b,t,v);
                lemma_coeff_pair(*l,*r,LraPoly::Const(v),d,t,t);
            } else {
                lemma_coeff_pair(*l,*r,b,d,t,t);
            }
        },
        _ => {},
    }
}

proof fn lemma_coeff_rename(p: LraPoly,r: spec_fn(int)->int,t: int,u: int,end: int)
    requires
        end < 0 || lra_poly_scoped(p,end),
        forall|v: int| end < 0 || 0 <= v < end ==> ((#[trigger] r(v)) == u <==> v==t),
    ensures coefficient_preserved(p,lra_rename_poly(p,r),t,u),
    decreases p,
{
    match p {
        LraPoly::Add(l,h) | LraPoly::Sub(l,h) | LraPoly::Mul(l,h) => {
            lemma_coeff_rename(*l,r,t,u,end);
            lemma_coeff_rename(*h,r,t,u,end);
            lemma_coeff_pair(*l,*h,lra_rename_poly(*l,r),lra_rename_poly(*h,r),t,u);
        },
        _ => {},
    }
}

proof fn lemma_philly_linear_rest(op: CmpOp,l: LraPoly,r: LraPoly,x: int,t: int)
    requires t!=x, lra_extract_linear_atom(op,l,r,t).is_some(),
    ensures match lra_extract_linear_atom(op,l,r,x) {
        Some(LraLinearAtom::Free(_,a,b)) =>
            lra_extract_linear_poly(a,t).is_some() && lra_extract_linear_poly(b,t).is_some(),
        Some(LraLinearAtom::Unit(_,b)) => lra_extract_linear_poly(b,t).is_some(),
        None => true,
    },
{
    reveal_with_fuel(lra_extract_linear_poly,3);
    if lra_extract_linear_atom(op,l,r,x).is_some() {
        lemma_coeff_rest(l,x,t);
        lemma_coeff_rest(r,x,t);
    }
}

proof fn lemma_philly_rel_linear(rel: Seq<char>, args: Seq<int>, d: int, n: nat, t: int)
    ensures lra_formula_linear_at(lra_separate_rel(rel,args,d,n),t),
    decreases n,
{
    if n > 0 {
        let i = n-1;
        if i >= args.len() || args[i] != d {
            lemma_philly_rel_linear(rel,args,d,i as nat,t);
        } else {
            let lifted = Seq::new(args.len(),|j: int| if j==i {0} else {args[j]+1});
            lemma_philly_rel_linear(rel,lifted,lra_lift_target(d),i as nat,lra_lift_target(t));
            reveal_with_fuel(lra_formula_linear_at,4);
        }
    }
}

proof fn lemma_philly_separate_linear(f: LraFormula,d: int,t: int,sep_tp: bool)
    requires lra_formula_linear_at(f,t),
    ensures lra_formula_linear_at(lra_separate_db(f,d,sep_tp),t),
    decreases f,
{
    match f {
        LraFormula::Rel(rel,args) => lemma_philly_rel_linear(rel,args,d,args.len(),t),
        LraFormula::Tp(_) => { reveal_with_fuel(lra_formula_linear_at,4); },
        LraFormula::Unary(op,p) => {
            if op is ExR || op is ExAdom {
                lemma_philly_separate_linear(*p,lra_lift_target(d),lra_lift_target(t),sep_tp);
                if op is ExR { lemma_philly_separate_linear(*p,lra_lift_target(d),0,sep_tp); }
            } else {
                lemma_philly_separate_linear(*p,d,t,sep_tp);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_philly_separate_linear(*p,d,t,sep_tp);
            lemma_philly_separate_linear(*q,d,t,sep_tp);
        },
        _ => {},
    }
}

proof fn lemma_lra_separate_linear_at_target(f: LraFormula,target: int,sep_tp: bool)
    requires lra_formula_linear_at(f,target),
    ensures lra_formula_linear_at(lra_separate_db(f,target,sep_tp),target),
{
    lemma_philly_separate_linear(f,target,target,sep_tp);
}

proof fn lemma_philly_linear_templates(f: LraFormula,d: nat,t: int,end: int)
    requires 0<=t, d<end, lra_formula_scoped(f,end), lra_formula_linear_at(f,t+d+1),
    ensures forall|i: int| 0<=i<lra_collect_templates(f,d).len() ==> {
        let template = #[trigger] lra_collect_templates(f,d)[i];
        lra_extract_linear_poly(template.boundary,t+template.slots).is_some()
    },
    decreases f,
{
    let templates = lra_collect_templates(f,d);
    match f {
        LraFormula::Atom(op,l,r) => {
            lemma_philly_linear_rest(op,l,r,d as int,t+d+1);
            lemma_lra_extract_atom_scoped(op,l,r,d as int,end);
            if let Some(LraLinearAtom::Unit(_,b)) = lra_extract_linear_atom(op,l,r,d as int) {
                let ren = |v: int| if v<d {d-1-v} else {v-1};
                lemma_coeff_rename(b,ren,t+d+1,t+d,end);
            }
        },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                let add = if op is ExAdom {1nat} else {0nat};
                lemma_philly_linear_templates(*p,d+add,t,end+add);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_philly_linear_templates(*p,d,t,end);
            lemma_philly_linear_templates(*q,d,t,end);
            let left = lra_collect_templates(*p,d);
            let right = lra_collect_templates(*q,d);
            assert(templates==left+right);
            assert forall|i: int| 0<=i<templates.len() implies {
                let x = #[trigger] templates[i];
                lra_extract_linear_poly(x.boundary,t+x.slots).is_some()
            } by {
                if i < left.len() { assert(templates[i]==left[i]); }
                else { assert(templates[i]==right[i-left.len()]); }
            }
        },
        _ => {},
    }
}

spec fn philly_point_linear(point: LraVirtualPoint,t: int) -> bool {
    match point {
        LraVirtualPoint::NegInf => true,
        LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => lra_extract_linear_poly(p,t).is_some(),
    }
}

proof fn lemma_philly_unit_linear(op: CmpOp,point: LraVirtualPoint,b: LraPoly,d: int,u: int)
    requires philly_point_linear(point,u), lra_extract_linear_poly(b,u+d).is_some(),
    ensures lra_formula_linear_at(lra_subst_unit(op,point,b,d),u+d),
{
    match point {
        LraVirtualPoint::NegInf => {},
        LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => {
            lemma_coeff_rename(p,|v: int| v+d,u,u+d,-1);
        },
    }
}

proof fn lemma_philly_subst_linear(f: LraFormula, point: LraVirtualPoint, slots: nat,d: int,t: int)
    requires 0<=t, 0<=d, lra_formula_linear_at(f,t+d+1), philly_point_linear(point,t+slots),
    ensures lra_formula_linear_at(lra_subst_virtual_point(f,point,slots,d),t+d+slots),
    decreases f,
{
    match f {
        LraFormula::Atom(op,l,r) => {
            let project = |v: int| if v<d {v} else {v+slots-1};
            lemma_philly_linear_rest(op,l,r,d,t+d+1);
            match lra_extract_linear_atom(op,l,r,d) {
                Some(LraLinearAtom::Free(_,a,b)) => {
                    lemma_coeff_rename(a,project,t+d+1,t+d+slots,-1);
                    lemma_coeff_rename(b,project,t+d+1,t+d+slots,-1);
                },
                Some(LraLinearAtom::Unit(c,b)) => {
                    lemma_coeff_rename(b,project,t+d+1,t+d+slots,-1);
                    lemma_philly_unit_linear(c,point,lra_rename_poly(b,project),d,t+slots);
                },
                _ => {},
            }
        },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                lemma_philly_subst_linear(*p,point,slots,if op is ExAdom {d+1} else {d},t);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_philly_subst_linear(*p,point,slots,d,t);
            lemma_philly_subst_linear(*q,point,slots,d,t);
        },
        _ => {},
    }
}

proof fn lemma_philly_bind_linear(slots: nat, f: LraFormula,t: int)
    requires 0<=t, lra_formula_linear_at(f,t+slots),
    ensures lra_formula_linear_at(lra_bind_active_slots(slots,f),t),
    decreases slots,
{
    if slots>0 {
        lemma_philly_bind_linear((slots-1) as nat,lra_ex_adom(f),t);
    }
}

proof fn lemma_philly_disjoin_linear(fs: Seq<LraFormula>,t: int)
    requires forall|i: int| 0<=i<fs.len() ==> #[trigger] lra_formula_linear_at(fs[i],t),
    ensures lra_formula_linear_at(lra_disjoin(fs),t),
    decreases fs.len(),
{
    reveal_with_fuel(lra_formula_linear_at,2);
    if fs.len()>0 {
        assert(lra_formula_linear_at(fs[0],t));
        assert forall|i: int| 0<=i<fs.drop_first().len() implies
            #[trigger] lra_formula_linear_at(fs.drop_first()[i],t) by {
            assert(fs.drop_first()[i]==fs[i+1]);
        }
        lemma_philly_disjoin_linear(fs.drop_first(),t);
    }
}

proof fn lemma_philly_elimination_linear(sep_tp: bool,f: LraFormula,k: int,end: nat)
    requires 0<=k, lra_formula_linear_at(f,k+1), lra_formula_scoped(f,(end+1) as int),
    ensures lra_formula_linear_at(lra_elim_one_ex_r(sep_tp,f),k),
{
    lemma_philly_separate_linear(f,0,k+1,sep_tp);
    lemma_lra_separate_scoped(f,0,(end+1) as int,sep_tp);
    let b = lra_separate_db(f,0,sep_tp);
    let ts = lra_collect_templates(b,0);
    lemma_philly_linear_templates(b,0,k,(end+1) as int);
    let nf = lra_subst_virtual_point(b,LraVirtualPoint::NegInf,0,0);
    lemma_philly_subst_linear(b,LraVirtualPoint::NegInf,0,0,k);
    let exact = Seq::new(ts.len(), |i: int| lra_template_candidate(b,ts[i],false));
    let after = Seq::new(ts.len(), |i: int| lra_template_candidate(b,ts[i],true));
    let cs = seq![nf]+exact+after;
    assert forall|i: int| 0<=i<cs.len() implies #[trigger] lra_formula_linear_at(cs[i],k) by {
        if i==0 { assert(cs[i]==nf); } else {
            let late = i>ts.len();
            let j = if late {i-1-ts.len()} else {i-1};
            let t = ts[j];
            let point = if late {LraVirtualPoint::After(t.boundary)} else {LraVirtualPoint::Exact(t.boundary)};
            lemma_philly_subst_linear(b,point,t.slots,0,k);
            let sub = lra_subst_virtual_point(b,point,t.slots,0);
            lemma_philly_bind_linear(t.slots,sub,k);
            assert(cs[i]==lra_bind_active_slots(t.slots,sub));
        }
    }
    lemma_philly_disjoin_linear(cs,k);
}

proof fn lemma_philly_collapse_linear(f: LraFormula,target: int,sep_tp: bool,end: nat)
    requires 0<=target, lra_formula_linear_at(f,target), lra_formula_scoped(f,end as int),
    ensures lra_formula_linear_at(lra_collapse_formula(sep_tp,f),target),
    decreases f,
{
    match f {
        LraFormula::Unary(op,p) => {
            if op is ExAdom || op is ExR {
                lemma_philly_collapse_linear(*p,target+1,sep_tp,end+1);
                if op is ExR {
                    lemma_lra_collapse_scoped(sep_tp,*p,end+1);
                    lemma_philly_elimination_linear(sep_tp,lra_collapse_formula(sep_tp,*p),target,end);
                }
            } else {
                lemma_philly_collapse_linear(*p,target,sep_tp,end);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_philly_collapse_linear(*p,target,sep_tp,end);
            lemma_philly_collapse_linear(*q,target,sep_tp,end);
        },
        _ => {},
    }
}
spec fn philly_values(lo: int,hi: int,f: spec_fn(int)->Set<real>) -> Set<real> {
    Set::<int>::range(lo,hi).map(f).flatten()
}

proof fn lemma_philly_values(lo: int,hi: int,f: spec_fn(int)->Set<real>,a: real)
    ensures philly_values(lo,hi,f).contains(a) ==
        (exists|j: int| lo<=j<hi && #[trigger] f(j).contains(a)),
{
    let indices = Set::<int>::range(lo,hi);
    let sets = indices.map(f);
    vstd::set_lib::range_set_properties(lo,hi);
    sets.lemma_flatten_contains(a);
    if philly_values(lo,hi,f).contains(a) {
        let s = choose|s: Set<real>| #[trigger] sets.contains(s) && s.contains(a);
        indices.lemma_map_contains(f,s);
        let j = choose|j: int| indices.contains(j) && f(j)==s;
        assert(lo<=j<hi);
        assert(f(j).contains(a));
    }
    if !philly_values(lo,hi,f).contains(a) {
        assert forall|j: int| lo<=j<hi && #[trigger] f(j).contains(a)
            implies philly_values(lo,hi,f).contains(a) by {
            indices.lemma_map_contains(f,f(j));
            assert(indices.contains(j));
            assert(sets.contains(f(j)));
        }
    }
}

proof fn lemma_philly_value_at(lo: int,hi: int,f: spec_fn(int)->Set<real>,j: int,a: real)
    requires lo<=j<hi, f(j).contains(a),
    ensures philly_values(lo,hi,f).contains(a),
{
    lemma_philly_values(lo,hi,f,a);
}

spec fn philly_cell(v: ExactRat) -> Set<real> {
    if v.wf() { set![(v.view_rat().0 as real)/(v.view_rat().1 as real)] } else { Set::empty() }
}

spec fn philly_row(s: Snapshot,i: int,j: int) -> Set<real> {
    let row = s.relations_spec()[i].1@[j]@;
    philly_values(0,row.len() as int,|k: int| philly_cell(row[k]))
}

spec fn philly_relation(s: Snapshot,i: int) -> Set<real> {
    philly_values(0,s.relations_spec()[i].1@.len() as int,|j: int| philly_row(s,i,j))
}

spec fn philly_snapshot(s: Snapshot) -> Set<real> {
    philly_values(0,s.relations_spec().len() as int,|i: int| philly_relation(s,i))
}

spec fn philly_domain_set(t: IndexedTrace,lo: int,hi: int) -> Set<real> {
    philly_values(lo,hi,|j: int| philly_snapshot(t.snapshots_spec()[j]))
}

proof fn lemma_philly_rat_value(x: (int,int),y: (int,int))
    requires rat_wf(x),rat_wf(y),rat_eq(x,y),
    ensures (x.0 as real)/(x.1 as real)==(y.0 as real)/(y.1 as real),
{
    assert((x.0 as real)/(x.1 as real)==(y.0 as real)/(y.1 as real)) by(nonlinear_arith)
        requires x.1>0, y.1>0, x.0*y.1==y.0*x.1;
}

proof fn lemma_philly_snapshot_membership(s: Snapshot,a: real)
    ensures philly_snapshot(s).contains(a) == crate::trace::snapshot_contains_real(s,a),
{
    let rs = s.relations_spec();
    lemma_philly_values(0,rs.len() as int,|i: int| philly_relation(s,i),a);
    if philly_snapshot(s).contains(a) {
        let i = choose|i: int| 0<=i<rs.len() && #[trigger] philly_relation(s,i).contains(a);
        lemma_philly_values(0,rs[i].1@.len() as int,|j: int| philly_row(s,i,j),a);
        let j = choose|j: int| 0<=j<rs[i].1@.len() && #[trigger] philly_row(s,i,j).contains(a);
        let row = rs[i].1@[j]@;
        lemma_philly_values(0,row.len() as int,|k: int| philly_cell(row[k]),a);
        let k = choose|k: int| 0<=k<row.len() && #[trigger] philly_cell(row[k]).contains(a);
        let q = row[k].view_rat();
        assert(rs[i].1@[j]@[k].wf());
        assert(snapshot_contains_rat(s,q));
        assert(crate::trace::snapshot_contains_real(s,a));
    }
    if crate::trace::snapshot_contains_real(s,a) {
        let q = choose|q: (int,int)| #[trigger] snapshot_contains_rat(s,q)
            && (q.0 as real)/(q.1 as real)==a;
        let (i,j,k) = choose|i: int,j: int,k: int|
            0<=i<rs.len() && 0<=j<rs[i].1@.len() && 0<=k<rs[i].1@[j]@.len()
            && (#[trigger] rs[i].1@[j]@[k]).wf() && rat_eq(rs[i].1@[j]@[k].view_rat(),q);
        let row = rs[i].1@[j]@;
        lemma_philly_rat_value(row[k].view_rat(),q);
        assert(philly_cell(row[k]).contains(a));
        lemma_philly_value_at(0,row.len() as int,|k: int| philly_cell(row[k]),k,a);
        assert(philly_row(s,i,j).contains(a));
        lemma_philly_value_at(0,rs[i].1@.len() as int,|j: int| philly_row(s,i,j),j,a);
        assert(philly_relation(s,i).contains(a));
        lemma_philly_value_at(0,rs.len() as int,|i: int| philly_relation(s,i),i,a);
        assert(philly_snapshot(s).contains(a));
    }
}

proof fn lemma_philly_domain_membership(t: IndexedTrace,lo: int,hi: int,a: real)
    ensures philly_domain_set(t,lo,hi).contains(a) == crate::compiler::lra_eval_active_domain(t,a,lo,hi),
{
    lemma_philly_values(lo,hi,|j: int| philly_snapshot(t.snapshots_spec()[j]),a);
    if philly_domain_set(t,lo,hi).contains(a) {
        let j = choose|j: int| lo<=j<hi && #[trigger] philly_snapshot(t.snapshots_spec()[j]).contains(a);
        lemma_philly_snapshot_membership(t.snapshots_spec()[j],a);
        assert(crate::trace::snapshot_contains_real(t.snapshots_spec()[j],a));
    }
    if crate::compiler::lra_eval_active_domain(t,a,lo,hi) {
        let j = choose|j: int| lo<=j<hi && #[trigger] crate::trace::snapshot_contains_real(t.snapshots_spec()[j],a);
        lemma_philly_snapshot_membership(t.snapshots_spec()[j],a);
        lemma_philly_value_at(lo,hi,|j: int| philly_snapshot(t.snapshots_spec()[j]),j,a);
    }
}

spec fn philly_assignments(domain: Set<real>,slots: nat) -> Set<Seq<real>>
    decreases slots,
{
    if slots==0 { set![Seq::<real>::empty()] } else {
        let prev = philly_assignments(domain,(slots-1) as nat);
        domain.map(|v: real| prev.map(|s: Seq<real>| s.push(v))).flatten()
    }
}

proof fn lemma_philly_assignment_membership(domain: Set<real>,slots: nat,asg: Seq<real>)
    ensures philly_assignments(domain,slots).contains(asg) ==
        (asg.len()==slots && forall|i: int| 0<=i<asg.len() ==> domain.contains(#[trigger] asg[i])),
    decreases slots,
{
    if slots==0 {
        if asg.len()==0 { assert(asg =~= Seq::<real>::empty()); }
    } else {
        let prev = philly_assignments(domain,(slots-1) as nat);
        let f = |v: real| prev.map(|s: Seq<real>| s.push(v));
        let sets = domain.map(f);
        sets.lemma_flatten_contains(asg);
        if sets.flatten().contains(asg) {
            let ss = choose|ss: Set<Seq<real>>| #[trigger] sets.contains(ss) && ss.contains(asg);
            domain.lemma_map_contains(f,ss);
            let v = choose|v: real| domain.contains(v) && ss==f(v);
            prev.lemma_map_contains(|s: Seq<real>| s.push(v),asg);
            let s = choose|s: Seq<real>| prev.contains(s) && asg==s.push(v);
            lemma_philly_assignment_membership(domain,(slots-1) as nat,s);
            assert forall|i: int| 0<=i<asg.len() implies domain.contains(#[trigger] asg[i]) by {
                if i<s.len() { assert(s[i]==asg[i]); }
            }
        }
        if asg.len()==slots && (forall|i: int| 0<=i<asg.len() ==> domain.contains(#[trigger] asg[i])) {
            let s = asg.drop_last();
            let v = asg.last();
            assert(s.push(v) =~= asg);
            lemma_philly_assignment_membership(domain,(slots-1) as nat,s);
            assert forall|i: int| 0<=i<s.len() implies domain.contains(#[trigger] s[i]) by {
                assert(s[i]==asg[i]);
            }
            assert(prev.contains(s));
            prev.lemma_map_contains(|s: Seq<real>| s.push(v),asg);
            domain.lemma_map_contains(f,f(v));
            assert(domain.contains(v));
            assert(f(v).contains(asg));
            assert(sets.contains(f(v)));
        }
    }
}
proof fn lemma_philly_max_poly(p: LraPoly,end: int)
    requires end>usize::MAX, lra_poly_indices_fit(p),
    ensures lra_poly_scoped(p,end),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_max_poly(*l,end);
            lemma_philly_max_poly(*r,end);
        },
        _ => {},
    }
}

// Saturation can hide a missing last binding only at the root. Descending
// through any binder makes the environment longer than every machine index.
proof fn lemma_philly_max_scope(f: LraFormula,end: int)
    requires end>usize::MAX, lra_formula_indices_fit(f),
    ensures lra_formula_scoped(f,end),
    decreases f,
{
    match f {
        LraFormula::Atom(_,l,r) => {
            lemma_philly_max_poly(l,end);
            lemma_philly_max_poly(r,end);
        },
        LraFormula::Rel(_,args) => {
            assert(lra_rel_indices_fit(args));
        },
        LraFormula::Unary(op,p) => {
            lemma_philly_max_scope(*p,if op is ExAdom || op is ExR {end+1} else {end});
        },
        LraFormula::Binary(_,p,q) => {
            lemma_philly_max_scope(*p,end);
            lemma_philly_max_scope(*q,end);
        },
        _ => {},
    }
}

proof fn lemma_philly_tp_mask_weaken(
    f: LraFormula, before: spec_fn(int) -> bool, after: spec_fn(int) -> bool,
)
    requires
        lra_no_bound_real_tp(f, before),
        forall|v: int| #[trigger] after(v) ==> before(v),
    ensures lra_no_bound_real_tp(f, after),
    decreases f,
{
    match f {
        LraFormula::Tp(v) => { assert(!before(v)); },
        LraFormula::Unary(op, p) => {
            if op is ExAdom || op is ExR {
                let b = |v: int| (op is ExR && v == 0) || (v > 0 && before(v - 1));
                let a = |v: int| (op is ExR && v == 0) || (v > 0 && after(v - 1));
                assert forall|v: int| #[trigger] a(v) implies b(v) by {
                    if v > 0 { assert(after(v - 1) ==> before(v - 1)); }
                }
                if op is ExAdom {
                    assert(b == (|v: int| v > 0 && before(v - 1)));
                    assert(a == (|v: int| v > 0 && after(v - 1)));
                } else {
                    assert(b == (|v: int| v == 0 || (v > 0 && before(v - 1))));
                    assert(a == (|v: int| v == 0 || (v > 0 && after(v - 1))));
                }
                lemma_philly_tp_mask_weaken(*p, b, a);
            } else {
                lemma_philly_tp_mask_weaken(*p, before, after);
            }
        },
        LraFormula::Binary(_, p, q) => {
            lemma_philly_tp_mask_weaken(*p, before, after);
            lemma_philly_tp_mask_weaken(*q, before, after);
        },
        _ => {},
    }
}

proof fn lemma_philly_separate_rel_tp(
    rel: Seq<char>, args: Seq<int>, target: int, n: nat, is_real: spec_fn(int) -> bool,
)
    ensures lra_no_bound_real_tp(lra_separate_rel(rel, args, target, n), is_real),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        if i >= args.len() || args[i] != target {
            lemma_philly_separate_rel_tp(rel, args, target, i as nat, is_real);
        } else {
            let lifted = Seq::new(args.len(), |j: int| if j == i { 0 } else { args[j] + 1 });
            let outer = |v: int| v > 0 && is_real(v - 1);
            let separated = lra_separate_rel(rel, lifted, lra_lift_target(target), i as nat);
            lemma_philly_separate_rel_tp(rel, lifted, lra_lift_target(target), i as nat, outer);
            assert(lra_no_bound_real_tp(lra_eq_vars(0, target + 1), outer));
            assert(lra_no_bound_real_tp(lra_conj(lra_eq_vars(0, target + 1), separated), outer));
        }
    }
}

proof fn lemma_philly_separate_tp(
    f: LraFormula, target: int, sep_tp: bool, is_real: spec_fn(int) -> bool,
)
    requires lra_no_bound_real_tp(f, is_real),
    ensures lra_no_bound_real_tp(lra_separate_db(f, target, sep_tp), is_real),
    decreases f,
{
    match f {
        LraFormula::Rel(rel, args) => {
            lemma_philly_separate_rel_tp(rel, args, target, args.len(), is_real);
        },
        LraFormula::Tp(v) => {
            if sep_tp && v == target {
                let outer = |i: int| i > 0 && is_real(i - 1);
                assert(lra_no_bound_real_tp(LraFormula::Tp(0), outer));
                assert(lra_no_bound_real_tp(lra_eq_vars(0, v + 1), outer));
                assert(lra_no_bound_real_tp(lra_conj(lra_eq_vars(0, v + 1), LraFormula::Tp(0)), outer));
            }
        },
        LraFormula::Unary(LraUnary::ExAdom, p) => {
            lemma_philly_separate_tp(*p, lra_lift_target(target), sep_tp, |v: int| v > 0 && is_real(v - 1));
        },
        LraFormula::Unary(LraUnary::ExR, p) => {
            lemma_philly_separate_tp(*p, lra_lift_target(target), sep_tp, |v: int| v == 0 || (v > 0 && is_real(v - 1)));
        },
        LraFormula::Unary(_, p) => lemma_philly_separate_tp(*p, target, sep_tp, is_real),
        LraFormula::Binary(_, p, q) => {
            lemma_philly_separate_tp(*p, target, sep_tp, is_real);
            lemma_philly_separate_tp(*q, target, sep_tp, is_real);
        },
        _ => {},
    }
}

spec fn philly_tp_project(v: int, depth: int, slots: nat) -> int {
    if v < depth { v } else { v + slots - 1 }
}

proof fn lemma_philly_subst_tp(
    f: LraFormula, point: LraVirtualPoint, slots: nat, depth: int, end: int,
    before: spec_fn(int) -> bool, after: spec_fn(int) -> bool,
)
    requires
        depth >= 0,
        lra_formula_scoped(f, end),
        lra_no_bound_real_tp(f, before),
        forall|v: int| v >= 0 && v != depth && after(#[trigger] philly_tp_project(v, depth, slots)) ==> before(v),
    ensures lra_no_bound_real_tp(lra_subst_virtual_point(f, point, slots, depth), after),
    decreases f,
{
    match f {
        LraFormula::Atom(op, l, r) => {
            if let Some(LraLinearAtom::Unit(cmp, b)) = lra_extract_linear_atom(op, l, r, depth) {
                let projected = lra_rename_poly(b, |v: int| if v < depth { v } else { v + slots - 1 });
                match point {
                    LraVirtualPoint::Exact(_) => {},
                    _ => match cmp {
                        CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {
                            assert(lra_no_bound_real_tp(lra_subst_unit(cmp, point, projected, depth), after));
                        },
                    },
                }
            }
        },
        LraFormula::Tp(v) => {
            if v != depth {
                let projected = philly_tp_project(v, depth, slots);
                assert(!before(v));
                assert(!after(projected));
            }
        },
        LraFormula::Unary(LraUnary::ExAdom, p) => {
            let b = |v: int| v > 0 && before(v - 1);
            let a = |v: int| v > 0 && after(v - 1);
            assert forall|v: int| v >= 0 && v != depth + 1
                && a(#[trigger] philly_tp_project(v, depth + 1, slots)) implies b(v) by {
                if v == 0 {
                    assert(!a(0));
                } else {
                    let projected = philly_tp_project(v, depth + 1, slots);
                    assert(projected - 1 == philly_tp_project(v - 1, depth, slots));
                    assert(before(v - 1));
                }
            }
            lemma_philly_subst_tp(*p, point, slots, depth + 1, end + 1, b, a);
        },
        LraFormula::Unary(LraUnary::ExR, _) => {},
        LraFormula::Unary(_, p) => lemma_philly_subst_tp(*p, point, slots, depth, end, before, after),
        LraFormula::Binary(_, p, q) => {
            lemma_philly_subst_tp(*p, point, slots, depth, end, before, after);
            lemma_philly_subst_tp(*q, point, slots, depth, end, before, after);
        },
        _ => {},
    }
}

spec fn philly_slot_tp_mask(slots: nat, is_real: spec_fn(int) -> bool, v: int) -> bool {
    if slots == 0 { is_real(v) } else { v >= slots && is_real(v - slots) }
}

proof fn lemma_philly_bind_slots_tp(slots: nat, f: LraFormula, is_real: spec_fn(int) -> bool)
    requires lra_no_bound_real_tp(f, |v: int| philly_slot_tp_mask(slots, is_real, v)),
    ensures lra_no_bound_real_tp(lra_bind_active_slots(slots, f), is_real),
    decreases slots,
{
    if slots == 0 {
        lemma_philly_tp_mask_weaken(f, |v: int| philly_slot_tp_mask(slots, is_real, v), is_real);
    } else {
        let smaller = (slots - 1) as nat;
        let before = |v: int| philly_slot_tp_mask(slots, is_real, v);
        let target = |v: int| philly_slot_tp_mask(smaller, is_real, v);
        let after = |v: int| v > 0 && target(v - 1);
        assert forall|v: int| #[trigger] after(v) implies before(v) by {};
        lemma_philly_tp_mask_weaken(f, before, after);
        assert(lra_no_bound_real_tp(lra_ex_adom(f), target));
        lemma_philly_bind_slots_tp(smaller, lra_ex_adom(f), is_real);
    }
}

proof fn lemma_philly_disjoin_tp(fs: Seq<LraFormula>, is_real: spec_fn(int) -> bool)
    requires forall|i: int| 0 <= i < fs.len() ==> #[trigger] lra_no_bound_real_tp(fs[i], is_real),
    ensures lra_no_bound_real_tp(lra_disjoin(fs), is_real),
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(lra_no_bound_real_tp(fs[0], is_real));
        let tail = fs.drop_first();
        assert forall|i: int| 0 <= i < tail.len() implies #[trigger] lra_no_bound_real_tp(tail[i], is_real) by {
            assert(tail[i] == fs[i + 1]);
        }
        lemma_philly_disjoin_tp(tail, is_real);
    }
}

proof fn lemma_philly_candidate_tp(
    body: LraFormula, point: LraVirtualPoint, slots: nat, end: nat, is_real: spec_fn(int) -> bool,
)
    requires
        lra_formula_scoped(body, (end + 1) as int),
        lra_no_bound_real_tp(body, |v: int| v == 0 || (v > 0 && is_real(v - 1))),
    ensures lra_no_bound_real_tp(lra_bind_active_slots(slots, lra_subst_virtual_point(body, point, slots, 0)), is_real),
{
    let b = |v: int| v == 0 || (v > 0 && is_real(v - 1));
    let a = |v: int| philly_slot_tp_mask(slots, is_real, v);
    assert forall|v: int| v >= 0 && v != 0 && a(#[trigger] philly_tp_project(v, 0, slots)) implies b(v) by {};
    lemma_philly_subst_tp(body, point, slots, 0, (end + 1) as int, b, a);
    lemma_philly_bind_slots_tp(slots, lra_subst_virtual_point(body, point, slots, 0), is_real);
}

proof fn lemma_philly_elimination_tp(sep_tp: bool, f: LraFormula, is_real: spec_fn(int) -> bool, end: nat)
    requires
        lra_formula_scoped(f, (end + 1) as int),
        lra_no_bound_real_tp(f, |v: int| v == 0 || (v > 0 && is_real(v - 1))),
    ensures lra_no_bound_real_tp(lra_elim_one_ex_r(sep_tp, f), is_real),
{
    let body = lra_separate_db(f, 0, sep_tp);
    lemma_lra_separate_scoped(f, 0, (end + 1) as int, sep_tp);
    lemma_philly_separate_tp(f, 0, sep_tp, |v: int| v == 0 || (v > 0 && is_real(v - 1)));
    let templates = lra_collect_templates(body, 0);
    let nf = lra_subst_virtual_point(body, LraVirtualPoint::NegInf, 0, 0);
    let exact = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], false));
    let after = Seq::new(templates.len(), |i: int| lra_template_candidate(body, templates[i], true));
    let candidates = seq![nf] + exact + after;
    assert forall|i: int| 0 <= i < candidates.len() implies #[trigger] lra_no_bound_real_tp(candidates[i], is_real) by {
        if i == 0 {
            lemma_philly_candidate_tp(body, LraVirtualPoint::NegInf, 0, end, is_real);
            assert(candidates[i] == nf);
        } else {
            let late = i > templates.len();
            let j = if late { i - 1 - templates.len() } else { i - 1 };
            assert(0 <= j < templates.len());
            let t = templates[j];
            let point = if late { LraVirtualPoint::After(t.boundary) } else { LraVirtualPoint::Exact(t.boundary) };
            lemma_philly_candidate_tp(body, point, t.slots, end, is_real);
            assert(candidates[i] == lra_template_candidate(body, t, late));
        }
    }
    lemma_philly_disjoin_tp(candidates, is_real);
}

proof fn lemma_philly_collapse_tp(f: LraFormula, is_real: spec_fn(int) -> bool, end: nat)
    requires lra_no_bound_real_tp(f, is_real), lra_formula_scoped(f, end as int),
    ensures lra_no_bound_real_tp(lra_collapse_formula(false, f), is_real),
    decreases f,
{
    match f {
        LraFormula::Unary(LraUnary::ExR, p) => {
            let inner = |v: int| v == 0 || (v > 0 && is_real(v - 1));
            lemma_philly_collapse_tp(*p, inner, end + 1);
            lemma_lra_collapse_scoped(false, *p, end + 1);
            lemma_philly_elimination_tp(false, lra_collapse_formula(false, *p), is_real, end);
        },
        LraFormula::Unary(LraUnary::ExAdom, p) => {
            lemma_philly_collapse_tp(*p, |v: int| v > 0 && is_real(v - 1), end + 1);
        },
        LraFormula::Unary(_, p) => lemma_philly_collapse_tp(*p, is_real, end),
        LraFormula::Binary(_, p, q) => {
            lemma_philly_collapse_tp(*p, is_real, end);
            lemma_philly_collapse_tp(*q, is_real, end);
        },
        _ => {},
    }
}

spec fn philly_no_tp_target(f: LraFormula, target: int) -> bool
    decreases f,
{
    match f {
        LraFormula::Tp(v) => v != target,
        LraFormula::Unary(op, p) => philly_no_tp_target(
            *p, if op is ExAdom || op is ExR { lra_lift_target(target) } else { target },
        ),
        LraFormula::Binary(_, p, q) =>
            philly_no_tp_target(*p, target) && philly_no_tp_target(*q, target),
        _ => true,
    }
}

proof fn lemma_philly_no_tp_target_mask(f: LraFormula, target: int)
    requires lra_formula_no_ex_r(f), target >= 0,
    ensures philly_no_tp_target(f, target) == lra_no_bound_real_tp(f, |v: int| v == target),
    decreases f,
{
    match f {
        LraFormula::Unary(LraUnary::ExAdom, p) => {
            let lifted = |v: int| v == target + 1;
            let base = |v: int| v == target;
            let mask = |v: int| v > 0 && base(v - 1);
            lemma_philly_no_tp_target_mask(*p, target + 1);
            assert(philly_no_tp_target(f, target) == philly_no_tp_target(*p, target + 1));
            assert(lra_no_bound_real_tp(f, base) == lra_no_bound_real_tp(*p, mask));
            if lra_no_bound_real_tp(*p, mask) {
                lemma_philly_tp_mask_weaken(*p, mask, lifted);
            }
            if lra_no_bound_real_tp(*p, lifted) {
                lemma_philly_tp_mask_weaken(*p, lifted, mask);
            }
            assert(lra_no_bound_real_tp(*p, mask) == lra_no_bound_real_tp(*p, lifted));
        },
        LraFormula::Unary(_, p) => lemma_philly_no_tp_target_mask(*p, target),
        LraFormula::Binary(_, p, q) => {
            lemma_philly_no_tp_target_mask(*p, target);
            lemma_philly_no_tp_target_mask(*q, target);
        },
        _ => {},
    }
}

proof fn lemma_philly_separate_rel_no_tp_target(
    rel: Seq<char>, args: Seq<int>, target: int, n: nat,
)
    ensures philly_no_tp_target(lra_separate_rel(rel, args, target, n), target),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        if i >= args.len() || args[i] != target {
            lemma_philly_separate_rel_no_tp_target(rel, args, target, i as nat);
        } else {
            let lifted = Seq::new(args.len(), |j: int| if j == i { 0 } else { args[j] + 1 });
            let outer = lra_lift_target(target);
            let separated = lra_separate_rel(rel, lifted, outer, i as nat);
            lemma_philly_separate_rel_no_tp_target(rel, lifted, outer, i as nat);
            assert(philly_no_tp_target(lra_eq_vars(0, target + 1), outer));
            assert(philly_no_tp_target(lra_conj(lra_eq_vars(0, target + 1), separated), outer));
        }
    }
}

proof fn lemma_philly_separate_no_tp_target(f: LraFormula, target: int, sep_tp: bool)
    requires lra_formula_no_ex_r(f), target >= 0, sep_tp || philly_no_tp_target(f, target),
    ensures philly_no_tp_target(lra_separate_db(f, target, sep_tp), target),
    decreases f,
{
    match f {
        LraFormula::Rel(rel, args) => lemma_philly_separate_rel_no_tp_target(rel, args, target, args.len()),
        LraFormula::Tp(v) => {
            if v == target {
                assert(sep_tp);
                assert(philly_no_tp_target(LraFormula::Tp(0), target + 1));
                assert(philly_no_tp_target(lra_eq_vars(0, v + 1), target + 1));
                assert(philly_no_tp_target(lra_conj(lra_eq_vars(0, v + 1), LraFormula::Tp(0)), target + 1));
            }
        },
        LraFormula::Unary(LraUnary::ExAdom, p) => {
            lemma_philly_separate_no_tp_target(*p, target + 1, sep_tp);
        },
        LraFormula::Unary(_, p) => lemma_philly_separate_no_tp_target(*p, target, sep_tp),
        LraFormula::Binary(_, p, q) => {
            lemma_philly_separate_no_tp_target(*p, target, sep_tp);
            lemma_philly_separate_no_tp_target(*q, target, sep_tp);
        },
        _ => {},
    }
}
spec fn philly_active_values(values: Seq<real>, t: IndexedTrace, lo: int, hi: int) -> bool {
    forall|j: int| 0<=j<values.len() ==>
        crate::compiler::lra_eval_active_domain(t,#[trigger] values[j],lo,hi)
}

proof fn lemma_philly_bind_slots_eval(
    slots: nat,f: LraFormula,t: IndexedTrace,i: int,outer: Seq<real>,lo: int,hi: int,
)
    ensures philly_model_eval(lra_bind_active_slots(slots,f),t,i,outer,lo,hi) ==
        (exists|a: Seq<real>| a.len()==slots && #[trigger] philly_active_values(a,t,lo,hi)
            && philly_model_eval(f,t,i,a+outer,lo,hi)),
    decreases slots,
{
    use crate::compiler::lra_eval_active_domain;
    let bound = lra_bind_active_slots(slots,f);
    if slots==0 {
        let empty = Seq::<real>::empty();
        assert(empty+outer =~= outer);
        assert(philly_active_values(empty,t,lo,hi));
        assert forall|a: Seq<real>| a.len()==0 && #[trigger] philly_active_values(a,t,lo,hi)
            implies a+outer==outer by { assert(a =~= empty); }
    } else {
        let n = (slots-1) as nat;
        let inside = lra_ex_adom(f);
        lemma_philly_bind_slots_eval(n,inside,t,i,outer,lo,hi);
        if philly_model_eval(bound,t,i,outer,lo,hi) {
            let tail = choose|tail: Seq<real>| tail.len()==n && #[trigger] philly_active_values(tail,t,lo,hi)
                && philly_model_eval(inside,t,i,tail+outer,lo,hi);
            let x = choose|x: real| #![trigger Seq::<real>::empty().push(x)]
                lra_eval_active_domain(t,x,lo,hi) && philly_model_eval(f,t,i,seq![x]+(tail+outer),lo,hi);
            let full = seq![x]+tail;
            assert forall|j: int| 0<=j<full.len() implies lra_eval_active_domain(t,#[trigger] full[j],lo,hi) by {
                if j==0 { assert(full[j]==x); } else { assert(full[j]==tail[j-1]); }
            }
            assert(full+outer =~= seq![x]+(tail+outer));
            assert(philly_active_values(full,t,lo,hi));
        }
        if exists|a: Seq<real>| a.len()==slots && #[trigger] philly_active_values(a,t,lo,hi)
            && philly_model_eval(f,t,i,a+outer,lo,hi) {
            let a = choose|a: Seq<real>| a.len()==slots && #[trigger] philly_active_values(a,t,lo,hi)
                && philly_model_eval(f,t,i,a+outer,lo,hi);
            let tail = a.drop_first();
            let x = a[0];
            assert forall|j: int| 0<=j<tail.len() implies lra_eval_active_domain(t,#[trigger] tail[j],lo,hi) by {
                assert(tail[j]==a[j+1]);
            }
            assert(a+outer =~= seq![x]+(tail+outer));
            assert(lra_eval_active_domain(t,x,lo,hi));
            assert(philly_model_eval(inside,t,i,tail+outer,lo,hi));
            assert(philly_active_values(tail,t,lo,hi));
        }
    }
}

proof fn lemma_philly_disjoin_eval(
    fs: Seq<LraFormula>,t: IndexedTrace,i: int,env: Seq<real>,lo: int,hi: int,
)
    ensures philly_model_eval(lra_disjoin(fs),t,i,env,lo,hi) ==
        (exists|j: int| 0<=j<fs.len() && #[trigger] philly_model_eval(fs[j],t,i,env,lo,hi)),
    decreases fs.len(),
{
    let rest = fs.drop_first();
    if fs.len()>0 {
        lemma_philly_disjoin_eval(rest,t,i,env,lo,hi);
        assert(philly_model_eval(lra_disjoin(fs),t,i,env,lo,hi) ==
            (philly_model_eval(fs[0],t,i,env,lo,hi) ||
             philly_model_eval(lra_disjoin(rest),t,i,env,lo,hi)));
        if philly_model_eval(lra_disjoin(rest),t,i,env,lo,hi) {
            let j = choose|j: int| 0<=j<rest.len() && #[trigger] philly_model_eval(rest[j],t,i,env,lo,hi);
            assert(rest[j]==fs[j+1]);
            assert(philly_model_eval(fs[j+1],t,i,env,lo,hi));
        }
        assert forall|j: int| 0<=j<fs.len() && #[trigger] philly_model_eval(fs[j],t,i,env,lo,hi)
            implies philly_model_eval(lra_disjoin(fs),t,i,env,lo,hi) by {
            if j>0 {
                assert(rest[j-1]==fs[j]);
                assert(philly_model_eval(rest[j-1],t,i,env,lo,hi));
            }
        }
    }
}

proof fn lemma_philly_global_times(t: IndexedTrace)
    requires t.wf_spec(),lra_times_in_data_domain_spec(t),
    ensures philly_window_times_in_domain(t,0,t.ts_spec().len() as int),
{
    let n=t.ts_spec().len() as int;
    assert forall|j:int| #[trigger] crate::compiler::lra_eval_in_range(j,0,n)
        implies crate::compiler::lra_eval_active_domain(t,(t.base_idx_spec() as int+j) as real,0,n) by {
        let v = t.base_idx_spec() as int+j;
        assert(trace_active_domain_contains(t,(v,1)));
        let k = choose|k: int| 0<=k<t.snapshots_spec().len()
            && #[trigger] snapshot_contains_rat(t.snapshots_spec()[k],(v,1));
        assert((v as real)/(1real)==v as real) by(nonlinear_arith);
        assert(crate::trace::snapshot_contains_real(t.snapshots_spec()[k],v as real));
    }
}

spec fn philly_single_elimination_valid(
    sep_tp: bool, f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
) -> bool {
    lra_formula_scoped(f, (env.len() + 1) as int)
        && lra_formula_no_ex_r(f)
        && lra_formula_linear_at(f, 0)
        && (sep_tp ==> philly_window_times_in_domain(t, lo, hi))
        && (!sep_tp ==> philly_no_tp_target(f, 0))
        && 0 <= lo <= i < hi <= t.snapshots_spec().len()
}

spec fn philly_single_elimination_result(
    sep_tp: bool, f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
) -> bool {
    philly_model_eval(lra_elim_one_ex_r(sep_tp, f), t, i, env, lo, hi)
        == (exists|z: real| #![trigger Seq::<real>::empty().push(z)]
            philly_model_eval(f, t, i, seq![z] + env, lo, hi))
}

// The structural induction uses the single-binder theorem for the folded
// child at each real binder. Its premise is discharged by the caller.
spec fn philly_single_elimination_sound(sep_tp: bool) -> bool {
    forall|f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int|
        philly_single_elimination_valid(sep_tp, f, t, i, env, lo, hi)
            ==> #[trigger] philly_single_elimination_result(sep_tp, f, t, i, env, lo, hi)
}

#[verifier::spinoff_prover]
proof fn lemma_philly_collapse_eval(
    sep_tp: bool, f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires
        philly_single_elimination_sound(sep_tp),
        0 <= lo <= i < hi <= t.snapshots_spec().len(),
        lra_formula_scoped(f, env.len() as int)
            || (env.len() >= usize::MAX && lra_formula_indices_fit(f)),
        lra_formula_linear_at(f, -1),
        sep_tp ==> philly_window_times_in_domain(t, lo, hi),
        !sep_tp ==> lra_no_bound_real_tp(f, |v: int| false),
    ensures
        philly_model_eval(lra_collapse_formula(sep_tp, f), t, i, env, lo, hi)
            == philly_model_eval(f, t, i, env, lo, hi),
    decreases f,
{
    use crate::compiler::{lra_eval_in_range, lra_eval_tree, lra_formula_eval_tree};
    match f {
        LraFormula::Unary(op, p) => {
            let folded = lra_collapse_formula(sep_tp, *p);
            let before = lra_formula_eval_tree(*p);
            let after = lra_formula_eval_tree(folded);
            let empty = |v: int| false;
            match op {
                LraUnary::Neg => lemma_philly_collapse_eval(sep_tp, *p, t, i, env, lo, hi),
                LraUnary::Prev(_) => {
                    if lo < i { lemma_philly_collapse_eval(sep_tp, *p, t, i - 1, env, lo, hi); }
                },
                LraUnary::Next(_) => {
                    if i + 1 < hi { lemma_philly_collapse_eval(sep_tp, *p, t, i + 1, env, lo, hi); }
                },
                LraUnary::Once(_) | LraUnary::Eventually(_) => {
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi implies
                        lra_eval_tree(before, t, j, env, lo, hi) == lra_eval_tree(after, t, j, env, lo, hi) by {
                        lemma_philly_collapse_eval(sep_tp, *p, t, j, env, lo, hi);
                    }
                },
                LraUnary::ExAdom | LraUnary::ExR => {
                    let end = env.len() + 1;
                    if !lra_formula_scoped(f, env.len() as int) {
                        lemma_philly_max_scope(*p, end as int);
                    }
                    assert(lra_formula_scoped(*p, end as int));
                    let mask = if op is ExR {
                        |v: int| v == 0 || (v > 0 && empty(v - 1))
                    } else {
                        |v: int| v > 0 && empty(v - 1)
                    };
                    if !sep_tp {
                        assert(lra_no_bound_real_tp(*p, mask));
                        lemma_philly_tp_mask_weaken(*p, mask, empty);
                    }
                    assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                        lra_eval_tree(before, t, i, seq![a] + env, lo, hi)
                            == lra_eval_tree(after, t, i, seq![a] + env, lo, hi) by {
                        let extended = seq![a] + env;
                        assert(extended.len() == end);
                        lemma_philly_collapse_eval(sep_tp, *p, t, i, extended, lo, hi);
                    }
                    if op is ExR {
                        lemma_lra_collapse_no_ex_r(sep_tp, *p);
                        lemma_lra_collapse_scoped(sep_tp, *p, end);
                        lemma_philly_collapse_linear(*p, 0, sep_tp, end);
                        if !sep_tp {
                            lemma_philly_collapse_tp(*p, mask, end);
                            let here = |v: int| v == 0;
                            lemma_philly_tp_mask_weaken(folded, mask, here);
                            lemma_philly_no_tp_target_mask(folded, 0);
                        }
                        assert(philly_single_elimination_valid(sep_tp, folded, t, i, env, lo, hi));
                        assert(philly_single_elimination_result(sep_tp, folded, t, i, env, lo, hi));
                    }
                },
            }
        },
        LraFormula::Binary(op, p, q) => {
            let before_p = lra_formula_eval_tree(*p);
            let before_q = lra_formula_eval_tree(*q);
            let after_p = lra_formula_eval_tree(lra_collapse_formula(sep_tp, *p));
            let after_q = lra_formula_eval_tree(lra_collapse_formula(sep_tp, *q));
            match op {
                LraBinary::Conj | LraBinary::Disj => {
                    lemma_philly_collapse_eval(sep_tp, *p, t, i, env, lo, hi);
                    lemma_philly_collapse_eval(sep_tp, *q, t, i, env, lo, hi);
                },
                LraBinary::Since(_) | LraBinary::Until(_) => {
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi implies
                        lra_eval_tree(before_q, t, j, env, lo, hi) == lra_eval_tree(after_q, t, j, env, lo, hi) by {
                        lemma_philly_collapse_eval(sep_tp, *q, t, j, env, lo, hi);
                    }
                    assert forall|j: int| #[trigger] lra_eval_in_range(j, lo, hi) implies
                        lra_eval_tree(before_p, t, j, env, lo, hi) == lra_eval_tree(after_p, t, j, env, lo, hi) by {
                        lemma_philly_collapse_eval(sep_tp, *p, t, j, env, lo, hi);
                    }
                },
            }
        },
        _ => {},
    }
}

proof fn lemma_philly_collapse_sound(
    sep_tp: bool, f: CoreFormula, p: CoreFormula, t: IndexedTrace, i: usize, env: Seq<ExactRat>,
)
    requires
        philly_single_elimination_sound(sep_tp),
        has_linear_ex_r_targets_spec(f),
        sep_tp || has_no_bound_real_lra_tp_spec(f),
        lra_formula_view(p) == rqc_collapse_lra_philly_spec(sep_tp,f),
    ensures lra_collapse_sound_spec(sep_tp,f,p,t,i,env),
{
    if t.wf_spec() && i<t.ts_spec().len() && env_rat_wf(env)
        && core_formula_min_env_spec(f)<=env.len()
        && (!sep_tp || lra_times_in_data_domain_spec(t)) {
        let v = lra_formula_view(f);
        let e = crate::compiler::core_lra_real_env(env);
        lemma_lra_view_fits(f);
        if e.len()<usize::MAX {
            lemma_lra_formula_need_scoped(v,0,e.len(),usize::MAX as nat);
        }
        if sep_tp { lemma_philly_global_times(t); }
        lemma_philly_collapse_eval(sep_tp,v,t,i as int,e,0,t.ts_spec().len() as int);
    }
}

proof fn lemma_philly_constant_eval(p: LraPoly, env: Seq<real>)
    ensures lra_poly_constant(p).is_some() ==> crate::compiler::lra_real_poly_eval(p,env)==lra_poly_constant(p),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_constant_eval(*l,env);
            lemma_philly_constant_eval(*r,env);
        },
        _ => {},
    }
}

proof fn lemma_philly_poly_extract_eval(p: LraPoly, env: Seq<real>, target: int)
    requires 0<=target<env.len(), lra_poly_scoped(p,env.len() as int), lra_poly_wf(p),
    ensures match lra_extract_linear_poly(p,target) {
        Some((k,remainder)) => {
            let rem = crate::compiler::lra_real_poly_eval(remainder,env);
            rem.is_some() && crate::compiler::lra_real_poly_eval(p,env)==Some(k*env[target]+rem.unwrap())
        },
        _ => true,
    },
    decreases p,
{
    use crate::compiler::lra_real_poly_eval;
    reveal_with_fuel(lra_real_poly_eval,3);
    let x = env[target];
    let ok = |q: LraPoly| match lra_extract_linear_poly(q,target) {
        Some((k,r)) => lra_real_poly_eval(r,env).is_some()
            && lra_real_poly_eval(q,env)==Some(k*x+lra_real_poly_eval(r,env).unwrap()),
        _ => true,
    };
    assert(0real*x==0real) by (nonlinear_arith);
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_poly_extract_eval(*l,env,target);
            lemma_philly_poly_extract_eval(*r,env,target);
            if let (Some((a,u)),Some((b,v))) = (lra_extract_linear_poly(*l,target),lra_extract_linear_poly(*r,target)) {
                let lhs = lra_real_poly_eval(u,env).unwrap();
                let rhs = lra_real_poly_eval(v,env).unwrap();
                match p {
                    LraPoly::Add(_,_) => {
                        assert((a+b)*x+(lhs+rhs)==(a*x+lhs)+(b*x+rhs)) by (nonlinear_arith);
                    },
                    LraPoly::Sub(_,_) => {
                        assert((a-b)*x+(lhs-rhs)==(a*x+lhs)-(b*x+rhs)) by (nonlinear_arith);
                    },
                    LraPoly::Mul(_,_) => {
                        lemma_philly_constant_eval(u,env);
                        lemma_philly_constant_eval(v,env);
                        if a==0real && b==0real {
                            assert(0real*x+lhs*rhs==(0real*x+lhs)*(0real*x+rhs)) by (nonlinear_arith);
                        } else if a==0real {
                            assert((lhs*b)*x+lhs*rhs==(0real*x+lhs)*(b*x+rhs)) by (nonlinear_arith);
                        } else if b==0real {
                            assert((a*rhs)*x+lhs*rhs==(a*x+lhs)*(0real*x+rhs)) by (nonlinear_arith);
                        }
                    },
                    _ => {},
                }
            }
            assert(ok(p));
        },
        LraPoly::Var(v) => {
            if v==target {
                assert(1real*x+0real==x) by (nonlinear_arith);
            } else {
                assert(0real*x+env[v]==env[v]) by (nonlinear_arith);
            }
            assert(ok(p));
        },
        LraPoly::Const(r) => {
            assert(0real*x+r==r) by (nonlinear_arith);
            assert(ok(p));
        },
        LraPoly::MalformedConst => {},
    }
}

proof fn lemma_philly_poly_rename_eval(
    p: LraPoly, rename: spec_fn(int) -> int, target: int, env: Seq<real>, renamed_env: Seq<real>,
)
    requires
        lra_poly_no_target(p,target),
        lra_poly_scoped(p,env.len() as int),
        forall|v: int| 0<=v<env.len() && v!=target ==>
            0<=#[trigger] rename(v)<renamed_env.len() && renamed_env[rename(v)]==env[v],
    ensures crate::compiler::lra_real_poly_eval(p,env)
        == crate::compiler::lra_real_poly_eval(lra_rename_poly(p,rename),renamed_env),
    decreases p,
{
    use crate::compiler::lra_real_poly_eval;
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_poly_rename_eval(*l,rename,target,env,renamed_env);
            lemma_philly_poly_rename_eval(*r,rename,target,env,renamed_env);
        },
        LraPoly::Var(v) => { assert(0<=rename(v)<renamed_env.len()); },
        _ => {},
    }
}

proof fn lemma_philly_poly_eval_defined(p: LraPoly, env: Seq<real>)
    requires lra_poly_wf(p), lra_poly_scoped(p,env.len() as int),
    ensures crate::compiler::lra_real_poly_eval(p,env).is_some(),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_poly_eval_defined(*l,env);
            lemma_philly_poly_eval_defined(*r,env);
        },
        _ => {},
    }
}

proof fn lemma_philly_scaled_cmp(op: CmpOp, x: real, a: real,b: real, l: real,r: real)
    ensures
        if a==b {
            crate::compiler::lra_real_cmp(op,a*x+l,b*x+r)==crate::compiler::lra_real_cmp(op,l,r)
        } else {
            crate::compiler::lra_real_cmp(op,a*x+l,b*x+r)
              == crate::compiler::lra_real_cmp(if a>b {op} else {op.rev_spec()},x,(1real/(a-b))*(r-l))
        },
{
    let p = a*x+l;
    let q = b*x+r;
    let k = a-b;
    if k==0real {
        assert((p<q)==(l<r) && (p==q)==(l==r)) by (nonlinear_arith) requires a==b,p==a*x+l,q==b*x+r;
    } else {
        let c = (1real/k)*(r-l);
        assert(k*c==r-l) by (nonlinear_arith) requires k!=0real,c==(1real/k)*(r-l);
        assert(p-q==k*(x-c)) by (nonlinear_arith) requires k*c==r-l,p==a*x+l,q==b*x+r,k==a-b;
        if k>0real {
            assert((p<q)==(x<c) && (p==q)==(x==c)) by (nonlinear_arith)
                requires p-q==k*(x-c), k>0real;
        } else {
            assert((p<q)==(c<x) && (p==q)==(x==c)) by (nonlinear_arith)
                requires p-q==k*(x-c), k<0real;
        }
    }
    match op { CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {} }
}

proof fn lemma_philly_atom_extract_eval(
    op: CmpOp, l: LraPoly, r: LraPoly, target: int, env: Seq<real>,
    t: IndexedTrace,i: int,lo: int,hi: int,
)
    requires 0<=target<env.len(), lra_poly_scoped(l,env.len() as int), lra_poly_scoped(r,env.len() as int),
        lra_poly_wf(l), lra_poly_wf(r),
    ensures match lra_extract_linear_atom(op,l,r,target) {
        Some(LraLinearAtom::Free(cmp,a,b)) =>
            philly_model_eval(LraFormula::Atom(op,l,r),t,i,env,lo,hi)
                == philly_model_eval(LraFormula::Atom(cmp,a,b),t,i,env,lo,hi),
        Some(LraLinearAtom::Unit(cmp,c)) => {
            let at = crate::compiler::lra_real_poly_eval(c,env);
            at.is_some()
            && philly_model_eval(LraFormula::Atom(op,l,r),t,i,env,lo,hi)
                == crate::compiler::lra_real_cmp(cmp,env[target],at.unwrap())
        },
        _ => true,
    },
{
    use crate::compiler::lra_real_poly_eval;
    lemma_philly_poly_extract_eval(l,env,target);
    lemma_philly_poly_extract_eval(r,env,target);
    if let (Some((a,u)),Some((b,v))) = (lra_extract_linear_poly(l,target),lra_extract_linear_poly(r,target)) {
        let lhs = lra_real_poly_eval(u,env).unwrap();
        let rhs = lra_real_poly_eval(v,env).unwrap();
        lemma_philly_scaled_cmp(op,env[target],a,b,lhs,rhs);
        reveal_with_fuel(lra_real_poly_eval,3);
    }
}

proof fn lemma_philly_cut_extremum(cuts: Set<real>, least: bool) -> (extreme: real)
    requires cuts.len()>0,
    ensures cuts.contains(extreme),
        forall|x: real| #[trigger] cuts.contains(x) ==>
            if least { extreme<=x } else { x<=extreme },
    decreases cuts.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    let v = cuts.choose();
    let rest = cuts.remove(v);
    if rest.len()==0 {
        assert forall|x: real| #[trigger] cuts.contains(x) implies x==v by {
            if x!=v {
                assert(rest.contains(x));
                assert(rest.len()>0);
            }
        }
        v
    } else {
        let w = lemma_philly_cut_extremum(rest,least);
        let extreme = if (least && v<=w) || (!least && w<=v) {v} else {w};
        assert forall|x: real| #[trigger] cuts.contains(x) implies
            if least {extreme<=x} else {x<=extreme} by {
            if x!=v {
                assert(rest.contains(x));
            }
        }
        extreme
    }
}

proof fn lemma_philly_cut_below_all(cuts: Set<real>) -> (z: real)
    ensures forall|x: real| #[trigger] cuts.contains(x) ==> z<x,
{
    broadcast use vstd::set::group_set_lemmas;
    if cuts.len()==0 {
        assert forall|x: real| #[trigger] cuts.contains(x) implies false by {
            assert(cuts.len()>0);
        }
        0real
    } else {
        let m = lemma_philly_cut_extremum(cuts,true);
        m-1real
    }
}

proof fn lemma_philly_cut_between(cuts: Set<real>, b: real) -> (z: real)
    ensures b<z, forall|x: real| #[trigger] cuts.contains(x) && b<x ==> z<x,
{
    broadcast use vstd::set::group_set_lemmas;
    let above = cuts.filter(|x: real| b<x);
    if above.len()==0 {
        assert forall|x: real| #[trigger] cuts.contains(x) && b<x implies false by {
            assert(above.contains(x));
            assert(above.len()>0);
        }
        b+1real
    } else {
        let next = lemma_philly_cut_extremum(above,true);
        assert(b<next);
        let middle = (b+next)/2real;
        assert(b<middle<next) by (nonlinear_arith) requires b<next,middle==(b+next)/2real;
        assert forall|x: real| #[trigger] cuts.contains(x) && b<x implies middle<x by {
            assert(above.contains(x));
        }
        middle
    }
}

proof fn lemma_philly_cut_cell(cuts: Set<real>, z: real) -> (before: Option<real>)
    ensures match before {
        None => forall|x: real| #[trigger] cuts.contains(x) ==> z<x,
        Some(b) => cuts.contains(b) && b<=z &&
            (forall|x: real| #[trigger] cuts.contains(x) && b<x ==> z<x),
    },
{
    broadcast use vstd::set::group_set_lemmas;
    let below = cuts.filter(|x: real| x<=z);
    if below.len()==0 {
        assert forall|x: real| #[trigger] cuts.contains(x) implies z<x by {
            if x<=z {
                assert(below.contains(x));
                assert(below.len()>0);
            }
        }
        None
    } else {
        let b = lemma_philly_cut_extremum(below,false);
        assert(cuts.contains(b) && b<=z);
        assert forall|x: real| #[trigger] cuts.contains(x) && b<x implies z<x by {
            if x<=z {
                assert(below.contains(x));
                assert(x<=b);
            }
        }
        Some(b)
    }
}

spec fn philly_no_relation_target(f: LraFormula, target: int) -> bool
    decreases f,
{
    match f {
        LraFormula::Rel(_,args) => !args.contains(target),
        LraFormula::Unary(op,p) => philly_no_relation_target(*p,if op is ExAdom || op is ExR {target+1} else {target}),
        LraFormula::Binary(_,p,q) => philly_no_relation_target(*p,target) && philly_no_relation_target(*q,target),
        _ => true,
    }
}

proof fn lemma_philly_relation_clear_target(rel: Seq<char>, args: Seq<int>, d: int, n: nat)
    requires d>=0, n<=args.len(), forall|i: int| n<=i<args.len() ==> #[trigger] args[i]!=d,
    ensures philly_no_relation_target(lra_separate_rel(rel,args,d,n),d),
    decreases n,
{
    if n==0 {
        assert(!args.contains(d));
    } else {
        let i = n-1;
        if args[i]!=d {
            assert forall|j: int| i<=j<args.len() implies #[trigger] args[j]!=d by {}
            lemma_philly_relation_clear_target(rel,args,d,i as nat);
        } else {
            let lifted = Seq::new(args.len(),|j: int| if j==i {0} else {args[j]+1});
            assert forall|j: int| i<=j<lifted.len() implies #[trigger] lifted[j]!=d+1 by {}
            lemma_philly_relation_clear_target(rel,lifted,d+1,i as nat);
            reveal_with_fuel(philly_no_relation_target,4);
        }
    }
}

proof fn lemma_philly_no_relation_target(f: LraFormula, d: int, sep_tp: bool)
    requires d>=0,
    ensures philly_no_relation_target(lra_separate_db(f,d,sep_tp),d),
    decreases f,
{
    match f {
        LraFormula::Rel(rel,args) => lemma_philly_relation_clear_target(rel,args,d,args.len()),
        LraFormula::Tp(_) => { reveal_with_fuel(philly_no_relation_target,4); },
        LraFormula::Unary(op,p) => {
            lemma_philly_no_relation_target(*p,if op is ExAdom || op is ExR {d+1} else {d},sep_tp);
            match op { LraUnary::Neg | LraUnary::Prev(_) | LraUnary::Next(_) | LraUnary::Once(_)
                | LraUnary::Eventually(_) | LraUnary::ExAdom | LraUnary::ExR => {} }
        },
        LraFormula::Binary(op,p,q) => {
            lemma_philly_no_relation_target(*p,d,sep_tp);
            lemma_philly_no_relation_target(*q,d,sep_tp);
            match op { LraBinary::Conj | LraBinary::Disj | LraBinary::Since(_) | LraBinary::Until(_) => {} }
        },
        _ => {},
    }
}

spec fn philly_template_value(template: LraTemplate, assignment: Seq<real>, outer: Seq<real>) -> Option<real> {
    crate::compiler::lra_real_poly_eval(template.boundary,assignment+outer)
}

spec fn philly_covers_templates(
    f: LraFormula, depth: nat, outer: Seq<real>, t: IndexedTrace, lo: int, hi: int, cuts: Set<real>,
) -> bool {
    let ts = lra_collect_templates(f,depth);
    forall|i: int, a: Seq<real>| 0<=i<ts.len() && a.len()==ts[i].slots && philly_active_values(a,t,lo,hi)
        && #[trigger] philly_template_value(ts[i],a,outer).is_some()
        ==> cuts.contains(philly_template_value(ts[i],a,outer).unwrap())
}

spec fn philly_insert_target(local: Seq<real>, outer: Seq<real>, z: real) -> Seq<real> {
    local.push(z)+outer
}

spec fn philly_copy_params(local: Seq<real>, slots: Seq<real>, outer: Seq<real>) -> Seq<real> {
    local+slots+outer
}

spec fn philly_point_in_cell(
    point: LraVirtualPoint, slots: Seq<real>, outer: Seq<real>, cuts: Set<real>, z: real,
) -> bool {
    match point {
        LraVirtualPoint::NegInf => forall|c: real| #[trigger] cuts.contains(c) ==> z<c,
        LraVirtualPoint::Exact(p) => crate::compiler::lra_real_poly_eval(p,slots+outer)==Some(z),
        LraVirtualPoint::After(p) => {
            let at = crate::compiler::lra_real_poly_eval(p,slots+outer);
            at.is_some() && at.unwrap()<z
                && forall|c: real| #[trigger] cuts.contains(c) && at.unwrap()<c ==> z<c
        },
    }
}

proof fn lemma_philly_proj_env(local: Seq<real>,slots: Seq<real>,outer: Seq<real>,z: real,project: spec_fn(int)->int)
    requires project==(|v: int| if v<local.len() {v} else {v+slots.len()-1}),
    ensures
        forall|v: int| #![trigger project(v)] 0<=v<philly_insert_target(local,outer,z).len() && v!=local.len() ==> {
            let idx=project(v);
            let dst=philly_copy_params(local,slots,outer);
            0<=idx<dst.len() && dst[idx]==philly_insert_target(local,outer,z)[v]
        },
{
    let d=local.len();
    let src=philly_insert_target(local,outer,z);
    let dst=philly_copy_params(local,slots,outer);
    assert forall|v: int| 0<=v<src.len() && v!=d implies
        0<=#[trigger] project(v)<dst.len() && dst[project(v)]==src[v] by {
        if v<d {
            assert(src[v]==local[v]);
            assert(dst[v]==local[v]);
        } else {
            assert(src[v]==outer[v-d-1]);
            assert(dst[project(v)]==outer[v-d-1]);
        }
    }
}

proof fn lemma_philly_local_boundary(p: LraPoly,local: Seq<real>, outer: Seq<real>, z: real)
    requires lra_poly_scoped(p,philly_insert_target(local,outer,z).len() as int),
        lra_poly_no_target(p,local.len() as int),
    ensures
        crate::compiler::lra_real_poly_eval(p,philly_insert_target(local,outer,z))
            == crate::compiler::lra_real_poly_eval(
                lra_rename_poly(p,|v: int| if v<local.len() {local.len()-1-v} else {v-1}),
                local.reverse()+outer),
{
    let d=local.len();
    let src=philly_insert_target(local,outer,z);
    let dst=local.reverse()+outer;
    let rename=|v: int| if v<d {d-1-v} else {v-1};
    assert forall|v: int| 0<=v<src.len() && v!=d implies
        0<=#[trigger] rename(v)<dst.len() && dst[rename(v)]==src[v] by {
        if v<d {
            assert(src[v]==local[v]);
            assert(local.reverse()[rename(v)]==local[v]);
        } else {
            assert(src[v]==outer[v-d-1]);
            assert(dst[rename(v)]==outer[v-d-1]);
        }
    }
    lemma_philly_poly_rename_eval(p,rename,d as int,src,dst);
}

proof fn lemma_philly_poly_lift_eval(p: LraPoly, local: Seq<real>, rest: Seq<real>)
    requires lra_poly_scoped(p,rest.len() as int),
    ensures crate::compiler::lra_real_poly_eval(p,rest)
        == crate::compiler::lra_real_poly_eval(lra_rename_poly(p,|v: int| v+local.len()),local+rest),
    decreases p,
{
    match p {
        LraPoly::Var(v) => { assert((local+rest)[v+local.len()]==rest[v]); },
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_poly_lift_eval(*l,local,rest);
            lemma_philly_poly_lift_eval(*r,local,rest);
        },
        _ => {},
    }
}

proof fn lemma_philly_extract_implies_poly_wf(p: LraPoly,target: int)
    requires lra_extract_linear_poly(p,target).is_some(),
    ensures lra_poly_wf(p),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_philly_extract_implies_poly_wf(*l,target);
            lemma_philly_extract_implies_poly_wf(*r,target);
        },
        _ => {},
    }
}

proof fn lemma_philly_unit_subst_eval(
    op: CmpOp, point: LraVirtualPoint, bound: LraPoly,
    local: Seq<real>, slots: Seq<real>, outer: Seq<real>, cuts: Set<real>,
    z: real, b: real, t: IndexedTrace,i: int,lo: int,hi: int,
)
    requires
        philly_point_in_cell(point,slots,outer,cuts,z), cuts.contains(b),
        crate::compiler::lra_real_poly_eval(bound,philly_copy_params(local,slots,outer))==Some(b),
        match point {
            LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => lra_poly_scoped(p,(slots.len()+outer.len()) as int),
            _ => true,
        },
    ensures
        philly_model_eval(lra_subst_unit(op,point,bound,local.len() as int),t,i,philly_copy_params(local,slots,outer),lo,hi)
            == crate::compiler::lra_real_cmp(op,z,b),
{
    use crate::compiler::lra_real_poly_eval;
    let dst = philly_copy_params(local,slots,outer);
    assert(dst =~= local+(slots+outer));
    match point {
        LraVirtualPoint::NegInf => { assert(z<b); },
        LraVirtualPoint::Exact(p) => {
            lemma_philly_poly_lift_eval(p,local,slots+outer);
            assert(lra_real_poly_eval(lra_rename_poly(p,|v: int| v+local.len()),dst)==Some(z));
        },
        LraVirtualPoint::After(p) => {
            lemma_philly_poly_lift_eval(p,local,slots+outer);
            let at = lra_real_poly_eval(p,slots+outer).unwrap();
            assert(lra_real_poly_eval(lra_rename_poly(p,|v: int| v+local.len()),dst)==Some(at));
            if at<b { assert(z<b); } else { assert(b<z); }
        },
    }
    reveal_with_fuel(lra_real_poly_eval,2);
    match op { CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {} }
}

proof fn lemma_philly_atom_subst_eval(
    op: CmpOp, l: LraPoly, r: LraPoly, point: LraVirtualPoint,
    local: Seq<real>, slots: Seq<real>, outer: Seq<real>, cuts: Set<real>,
    z: real, t: IndexedTrace,i: int,lo: int,hi: int,
)
    requires
        lra_formula_scoped(LraFormula::Atom(op,l,r),(local.len()+outer.len()+1) as int),
        lra_extract_linear_atom(op,l,r,local.len() as int).is_some(),
        philly_covers_templates(LraFormula::Atom(op,l,r),local.len(),outer,t,lo,hi,cuts),
        philly_point_in_cell(point,slots,outer,cuts,z), philly_active_values(local,t,lo,hi),
        match point {
            LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => lra_poly_scoped(p,(slots.len()+outer.len()) as int),
            _ => true,
        },
    ensures
        philly_model_eval(lra_subst_virtual_point(LraFormula::Atom(op,l,r),point,slots.len(),local.len() as int),
            t,i,philly_copy_params(local,slots,outer),lo,hi)
        == philly_model_eval(LraFormula::Atom(op,l,r),t,i,philly_insert_target(local,outer,z),lo,hi),
{
    use crate::compiler::lra_real_poly_eval;
    let f = LraFormula::Atom(op,l,r);
    let d = local.len();
    let src = philly_insert_target(local,outer,z);
    let dst = philly_copy_params(local,slots,outer);
    let project = |v: int| if v<d {v} else {v+slots.len()-1};
    assert(src[d as int]==z);
    lemma_philly_proj_env(local,slots,outer,z,project);
    lemma_philly_extract_implies_poly_wf(l,d as int);
    lemma_philly_extract_implies_poly_wf(r,d as int);
    lemma_philly_atom_extract_eval(op,l,r,d as int,src,t,i,lo,hi);
    lemma_lra_extract_atom_scoped(op,l,r,d as int,src.len() as int);
    match lra_extract_linear_atom(op,l,r,d as int).unwrap() {
        LraLinearAtom::Free(cmp,a,b) => {
            lemma_philly_poly_rename_eval(a,project,d as int,src,dst);
            lemma_philly_poly_rename_eval(b,project,d as int,src,dst);
        },
        LraLinearAtom::Unit(cmp,b) => {
            let at=lra_real_poly_eval(b,src).unwrap();
            let q=lra_rename_poly(b,project);
            lemma_philly_poly_rename_eval(b,project,d as int,src,dst);
            lemma_philly_local_boundary(b,local,outer,z);
            let values = local.reverse();
            assert(values.len()==d);
            assert forall|i: int| 0<=i<values.len() implies
                crate::compiler::lra_eval_active_domain(t,#[trigger] values[i],lo,hi) by {
                assert(values[i]==local[d-1-i]);
            }
            let ts = lra_collect_templates(f,d);
            assert(ts.len()==1);
            let tp = ts[0];
            assert(tp.slots==d);
            assert(philly_template_value(tp,values,outer)==Some(at));
            assert(cuts.contains(at));
            lemma_philly_unit_subst_eval(cmp,point,q,local,slots,outer,cuts,z,at,t,i,lo,hi);
        },
    }
}


#[verifier::spinoff_prover]
proof fn lemma_philly_subst_eval(
    f: LraFormula, point: LraVirtualPoint, local: Seq<real>, slots: Seq<real>, outer: Seq<real>,
    cuts: Set<real>, z: real, t: IndexedTrace,i: int,lo: int,hi: int,
)
    requires
        0<=lo<=i<hi<=t.snapshots_spec().len(),
        lra_formula_no_ex_r(f), lra_formula_linear_at(f,local.len() as int),
        philly_no_relation_target(f,local.len() as int), philly_no_tp_target(f,local.len() as int),
        lra_formula_scoped(f,(local.len()+outer.len()+1) as int),
        philly_covers_templates(f,local.len(),outer,t,lo,hi,cuts),
        philly_point_in_cell(point,slots,outer,cuts,z), philly_active_values(local,t,lo,hi),
        match point {
            LraVirtualPoint::Exact(p) | LraVirtualPoint::After(p) => lra_poly_scoped(p,(slots.len()+outer.len()) as int),
            _ => true,
        },
    ensures
        philly_model_eval(lra_subst_virtual_point(f,point,slots.len(),local.len() as int),
            t,i,philly_copy_params(local,slots,outer),lo,hi)
        == philly_model_eval(f,t,i,philly_insert_target(local,outer,z),lo,hi),
    decreases f,
{
    use crate::compiler::{lra_formula_eval_tree,lra_eval_tree,lra_eval_active_domain,lra_eval_in_range};
    let d=local.len();
    let src=philly_insert_target(local,outer,z);
    let dst=philly_copy_params(local,slots,outer);
    let project=|v: int| if v<d {v} else {v+slots.len()-1};
    let changed=lra_subst_virtual_point(f,point,slots.len(),d as int);
    match f {
        LraFormula::Atom(op,l,r) => lemma_philly_atom_subst_eval(op,l,r,point,local,slots,outer,cuts,z,t,i,lo,hi),
        LraFormula::Tp(v) => {
            lemma_philly_proj_env(local,slots,outer,z,project);
            assert(v!=d);
            assert(0<=project(v)<dst.len() && dst[project(v)]==src[v]);
        },
        LraFormula::Rel(rel,args) => {
            let renamed=Seq::new(args.len(),|i: int| project(args[i]));
            lemma_philly_proj_env(local,slots,outer,z,project);
            assert forall|i: int| 0<=i<renamed.len() implies 0<=#[trigger] renamed[i]<dst.len() by {
                assert(args[i]!=d);
                assert(0<=project(args[i])<dst.len());
            }
            lemma_philly_relation_eval(rel,args,t,i,src,lo,hi);
            lemma_philly_relation_eval(rel,renamed,t,i,dst,lo,hi);
            assert(philly_arg_values(args,src) =~= philly_arg_values(renamed,dst));
        },
        LraFormula::Unary(op,p) => {
            let at = if op is ExAdom {d+1} else {d};
            let after = lra_subst_virtual_point(*p,point,slots.len(),at as int);
            assert(lra_collect_templates(f,d)==lra_collect_templates(*p,at));
            assert(philly_covers_templates(*p,at,outer,t,lo,hi,cuts));
            match op {
                LraUnary::Neg => lemma_philly_subst_eval(*p,point,local,slots,outer,cuts,z,t,i,lo,hi),
                LraUnary::Prev(_) => { if lo<i { lemma_philly_subst_eval(*p,point,local,slots,outer,cuts,z,t,i-1,lo,hi); } },
                LraUnary::Next(_) => { if i+1<hi { lemma_philly_subst_eval(*p,point,local,slots,outer,cuts,z,t,i+1,lo,hi); } },
                LraUnary::Once(_) | LraUnary::Eventually(_) => {
                    let ls = lra_formula_eval_tree(*p);
                    let rs = lra_formula_eval_tree(after);
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo<=j<hi implies
                        lra_eval_tree(ls,t,j,src,lo,hi)==lra_eval_tree(rs,t,j,dst,lo,hi) by {
                        lemma_philly_subst_eval(*p,point,local,slots,outer,cuts,z,t,j,lo,hi);
                    }
                },
                LraUnary::ExAdom => {
                    let ls = lra_formula_eval_tree(*p);
                    let rs = lra_formula_eval_tree(after);
                    assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                        lra_eval_active_domain(t,a,lo,hi) ==>
                        lra_eval_tree(ls,t,i,seq![a]+src,lo,hi)==lra_eval_tree(rs,t,i,seq![a]+dst,lo,hi) by {
                        if lra_eval_active_domain(t,a,lo,hi) {
                            let next=seq![a]+local;
                            assert forall|j: int| 0<=j<next.len() implies
                                lra_eval_active_domain(t,#[trigger] next[j],lo,hi) by {
                                if j>0 { assert(next[j]==local[j-1]); }
                            }
                            assert(philly_insert_target(next,outer,z) =~= seq![a]+src);
                            assert(philly_copy_params(next,slots,outer) =~= seq![a]+dst);
                            lemma_philly_subst_eval(*p,point,next,slots,outer,cuts,z,t,i,lo,hi);
                        }
                    }
                },
                LraUnary::ExR => {},
            }
        },
        LraFormula::Binary(op,p,q) => {
            let ap = lra_formula_eval_tree(lra_subst_virtual_point(*p,point,slots.len(),d as int));
            let aq = lra_formula_eval_tree(lra_subst_virtual_point(*q,point,slots.len(),d as int));
            let bp = lra_formula_eval_tree(*p);
            let bq = lra_formula_eval_tree(*q);
            let ls = lra_collect_templates(*p,d);
            let rs = lra_collect_templates(*q,d);
            let all = lra_collect_templates(f,d);
            assert(all==ls+rs);
            assert forall|i: int,a: Seq<real>| 0<=i<ls.len() && a.len()==ls[i].slots
                && philly_active_values(a,t,lo,hi) && #[trigger] philly_template_value(ls[i],a,outer).is_some()
                implies cuts.contains(philly_template_value(ls[i],a,outer).unwrap()) by {
                    assert(all[i]==ls[i]);
                    assert(philly_template_value(all[i],a,outer)==philly_template_value(ls[i],a,outer));
                }
            assert forall|i: int,a: Seq<real>| 0<=i<rs.len() && a.len()==rs[i].slots
                && philly_active_values(a,t,lo,hi) && #[trigger] philly_template_value(rs[i],a,outer).is_some()
                implies cuts.contains(philly_template_value(rs[i],a,outer).unwrap()) by {
                    assert(all[ls.len()+i]==rs[i]);
                    assert(philly_template_value(all[ls.len()+i],a,outer)==philly_template_value(rs[i],a,outer));
                }
            match op {
                LraBinary::Conj | LraBinary::Disj => {
                    lemma_philly_subst_eval(*p,point,local,slots,outer,cuts,z,t,i,lo,hi);
                    lemma_philly_subst_eval(*q,point,local,slots,outer,cuts,z,t,i,lo,hi);
                },
                LraBinary::Since(_) | LraBinary::Until(_) => {
                    assert forall|j: int| #![trigger t.ts_spec()[j]] lo<=j<hi implies
                        lra_eval_tree(aq,t,j,dst,lo,hi)==lra_eval_tree(bq,t,j,src,lo,hi) by {
                        lemma_philly_subst_eval(*q,point,local,slots,outer,cuts,z,t,j,lo,hi);
                    }
                    assert forall|j: int| #[trigger] lra_eval_in_range(j,lo,hi) implies
                        lra_eval_tree(ap,t,j,dst,lo,hi)==lra_eval_tree(bp,t,j,src,lo,hi) by {
                        lemma_philly_subst_eval(*p,point,local,slots,outer,cuts,z,t,j,lo,hi);
                    }
                },
            }
        },
    }
}




spec fn philly_cut_singleton(tp: LraTemplate,outer: Seq<real>,a: Seq<real>) -> Set<real> {
    match philly_template_value(tp,a,outer) {
        Some(x) => set![x],
        None => Set::<real>::empty(),
    }
}

spec fn philly_values_for_template(tp: LraTemplate, outer: Seq<real>, domain: Set<real>) -> Set<real> {
    philly_assignments(domain,tp.slots).map(|a: Seq<real>| philly_cut_singleton(tp,outer,a)).flatten()
}

spec fn philly_all_cut_values(ts: Seq<LraTemplate>, outer: Seq<real>, domain: Set<real>) -> Set<real> {
    philly_values(0,ts.len() as int,|i: int| philly_values_for_template(ts[i],outer,domain))
}

proof fn lemma_philly_cut_template_value(
    tp: LraTemplate, outer: Seq<real>, t: IndexedTrace,lo: int,hi: int,b: real,
)
    requires 0<=lo<=hi<=t.snapshots_spec().len(),
    ensures
        philly_values_for_template(tp,outer,philly_domain_set(t,lo,hi)).contains(b)
            == (exists|a: Seq<real>| a.len()==tp.slots && philly_active_values(a,t,lo,hi)
                && #[trigger] philly_template_value(tp,a,outer)==Some(b)),
{
    broadcast use vstd::set::group_set_lemmas;
    let domain=philly_domain_set(t,lo,hi);
    let inputs=philly_assignments(domain,tp.slots);
    let f = |a: Seq<real>| philly_cut_singleton(tp,outer,a);
    let sets=inputs.map(f);
    assert(sets.flatten()==philly_values_for_template(tp,outer,domain));
    sets.lemma_flatten_contains(b);
    if sets.flatten().contains(b) {
        let s=choose|s: Set<real>| #[trigger] sets.contains(s) && s.contains(b);
        inputs.lemma_map_contains(f,s);
        let a=choose|a: Seq<real>| inputs.contains(a) && f(a)==s;
        assert(philly_template_value(tp,a,outer)==Some(b));
        lemma_philly_assignment_membership(domain,tp.slots,a);
        assert(a.len()==tp.slots);
        assert forall|i: int| 0<=i<a.len() implies crate::compiler::lra_eval_active_domain(t,#[trigger] a[i],lo,hi) by {
            lemma_philly_domain_membership(t,lo,hi,a[i]);
        }
        assert(philly_active_values(a,t,lo,hi));
        assert(exists|x: Seq<real>| x.len()==tp.slots && philly_active_values(x,t,lo,hi)
            && #[trigger] philly_template_value(tp,x,outer)==Some(b));
    }
    if exists|a: Seq<real>| a.len()==tp.slots && philly_active_values(a,t,lo,hi)
        && #[trigger] philly_template_value(tp,a,outer)==Some(b) {
        let a=choose|a: Seq<real>| a.len()==tp.slots && philly_active_values(a,t,lo,hi)
            && #[trigger] philly_template_value(tp,a,outer)==Some(b);
        assert forall|i: int| 0<=i<a.len() implies domain.contains(#[trigger] a[i]) by {
            lemma_philly_domain_membership(t,lo,hi,a[i]);
        }
        lemma_philly_assignment_membership(domain,tp.slots,a);
        inputs.lemma_map_contains(f,f(a));
        assert(sets.contains(f(a)));
        assert(f(a).contains(b));
        assert(sets.flatten().contains(b));
    }
}

proof fn lemma_philly_cut_membership(
    ts: Seq<LraTemplate>, outer: Seq<real>, t: IndexedTrace,lo: int,hi: int,b: real,
)
    requires 0<=lo<=hi<=t.snapshots_spec().len(),
    ensures
        philly_all_cut_values(ts,outer,philly_domain_set(t,lo,hi)).contains(b)
            == (exists|i: int,a: Seq<real>| 0<=i<ts.len() && a.len()==ts[i].slots
                && philly_active_values(a,t,lo,hi) && #[trigger] philly_template_value(ts[i],a,outer)==Some(b)),
{
    let domain=philly_domain_set(t,lo,hi);
    let fs=|i: int| philly_values_for_template(ts[i],outer,domain);
    lemma_philly_values(0,ts.len() as int,fs,b);
    let cut=philly_all_cut_values(ts,outer,domain);
    if cut.contains(b) {
        let i=choose|i: int| 0<=i<ts.len() && #[trigger] fs(i).contains(b);
        lemma_philly_cut_template_value(ts[i],outer,t,lo,hi,b);
        let a=choose|a: Seq<real>| a.len()==ts[i].slots && philly_active_values(a,t,lo,hi)
            && #[trigger] philly_template_value(ts[i],a,outer)==Some(b);
        assert(a.len()==ts[i].slots && philly_template_value(ts[i],a,outer)==Some(b));
    }
    if exists|i: int,a: Seq<real>| 0<=i<ts.len() && a.len()==ts[i].slots
        && philly_active_values(a,t,lo,hi) && #[trigger] philly_template_value(ts[i],a,outer)==Some(b) {
        let (i,a)=choose|i: int,a: Seq<real>| 0<=i<ts.len() && a.len()==ts[i].slots
            && philly_active_values(a,t,lo,hi) && #[trigger] philly_template_value(ts[i],a,outer)==Some(b);
        lemma_philly_cut_template_value(ts[i],outer,t,lo,hi,b);
        assert(fs(i).contains(b));
        lemma_philly_value_at(0,ts.len() as int,fs,i,b);
    }
}

proof fn lemma_philly_cuts_cover(f: LraFormula,outer: Seq<real>,t: IndexedTrace,lo: int,hi: int)
    requires 0<=lo<=hi<=t.snapshots_spec().len(),
    ensures philly_covers_templates(f,0,outer,t,lo,hi,
        philly_all_cut_values(lra_collect_templates(f,0),outer,philly_domain_set(t,lo,hi))),
{
    let ts=lra_collect_templates(f,0);
    let cuts=philly_all_cut_values(ts,outer,philly_domain_set(t,lo,hi));
    assert forall|i: int,a: Seq<real>| 0<=i<ts.len() && a.len()==ts[i].slots && philly_active_values(a,t,lo,hi)
        && #[trigger] philly_template_value(ts[i],a,outer).is_some()
        implies cuts.contains(philly_template_value(ts[i],a,outer).unwrap()) by {
        let b=philly_template_value(ts[i],a,outer).unwrap();
        lemma_philly_cut_membership(ts,outer,t,lo,hi,b);
    }
}

proof fn lemma_philly_separate_rel_no_ex_r(rel: Seq<char>,args: Seq<int>,target: int,n: nat)
    ensures lra_formula_no_ex_r(lra_separate_rel(rel,args,target,n)),
    decreases n,
{
    if n>0 {
        let i=n-1;
        if i>=args.len() || args[i]!=target {
            lemma_philly_separate_rel_no_ex_r(rel,args,target,i as nat);
        } else {
            let lifted=Seq::new(args.len(),|j: int| if j==i {0} else {args[j]+1});
            lemma_philly_separate_rel_no_ex_r(rel,lifted,lra_lift_target(target),i as nat);
            reveal_with_fuel(lra_formula_no_ex_r,4);
        }
    }
}

proof fn lemma_philly_separate_no_ex_r(f: LraFormula,d: int,sep_tp: bool)
    requires lra_formula_no_ex_r(f),
    ensures lra_formula_no_ex_r(lra_separate_db(f,d,sep_tp)),
    decreases f,
{
    match f {
        LraFormula::Rel(rel,args) => lemma_philly_separate_rel_no_ex_r(rel,args,d,args.len()),
        LraFormula::Tp(_) => { reveal_with_fuel(lra_formula_no_ex_r,4); },
        LraFormula::Unary(op,p) => {
            if !(op is ExR) {
                lemma_philly_separate_no_ex_r(*p,if op is ExAdom {lra_lift_target(d)} else {d},sep_tp);
            }
        },
        LraFormula::Binary(_,p,q) => {
            lemma_philly_separate_no_ex_r(*p,d,sep_tp);
            lemma_philly_separate_no_ex_r(*q,d,sep_tp);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_philly_candidates_eval(
    body: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires
        lra_formula_scoped(body, (env.len() + 1) as int),
        lra_formula_no_ex_r(body),
        lra_formula_linear_at(body, 0),
        philly_no_relation_target(body, 0),
        philly_no_tp_target(body, 0),
        0 <= lo <= i < hi <= t.snapshots_spec().len(),
    ensures
        ({
            let templates = lra_collect_templates(body, 0);
            let nf = lra_subst_virtual_point(body, LraVirtualPoint::NegInf, 0, 0);
            let exact = Seq::new(templates.len(), |j: int| lra_template_candidate(body, templates[j], false));
            let after = Seq::new(templates.len(), |j: int| lra_template_candidate(body, templates[j], true));
            philly_model_eval(lra_disjoin(seq![nf] + exact + after), t, i, env, lo, hi)
                == (exists|z: real| #![trigger Seq::<real>::empty().push(z)]
                    philly_model_eval(body, t, i, seq![z] + env, lo, hi))
        }),
{
    let templates = lra_collect_templates(body, 0);
    let nf = lra_subst_virtual_point(body, LraVirtualPoint::NegInf, 0, 0);
    let exact = Seq::new(templates.len(), |j: int| lra_template_candidate(body, templates[j], false));
    let after = Seq::new(templates.len(), |j: int| lra_template_candidate(body, templates[j], true));
    let candidates = seq![nf] + exact + after;
    let empty = Seq::<real>::empty();
    let cuts = philly_all_cut_values(templates, env, philly_domain_set(t, lo, hi));
    lemma_philly_cuts_cover(body, env, t, lo, hi);
    lemma_lra_templates_scoped(body, 0, env.len());
    lemma_lra_templates_wf(body, 0);
    lemma_philly_disjoin_eval(candidates, t, i, env, lo, hi);
    assert(philly_active_values(empty, t, lo, hi));
    assert(philly_copy_params(empty, empty, env) =~= env);

    if philly_model_eval(lra_disjoin(candidates), t, i, env, lo, hi) {
        let j = choose|j: int| 0 <= j < candidates.len()
            && #[trigger] philly_model_eval(candidates[j], t, i, env, lo, hi);
        if j == 0 {
            assert(candidates[j] == nf);
            let z = lemma_philly_cut_below_all(cuts);
            assert(philly_point_in_cell(LraVirtualPoint::NegInf, empty, env, cuts, z));
            lemma_philly_subst_eval(body, LraVirtualPoint::NegInf, empty, empty, env, cuts, z, t, i, lo, hi);
            assert(philly_insert_target(empty, env, z) =~= seq![z] + env);
            assert(philly_model_eval(body, t, i, seq![z] + env, lo, hi));
        } else {
            let late = j > templates.len();
            let at = if late { j - 1 - templates.len() } else { j - 1 };
            assert(0 <= at < templates.len());
            let tpl = templates[at];
            let point = if late { LraVirtualPoint::After(tpl.boundary) } else { LraVirtualPoint::Exact(tpl.boundary) };
            assert(candidates[j] == lra_template_candidate(body, tpl, late));
            let sub = lra_subst_virtual_point(body, point, tpl.slots, 0);
            lemma_philly_bind_slots_eval(tpl.slots, sub, t, i, env, lo, hi);
            let a = choose|a: Seq<real>| a.len() == tpl.slots && #[trigger] philly_active_values(a, t, lo, hi)
                && philly_model_eval(sub, t, i, a + env, lo, hi);
            assert(lra_poly_scoped(tpl.boundary, (env.len() + tpl.slots) as int));
            lemma_philly_poly_eval_defined(tpl.boundary, a + env);
            let b = philly_template_value(tpl, a, env).unwrap();
            let z = if late { lemma_philly_cut_between(cuts, b) } else { b };
            assert(philly_point_in_cell(point, a, env, cuts, z));
            assert(philly_copy_params(empty, a, env) =~= a + env);
            lemma_philly_subst_eval(body, point, empty, a, env, cuts, z, t, i, lo, hi);
            assert(philly_insert_target(empty, env, z) =~= seq![z] + env);
            assert(philly_model_eval(body, t, i, seq![z] + env, lo, hi));
        }
    }

    if exists|z: real| #![trigger Seq::<real>::empty().push(z)] philly_model_eval(body, t, i, seq![z] + env, lo, hi) {
        let z = choose|z: real| #![trigger Seq::<real>::empty().push(z)] philly_model_eval(body, t, i, seq![z] + env, lo, hi);
        assert(philly_insert_target(empty, env, z) =~= seq![z] + env);
        match lemma_philly_cut_cell(cuts, z) {
            None => {
                lemma_philly_subst_eval(body, LraVirtualPoint::NegInf, empty, empty, env, cuts, z, t, i, lo, hi);
                assert(candidates[0] == nf);
                assert(philly_model_eval(candidates[0], t, i, env, lo, hi));
            },
            Some(b) => {
                lemma_philly_cut_membership(templates, env, t, lo, hi, b);
                let (at, a) = choose|at: int, a: Seq<real>| 0 <= at < templates.len() && a.len() == templates[at].slots
                    && philly_active_values(a, t, lo, hi) && #[trigger] philly_template_value(templates[at], a, env) == Some(b);
                let tpl = templates[at];
                let late = b < z;
                let point = if late { LraVirtualPoint::After(tpl.boundary) } else { LraVirtualPoint::Exact(tpl.boundary) };
                let j = if late { 1 + templates.len() + at } else { 1 + at };
                assert(0 <= j < candidates.len());
                assert(lra_poly_scoped(tpl.boundary, (env.len() + tpl.slots) as int));
                assert(philly_point_in_cell(point, a, env, cuts, z));
                assert(philly_copy_params(empty, a, env) =~= a + env);
                lemma_philly_subst_eval(body, point, empty, a, env, cuts, z, t, i, lo, hi);
                let sub = lra_subst_virtual_point(body, point, tpl.slots, 0);
                assert(philly_model_eval(sub, t, i, a + env, lo, hi));
                lemma_philly_bind_slots_eval(tpl.slots, sub, t, i, env, lo, hi);
                assert(candidates[j] == lra_template_candidate(body, tpl, late));
                assert(philly_model_eval(candidates[j], t, i, env, lo, hi));
            },
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_philly_eliminate_eval(
    sep_tp: bool, f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires
        lra_formula_scoped(f, (env.len() + 1) as int),
        lra_formula_no_ex_r(f),
        lra_formula_linear_at(f, 0),
        sep_tp ==> philly_window_times_in_domain(t, lo, hi),
        !sep_tp ==> philly_no_tp_target(f, 0),
        0 <= lo <= i < hi <= t.snapshots_spec().len(),
    ensures
        philly_model_eval(lra_elim_one_ex_r(sep_tp, f), t, i, env, lo, hi)
            == (exists|z: real| #![trigger Seq::<real>::empty().push(z)]
                philly_model_eval(f, t, i, seq![z] + env, lo, hi)),
{
    let body = lra_separate_db(f, 0, sep_tp);
    lemma_lra_separate_scoped(f, 0, (env.len() + 1) as int, sep_tp);
    lemma_philly_separate_no_ex_r(f, 0, sep_tp);
    lemma_lra_separate_linear_at_target(f, 0, sep_tp);
    lemma_philly_no_relation_target(f, 0, sep_tp);
    lemma_philly_separate_no_tp_target(f, 0, sep_tp);
    lemma_philly_candidates_eval(body, t, i, env, lo, hi);
    assert forall|z: real| #![trigger Seq::<real>::empty().push(z)]
        philly_model_eval(body, t, i, seq![z] + env, lo, hi)
            == philly_model_eval(f, t, i, seq![z] + env, lo, hi) by {
        let ext = seq![z] + env;
        assert(ext.len() == env.len() + 1);
        lemma_philly_separate_eval(f, 0, sep_tp, t, i, ext, lo, hi);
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
pub fn has_linear_ex_r_targets(f: &CoreFormula) -> (result: bool)
    ensures
        result == has_linear_ex_r_targets_spec(*f),
{
    proof {
        assert(lra_linear_under_mask(*f, Seq::empty())
            == lra_formula_linear_at(lra_formula_view(*f), -1));
    }
    if !check_lra_binder_scope(f, LraBinderCheck::Constants) {
        proof {
            if lra_linear_under_mask(*f, Seq::empty()) {
                lemma_lra_linearity_constants_wf(*f, Seq::empty());
            }
        }
        return false;
    }
    check_lra_binder_scope(f, LraBinderCheck::Linearity)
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

#[derive(Clone, Copy)]
enum LraBinderCheck {
    Constants,
    Linearity,
    Timepoints,
}

spec fn lra_binder_check(f: CoreFormula, mask: Seq<bool>, check: LraBinderCheck) -> bool {
    match check {
        LraBinderCheck::Constants => lra_formula_constants_wf(f),
        LraBinderCheck::Linearity => lra_linear_under_mask(f, mask),
        LraBinderCheck::Timepoints => lra_tp_under_mask(f, mask),
    }
}

spec fn lra_binder_pending(work: Seq<(&CoreFormula, usize)>, binders: Seq<bool>, check: LraBinderCheck) -> bool
    decreases work.len(),
{
    if work.len() == 0 {
        true
    } else {
        lra_binder_check(*work.last().0, binders.take(work.last().1 as int), check)
            && lra_binder_pending(work.drop_last(), binders, check)
    }
}

spec fn lra_binder_work_size(work: Seq<(&CoreFormula, usize)>) -> nat
    decreases work.len(),
{
    if work.len() == 0 {
        0
    } else {
        lra_no_ex_r_formula_size(*work.last().0) + lra_binder_work_size(work.drop_last())
    }
}

proof fn lemma_lra_binder_push(
    work: Seq<(&CoreFormula, usize)>, task: (&CoreFormula, usize), binders: Seq<bool>, check: LraBinderCheck,
)
    ensures
        lra_binder_pending(work.push(task), binders, check)
            == (lra_binder_check(*task.0, binders.take(task.1 as int), check) && lra_binder_pending(work, binders, check)),
        lra_binder_work_size(work.push(task)) == lra_no_ex_r_formula_size(*task.0) + lra_binder_work_size(work),
{
    assert(work.push(task).drop_last() =~= work);
}

spec fn lra_tp_ordered_depths(work: Seq<(&CoreFormula, usize)>, max_depth: int) -> bool {
    (forall|i: int| 0 <= i < work.len() ==> (#[trigger] work[i]).1 <= max_depth)
        && (forall|i: int, j: int| 0 <= i < j < work.len() ==> (#[trigger] work[i]).1 <= (#[trigger] work[j]).1)
}

proof fn lemma_lra_binder_shared_mask(
    work: Seq<(&CoreFormula, usize)>, before: Seq<bool>, after: Seq<bool>, depth: int, check: LraBinderCheck,
)
    requires
        0 <= depth <= before.len(),
        depth <= after.len(),
        before.take(depth) == after.take(depth),
        forall|i: int| 0 <= i < work.len() ==> (#[trigger] work[i]).1 <= depth,
    ensures
        lra_binder_pending(work, before, check) == lra_binder_pending(work, after, check),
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
        lemma_lra_binder_shared_mask(tail, before, after, depth, check);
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
    proof {
        let empty_mask = |v: int| false;
        lemma_lra_tp_mask(*f, Seq::empty(), empty_mask);
    }
    check_lra_binder_scope(f, LraBinderCheck::Timepoints)
}

#[verifier::rlimit(30)]
fn check_lra_binder_scope(f: &CoreFormula, check: LraBinderCheck) -> (result: bool)
    requires check is Linearity ==> lra_formula_constants_wf(*f),
    ensures result == lra_binder_check(*f, Seq::empty(), check),
{
    let mut work: Vec<(&CoreFormula, usize)> = Vec::new();
    let mut binders: Vec<bool> = Vec::new();
    work.push((f, 0));
    proof {
        assert(binders@ =~= Seq::<bool>::empty());
        assert(binders@.take(0) =~= binders@);
        let empty_work = Seq::<(&CoreFormula, usize)>::empty();
        assert(work@ =~= empty_work.push((f, 0)));
        assert(lra_binder_pending(empty_work, binders@, check));
        lemma_lra_binder_push(empty_work, (f, 0), binders@, check);
        lemma_lra_pending_constants_push(empty_work, f, 0);
        lemma_lra_tp_ordered_push(empty_work, (f, 0));
    }
    while work.len() > 0
        invariant
            lra_tp_ordered_depths(work@, binders@.len() as int),
            check is Linearity ==> lra_pending_constants_wf(work@),
            lra_binder_pending(work@, binders@, check) == lra_binder_check(*f, Seq::empty(), check),
        decreases lra_binder_work_size(work@),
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
            lemma_lra_binder_push(remaining, (node, depth), prior_mask, check);
            lemma_lra_pending_constants_push(remaining, node, depth);
        }
        // Every still-pending node uses a prefix no longer than this node's.
        binders.truncate(depth);
        let ghost scope = binders@;
        proof {
            assert(scope =~= prior_mask.take(depth as int));
            assert(scope.take(depth as int) =~= scope);
            lemma_lra_binder_shared_mask(remaining, prior_mask, scope, depth as int, check);
        }
        match node {
            CoreFormula::Tp(index) => {
                if matches!(check, LraBinderCheck::Timepoints) && *index < depth && binders[depth - 1 - *index] {
                    return false;
                }
            },
            CoreFormula::Atom(atom) => {
                match check {
                    LraBinderCheck::Constants => {
                        if !lra_poly_constants_wf(&atom.lhs) || !lra_poly_constants_wf(&atom.rhs) {
                            return false;
                        }
                    },
                    LraBinderCheck::Linearity => {
                        if !lra_atom_linear_under_mask(atom, binders.as_slice(), node) {
                            return false;
                        }
                    },
                    LraBinderCheck::Timepoints => {},
                }
            },
            CoreFormula::Rel { .. } => {},
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p) => {
                let p = &**p;
                work.push((p, depth));
                proof {
                    lemma_lra_mask_linear_unary(*node, *p, scope);
                    lemma_lra_binder_push(remaining, (p, depth), scope, check);
                    lemma_lra_pending_constants_push(remaining, p, depth);
                    lemma_lra_tp_ordered_push(remaining, (p, depth));
                }
            },
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                let p = &**p;
                binders.push(matches!(node, CoreFormula::ExR(_)));
                let child_depth = binders.len();
                work.push((p, child_depth));
                proof {
                    assert(binders@ =~= scope.push(matches!(*node, CoreFormula::ExR(_))));
                    lemma_lra_mask_linear_binder(*p, scope, matches!(*node, CoreFormula::ExR(_)));
                    assert(binders@.take(depth as int) =~= scope.take(depth as int));
                    lemma_lra_binder_shared_mask(remaining, scope, binders@, depth as int, check);
                    assert(binders@.take(child_depth as int) =~= binders@);
                    lemma_lra_binder_push(remaining, (p, child_depth), binders@, check);
                    lemma_lra_pending_constants_push(remaining, p, child_depth);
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
                    lemma_lra_mask_linear_binary(*node, *p, *q, scope);
                    lemma_lra_binder_push(remaining, (q, depth), scope, check);
                    lemma_lra_pending_constants_push(remaining, q, depth);
                    lemma_lra_pending_constants_push(remaining.push((q, depth)), p, depth);
                    lemma_lra_tp_ordered_push(remaining, (q, depth));
                    lemma_lra_binder_push(remaining.push((q, depth)), (p, depth), scope, check);
                    lemma_lra_tp_ordered_push(remaining.push((q, depth)), (p, depth));
                }
            },
        }
    }
    true
}

/// Bottom-up Philly active-domain RQC collapse for LRA.
#[verifier::spinoff_prover]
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
    check_collapse_inputs(sep_tp,f)?;
    let p = collapse_formula(sep_tp,f)?;
    proof {
        lemma_lra_collapse_no_ex_r(sep_tp,lra_formula_view(*f));
        lemma_lra_collapse_width(sep_tp,*f,p);
        if core_formula_all_wf_spec(*f) {
            lemma_lra_collapse_wf(sep_tp,lra_formula_view(*f));
        }
        assert forall|g: LraFormula,t: IndexedTrace,i: int,e: Seq<real>,lo: int,hi: int|
            philly_single_elimination_valid(sep_tp,g,t,i,e,lo,hi) implies
            #[trigger] philly_single_elimination_result(sep_tp,g,t,i,e,lo,hi) by {
            lemma_philly_eliminate_eval(sep_tp,g,t,i,e,lo,hi);
        }
        assert(philly_single_elimination_sound(sep_tp));
        assert forall|t: IndexedTrace,i: usize,env: Seq<ExactRat>|
            #[trigger] lra_collapse_sound_spec(sep_tp,*f,p,t,i,env) by {
            lemma_philly_collapse_sound(sep_tp,*f,p,t,i,env);
        }
    }
    Ok(p)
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
    let (plan,Ghost(collapsed)) = compile_lra_philly_parts(sep_tp,f)?;
    proof {
        assert forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
            #[trigger] lra_philly_eval_sound_spec(*f,plan,t,i,env) by {
            lemma_philly_compile_sound(*f,collapsed,plan,t,i,env);
        }
        assert(lra_philly_compiled_spec(sep_tp,*f,plan));
    }
    Ok(plan)
}

#[derive(Copy, Clone)]
enum LraPolyOp {
    Add,
    Sub,
    Mul,
}

spec fn lra_real_apply(op: LraPolyOp, a: real, b: real) -> real {
    match op {
        LraPolyOp::Add => a + b,
        LraPolyOp::Sub => a - b,
        LraPolyOp::Mul => a * b,
    }
}

fn lra_rat_apply(op: LraPolyOp, a: &ExactRat, b: &ExactRat) -> (r: ExactRat)
    requires a.wf(), b.wf(),
    ensures
        r.wf(),
        lra_rat_value(r.view_rat()) == lra_real_apply(op, lra_rat_value(a.view_rat()), lra_rat_value(b.view_rat())),
{
    let r = match op {
        LraPolyOp::Add => a.add(b),
        LraPolyOp::Sub => a.sub(b),
        LraPolyOp::Mul => a.mul(b),
    };
    proof {
        let x = a.view_rat();
        let y = b.view_rat();
        let z = r.view_rat();
        let u = x.0 as real / x.1 as real;
        let v = y.0 as real / y.1 as real;
        let w = z.0 as real / z.1 as real;
        match op {
            LraPolyOp::Add => {
                assert(w == u + v) by (nonlinear_arith)
                    requires u == x.0 as real / x.1 as real,
                        v == y.0 as real / y.1 as real,
                        w == z.0 as real / z.1 as real,
                        x.1 > 0, y.1 > 0, z.1 > 0,
                        z.0 * (x.1 * y.1) == (x.0 * y.1 + y.0 * x.1) * z.1;
            },
            LraPolyOp::Sub => {
                assert(w == u - v) by (nonlinear_arith)
                    requires u == x.0 as real / x.1 as real,
                        v == y.0 as real / y.1 as real,
                        w == z.0 as real / z.1 as real,
                        x.1 > 0, y.1 > 0, z.1 > 0,
                        z.0 * (x.1 * y.1) == (x.0 * y.1 - y.0 * x.1) * z.1;
            },
            LraPolyOp::Mul => {
                assert(w == u * v) by (nonlinear_arith)
                    requires u == x.0 as real / x.1 as real,
                        v == y.0 as real / y.1 as real,
                        w == z.0 as real / z.1 as real,
                        x.1 > 0, y.1 > 0, z.1 > 0,
                        z.0 * (x.1 * y.1) == (x.0 * y.0) * z.1;
            },
        }
    }
    r
}

fn lra_rat_is_zero(q: &ExactRat) -> (b: bool)
    requires q.wf(),
    ensures b == (lra_rat_value(q.view_rat()) == 0real),
{
    let b = q.is_zero();
    proof {
        let q = q.view_rat();
        assert(q.0 as real / q.1 as real == 0real <==> q.0 == 0)
            by (nonlinear_arith) requires q.1 > 0;
    }
    b
}


proof fn lemma_lra_value_zero_one()
    ensures
        lra_rat_value((0int, 1int)) == 0real,
        lra_rat_value((1int, 1int)) == 1real,
{
    assert(0real / 1real == 0real && 1real / 1real == 1real) by (nonlinear_arith);
}

enum LinearAtom {
    Free(ArithAtom),
    Unit(CmpOp, Poly),
}

spec fn lra_linear_atom_model(atom: LinearAtom) -> LraLinearAtom {
    match atom {
        LinearAtom::Free(a) => LraLinearAtom::Free(a.op, lra_poly_view(a.lhs), lra_poly_view(a.rhs)),
        LinearAtom::Unit(op, b) => LraLinearAtom::Unit(op, lra_poly_view(b)),
    }
}

fn lra_inverse_nonzero(q: &ExactRat) -> (inverse: Option<ExactRat>)
    requires q.wf(), lra_rat_value(q.view_rat()) != 0real,
    ensures
        inverse.is_some(),
        inverse.unwrap().wf(),
        lra_rat_value(inverse.unwrap().view_rat()) == 1real / lra_rat_value(q.view_rat()),
{
    let ghost a = q.view_rat();
    proof {
        assert(a.0 as real / a.1 as real == 0real <==> a.0 == 0)
            by (nonlinear_arith) requires a.1 > 0;
    }
    let one = ExactRat::one();
    let result = one.div_checked(q);
    proof {
        assert(result.is_some());
        let b = result.unwrap().view_rat();
        assert(b.0 * a.0 == a.1 * b.1);
        assert(b.0 as real / b.1 as real == 1real / (a.0 as real / a.1 as real))
            by (nonlinear_arith)
                requires a.1 > 0, b.1 > 0, a.0 != 0, b.0 * a.0 == a.1 * b.1;
    }
    result
}

fn extract_linear_atom(atom: &ArithAtom, target: usize) -> (res: Option<LinearAtom>)
    ensures
        (match res { Some(r) => Some(lra_linear_atom_model(r)), None => None })
            == lra_extract_linear_atom(atom.op, lra_poly_view(atom.lhs), lra_poly_view(atom.rhs), target as int),
{
    let (left_slope, lhs) = lra_fold_poly(&atom.lhs, Some(target))?;
    let (right_slope, rhs) = lra_fold_poly(&atom.rhs, Some(target))?;
    let slope = lra_rat_apply(LraPolyOp::Sub, &left_slope, &right_slope);
    if lra_rat_is_zero(&slope) {
        Some(LinearAtom::Free(ArithAtom { op: atom.op, lhs, rhs }))
    } else {
        let cmp = if slope.lt_rat(&ExactRat::zero()) { atom.op.rev() } else { atom.op };
        proof {
            let a = slope.view_rat();
            assert((a.0 as real / a.1 as real) < 0real <==> a.0 < 0)
                by (nonlinear_arith) requires a.1 > 0;
        }
        let inverse = lra_inverse_nonzero(&slope)?;
        let rhs = lra_build_poly(LraPolyOp::Sub, rhs, lhs);
        Some(LinearAtom::Unit(cmp, lra_build_poly(LraPolyOp::Mul, Poly::Const(inverse), rhs)))
    }
}

type LraPolyValue = (ExactRat, Poly);
#[cfg(verus_keep_ghost)]
type LraPolyModelValue = (real, LraPoly);

spec fn lra_value_model(value: LraPolyValue) -> Option<LraPolyModelValue> {
    Some((lra_rat_value(value.0.view_rat()), lra_poly_view(value.1)))
}

spec fn lra_option_model(value: Option<LraPolyValue>) -> Option<LraPolyModelValue> {
    match value { Some(v) => lra_value_model(v), None => None }
}

spec fn lra_poly_rebuild(op: LraPolyOp, a: LraPoly, b: LraPoly) -> LraPoly {
    match op {
        LraPolyOp::Add => LraPoly::Add(Box::new(a), Box::new(b)),
        LraPolyOp::Sub => LraPoly::Sub(Box::new(a), Box::new(b)),
        LraPolyOp::Mul => LraPoly::Mul(Box::new(a), Box::new(b)),
    }
}

fn lra_build_poly(op: LraPolyOp, a: Poly, b: Poly) -> (res: Poly)
    ensures lra_poly_view(res) == lra_poly_rebuild(op, lra_poly_view(a), lra_poly_view(b)),
{
    match op {
        LraPolyOp::Add => Poly::Add(Box::new(a), Box::new(b)),
        LraPolyOp::Sub => Poly::Sub(Box::new(a), Box::new(b)),
        LraPolyOp::Mul => Poly::Mul(Box::new(a), Box::new(b)),
    }
}

// None requests evaluation as a syntactic constant. A real binder index
// requests the slope and the residual polynomial after removing that index.
spec fn lra_poly_mode(p: LraPoly, target: Option<usize>) -> Option<LraPolyModelValue> {
    match target {
        Some(i) => lra_extract_linear_poly(p, i as int),
        None => match lra_poly_constant(p) {
            Some(q) => Some((0real, LraPoly::Const(q))),
            None => None,
        },
    }
}

spec fn lra_combine_model(
    op: LraPolyOp, a: Option<LraPolyModelValue>, b: Option<LraPolyModelValue>, target: Option<usize>,
) -> Option<LraPolyModelValue> {
    match (a, b) {
        (Some((a, lhs)), Some((b, rhs))) => if target.is_none() {
            match (lhs, rhs) {
                (LraPoly::Const(x), LraPoly::Const(y)) =>
                    Some((0real, LraPoly::Const(lra_real_apply(op, x, y)))),
                _ => None,
            }
        } else {
            match op {
                LraPolyOp::Add | LraPolyOp::Sub =>
                    Some((lra_real_apply(op, a, b), lra_poly_rebuild(op, lhs, rhs))),
                LraPolyOp::Mul => if a == 0real {
                    if b == 0real {
                        Some((0real, lra_poly_rebuild(op, lhs, rhs)))
                    } else {
                        match lra_poly_constant(lhs) {
                            Some(q) => Some((q * b, lra_poly_rebuild(op, LraPoly::Const(q), rhs))),
                            None => None,
                        }
                    }
                } else if b == 0real {
                    match lra_poly_constant(rhs) {
                        Some(q) => Some((a * q, lra_poly_rebuild(op, lhs, LraPoly::Const(q)))),
                        None => None,
                    }
                } else {
                    None
                },
            }
        },
        _ => None,
    }
}

proof fn lemma_lra_poly_decompose(a: Poly, b: Poly, op: LraPolyOp, target: Option<usize>)
    ensures
        lra_poly_mode(lra_poly_rebuild(op, lra_poly_view(a), lra_poly_view(b)), target)
            == lra_combine_model(op, lra_poly_mode(lra_poly_view(a), target),
                lra_poly_mode(lra_poly_view(b), target), target),
{
    match op {
        LraPolyOp::Add => {},
        LraPolyOp::Sub => {},
        LraPolyOp::Mul => {},
    }
}

enum LraPolyStep<'a> {
    Visit(&'a Poly),
    Combine(LraPolyOp),
}

spec fn lra_poly_size(node: Poly) -> nat
    decreases node,
{
    match node {
        Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => 2 + lra_poly_size(*a) + lra_poly_size(*b),
        _ => 1,
    }
}

spec fn lra_poly_work_size(work: Seq<LraPolyStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lra_poly_work_size(work.drop_last()) + match work.last() {
            LraPolyStep::Visit(node) => lra_poly_size(*node),
            LraPolyStep::Combine(_) => 1,
        }
    }
}

spec fn lra_work_ready(work: Seq<LraPolyStep>, values: nat) -> bool
    decreases work.len(),
{
    if work.len() == 0 {
        values == 1
    } else {
        match work.last() {
            LraPolyStep::Visit(_) => lra_work_ready(work.drop_last(), values + 1),
            LraPolyStep::Combine(_) => values >= 2 && lra_work_ready(work.drop_last(), (values - 1) as nat),
        }
    }
}

#[cfg(verus_keep_ghost)]
type LraPolyModels = Seq<Option<LraPolyModelValue>>;

spec fn lra_work_result(work: Seq<LraPolyStep>, values: LraPolyModels, target: Option<usize>)
    -> Option<LraPolyModelValue>
    decreases work.len(),
{
    if work.len() == 0 {
        if values.len() == 1 { values[0] } else { None }
    } else {
        let tail = work.drop_last();
        match work.last() {
            LraPolyStep::Visit(node) => lra_work_result(tail, values.push(lra_poly_mode(lra_poly_view(*node), target)), target),
            LraPolyStep::Combine(op) => if values.len() >= 2 {
                let v = lra_combine_model(op, values[values.len() - 2], values.last(), target);
                lra_work_result(tail, values.drop_last().drop_last().push(v), target)
            } else {
                None
            },
        }
    }
}

spec fn lra_value_models(values: Seq<LraPolyValue>) -> LraPolyModels {
    values.map_values(|v: LraPolyValue| lra_value_model(v))
}

proof fn lemma_lra_work_failure(work: Seq<LraPolyStep>, values: LraPolyModels, target: Option<usize>, failure: int)
    requires
        lra_work_ready(work, values.len()),
        0 <= failure < values.len(),
        values[failure].is_none(),
    ensures lra_work_result(work, values, target).is_none(),
    decreases work.len(),
{
    if work.len() > 0 {
        let tail = work.drop_last();
        match work.last() {
            LraPolyStep::Visit(node) => {
                let v = values.push(lra_poly_mode(lra_poly_view(*node), target));
                lemma_lra_work_failure(tail, v, target, failure);
            },
            LraPolyStep::Combine(op) => {
                let v = lra_combine_model(op, values[values.len() - 2], values.last(), target);
                let next = values.drop_last().drop_last().push(v);
                if failure >= values.len() - 2 {
                    assert(v.is_none());
                    lemma_lra_work_failure(tail, next, target, next.len() - 1);
                } else {
                    lemma_lra_work_failure(tail, next, target, failure);
                }
            },
        }
    }
}

proof fn lemma_lra_work_expand(
    work: Seq<LraPolyStep>, a: &Poly, b: &Poly, op: LraPolyOp,
    values: LraPolyModels, target: Option<usize>,
)
    requires lra_work_ready(work, values.len() + 1),
    ensures
        lra_work_ready(work.push(LraPolyStep::Combine(op)).push(LraPolyStep::Visit(b)).push(LraPolyStep::Visit(a)), values.len()),
        lra_work_result(
            work.push(LraPolyStep::Combine(op)).push(LraPolyStep::Visit(b)).push(LraPolyStep::Visit(a)),
            values, target,
        ) == lra_work_result(work, values.push(lra_poly_mode(
            lra_poly_rebuild(op, lra_poly_view(*a), lra_poly_view(*b)), target,
        )), target),
        lra_poly_work_size(work.push(LraPolyStep::Combine(op)).push(LraPolyStep::Visit(b)).push(LraPolyStep::Visit(a)))
            == lra_poly_work_size(work) + 1 + lra_poly_size(*a) + lra_poly_size(*b),
{
    let combine = work.push(LraPolyStep::Combine(op));
    let right = combine.push(LraPolyStep::Visit(b));
    let left = right.push(LraPolyStep::Visit(a));
    assert(combine.drop_last() =~= work);
    assert(right.drop_last() =~= combine);
    assert(left.drop_last() =~= right);
    let va = values.push(lra_poly_mode(lra_poly_view(*a), target));
    let vb = va.push(lra_poly_mode(lra_poly_view(*b), target));
    assert(vb.drop_last().drop_last() =~= values);
    lemma_lra_poly_decompose(*a, *b, op, target);
    reveal_with_fuel(lra_work_ready, 4);
    reveal_with_fuel(lra_work_result, 4);
    reveal_with_fuel(lra_poly_work_size, 4);
}

fn lra_combine_poly(op: LraPolyOp, left: LraPolyValue, right: LraPolyValue, target: Option<usize>)
    -> (res: Option<LraPolyValue>)
    requires left.0.wf(), right.0.wf(),
    ensures
        match res {
            Some(value) => value.0.wf() && (target.is_none() ==> match value.1 { Poly::Const(q) => q.wf(), _ => false }),
            None => true,
        },
        lra_option_model(res)
            == lra_combine_model(op, lra_value_model(left), lra_value_model(right), target),
    decreases if target.is_some() { 1nat } else { 0nat }, 0nat,
{
    proof { lemma_lra_value_zero_one(); }
    let (a, lhs) = left;
    let (b, rhs) = right;
    if target.is_none() {
        if let (Poly::Const(x), Poly::Const(y)) = (&lhs, &rhs) {
            if exact_rat_is_wf(x) && exact_rat_is_wf(y) {
                return Some((ExactRat::zero(), Poly::Const(lra_rat_apply(op, x, y))));
            }
        }
        return None;
    }
    match op {
        LraPolyOp::Add | LraPolyOp::Sub => Some((lra_rat_apply(op, &a, &b), lra_build_poly(op, lhs, rhs))),
        LraPolyOp::Mul => if lra_rat_is_zero(&a) {
            if lra_rat_is_zero(&b) {
                Some((a, lra_build_poly(op, lhs, rhs)))
            } else {
                let c = lra_fold_poly(&lhs, None)?;
                if let Poly::Const(q) = &c.1 {
                    Some((lra_rat_apply(op, q, &b), lra_build_poly(op, c.1, rhs)))
                } else {
                    proof { assert(false); }
                    None
                }
            }
        } else if lra_rat_is_zero(&b) {
            let c = lra_fold_poly(&rhs, None)?;
            if let Poly::Const(q) = &c.1 {
                Some((lra_rat_apply(op, &a, q), lra_build_poly(op, lhs, c.1)))
            } else {
                proof { assert(false); }
                None
            }
        } else {
            None
        },
    }
}

fn lra_fold_poly(p: &Poly, target: Option<usize>) -> (res: Option<LraPolyValue>)
    ensures
        match res {
            Some(value) => value.0.wf() && (target.is_none() ==> match value.1 { Poly::Const(q) => q.wf(), _ => false }),
            None => true,
        },
        lra_option_model(res) == lra_poly_mode(lra_poly_view(*p), target),
    decreases if target.is_some() { 1nat } else { 0nat }, 1nat,
{
    let mut work = Vec::new();
    let mut values: Vec<LraPolyValue> = Vec::new();
    work.push(LraPolyStep::Visit(p));
    proof {
        lemma_lra_value_zero_one();
        assert(work@ =~= seq![LraPolyStep::Visit(p)]);
        assert(work@.drop_last() =~= Seq::<LraPolyStep>::empty());
        assert(lra_value_models(values@) =~= Seq::<Option<LraPolyModelValue>>::empty());
        let next = lra_value_models(values@).push(lra_poly_mode(lra_poly_view(*p), target));
        assert(next.len() == 1);
        assert(next[0] == lra_poly_mode(lra_poly_view(*p), target));
        reveal_with_fuel(lra_work_ready, 2);
        reveal_with_fuel(lra_work_result, 2);
    }
    while work.len() > 0
        invariant
            lra_work_ready(work@, values@.len()),
            lra_work_result(work@, lra_value_models(values@), target) == lra_poly_mode(lra_poly_view(*p), target),
            forall|i: int| 0 <= i < values@.len() ==> (#[trigger] values@[i]).0.wf()
                && (target.is_none() ==> match values@[i].1 { Poly::Const(q) => q.wf(), _ => false }),
        decreases lra_poly_work_size(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_values = values@;
        let ghost models = lra_value_models(prior_values);
        let step = work.pop().unwrap();
        assert(work@ =~= prior_work.drop_last());
        let ghost resting = work@;
        let result = match step {
            LraPolyStep::Visit(node) => {
                let (op, a, b) = match node {
                    Poly::Const(q) => {
                        if !exact_rat_is_wf(q) {
                            assert(lra_poly_mode(lra_poly_view(*node), target).is_none());
                            proof { lemma_lra_work_failure(resting, models.push(None), target, models.len() as int); }
                            return None;
                        }
                        let v = (ExactRat::zero(), Poly::Const(q.clone_rat()));
                        proof { lemma_lra_value_zero_one(); }
                        assert(lra_value_model(v) == lra_poly_mode(lra_poly_view(*node), target));
                        values.push(v);
                        assert(lra_value_models(values@) =~= models.push(lra_value_model(v)));
                        continue;
                    },
                    Poly::Var(i) => {
                        let Some(t) = target else {
                            assert(lra_poly_mode(lra_poly_view(*node), target).is_none());
                            proof { lemma_lra_work_failure(resting, models.push(None), target, models.len() as int); }
                            return None;
                        };
                        let v = if *i == t {
                            (ExactRat::one(), Poly::Const(ExactRat::zero()))
                        } else {
                            (ExactRat::zero(), Poly::Var(*i))
                        };
                        proof { lemma_lra_value_zero_one(); }
                        assert(lra_value_model(v) == lra_poly_mode(lra_poly_view(*node), target));
                        values.push(v);
                        assert(lra_value_models(values@) =~= models.push(lra_value_model(v)));
                        continue;
                    },
                    Poly::Add(a, b) => (LraPolyOp::Add, &**a, &**b),
                    Poly::Sub(a, b) => (LraPolyOp::Sub, &**a, &**b),
                    Poly::Mul(a, b) => (LraPolyOp::Mul, &**a, &**b),
                };
                work.push(LraPolyStep::Combine(op));
                work.push(LraPolyStep::Visit(b));
                work.push(LraPolyStep::Visit(a));
                proof { lemma_lra_work_expand(resting, a, b, op, models, target); }
                assert(lra_poly_view(*node) == lra_poly_rebuild(op, lra_poly_view(*a), lra_poly_view(*b)));
                assert(lra_poly_size(*node) == 2 + lra_poly_size(*a) + lra_poly_size(*b));
                continue;
            },
            LraPolyStep::Combine(op) => {
                assert(lra_work_ready(prior_work, prior_values.len()));
                let rhs = values.pop().unwrap();
                let lhs = values.pop().unwrap();
                let result = lra_combine_poly(op, lhs, rhs, target);
                if let Some(v) = result {
                    v
                } else {
                    assert(lra_combine_model(op, models[models.len() - 2], models.last(), target).is_none());
                    let ghost failed = models.drop_last().drop_last().push(None);
                    proof { lemma_lra_work_failure(resting, failed, target, failed.len() - 1); }
                    return None;
                }
            },
        };
        let ghost earlier = values@;
        values.push(result);
        assert(lra_value_models(earlier) =~= models.drop_last().drop_last());
        assert(lra_value_models(values@) =~= lra_value_models(earlier).push(lra_value_model(result)));
    }
    assert(values@.len() == 1);
    values.pop()
}

spec fn lra_linearity_target(mask: Seq<bool>, i: int) -> bool {
    i == -1 || lra_tp_real_binder(mask, i)
}

spec fn lra_linear_under_mask(f: CoreFormula, mask: Seq<bool>) -> bool {
    forall|i: int| lra_linearity_target(mask, i) ==>
        #[trigger] lra_formula_linear_at(lra_formula_view(f), i)
}

proof fn lemma_lra_linearity_shift(mask: Seq<bool>, b: bool, i: int)
    requires lra_linearity_target(mask, i),
    ensures lra_linearity_target(mask.push(b), lra_lift_target(i)),
{
    if i != -1 {
        assert(mask.push(b)[mask.push(b).len() - 1 - (i + 1)] == mask[mask.len() - 1 - i]);
    }
}

proof fn lemma_lra_mask_linear_binder(f: CoreFormula, mask: Seq<bool>, b: bool)
    ensures
        lra_linear_under_mask(if b { CoreFormula::ExR(Box::new(f)) } else { CoreFormula::ExAdom(Box::new(f)) }, mask)
            == lra_linear_under_mask(f, mask.push(b)),
{
    let outer = if b { CoreFormula::ExR(Box::new(f)) } else { CoreFormula::ExAdom(Box::new(f)) };
    let inner = lra_formula_view(f);
    if lra_linear_under_mask(outer, mask) {
        assert(lra_formula_linear_at(lra_formula_view(outer), -1));
        assert forall|i: int| lra_linearity_target(mask.push(b), i) implies
            #[trigger] lra_formula_linear_at(inner, i) by {
            if i == 0 {
                assert(b);
            } else {
                let j = if i == -1 { -1 } else { i - 1 };
                if i > 0 {
                    assert(mask.push(b)[mask.push(b).len() - 1 - i] == mask[mask.len() - 1 - j]);
                }
                assert(lra_linearity_target(mask, j));
                assert(lra_lift_target(j) == i);
                assert(lra_formula_linear_at(lra_formula_view(outer), j));
            }
        };
    }
    if lra_linear_under_mask(f, mask.push(b)) {
        if b {
            assert(lra_linearity_target(mask.push(b), 0));
            assert(lra_formula_linear_at(inner, 0));
        }
        assert forall|i: int| lra_linearity_target(mask, i) implies
            #[trigger] lra_formula_linear_at(lra_formula_view(outer), i) by {
            lemma_lra_linearity_shift(mask, b, i);
            assert(lra_formula_linear_at(inner, lra_lift_target(i)));
        };
    }
}

proof fn lemma_lra_mask_linear_unary(f: CoreFormula, child: CoreFormula, mask: Seq<bool>)
    requires match f {
        CoreFormula::Neg(p) | CoreFormula::Prev(_, p) | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p) | CoreFormula::Eventually(_, p) => *p == child,
        _ => false,
    },
    ensures lra_linear_under_mask(f, mask) == lra_linear_under_mask(child, mask),
{
    if lra_linear_under_mask(f, mask) {
        assert forall|i: int| lra_linearity_target(mask, i) implies
            #[trigger] lra_formula_linear_at(lra_formula_view(child), i) by {
            assert(lra_formula_linear_at(lra_formula_view(f), i));
        };
    }
    if lra_linear_under_mask(child, mask) {
        assert forall|i: int| lra_linearity_target(mask, i) implies
            #[trigger] lra_formula_linear_at(lra_formula_view(f), i) by {
            assert(lra_formula_linear_at(lra_formula_view(child), i));
        };
    }
}

proof fn lemma_lra_mask_linear_binary(f: CoreFormula, p: CoreFormula, q: CoreFormula, mask: Seq<bool>)
    requires match f {
        CoreFormula::Conj(a, b) | CoreFormula::Disj(a, b)
        | CoreFormula::Since(_, a, b) | CoreFormula::Until(_, a, b) => *a == p && *b == q,
        _ => false,
    },
    ensures
        lra_linear_under_mask(f, mask)
            == (lra_linear_under_mask(p, mask) && lra_linear_under_mask(q, mask)),
{
    if lra_linear_under_mask(f, mask) {
        assert forall|i: int| lra_linearity_target(mask, i) implies
            #[trigger] lra_formula_linear_at(lra_formula_view(p), i) by {
            assert(lra_formula_linear_at(lra_formula_view(f), i));
        };
        assert forall|i: int| lra_linearity_target(mask, i) implies
            #[trigger] lra_formula_linear_at(lra_formula_view(q), i) by {
            assert(lra_formula_linear_at(lra_formula_view(f), i));
        };
    }
    if lra_linear_under_mask(p, mask) && lra_linear_under_mask(q, mask) {
        assert forall|i: int| lra_linearity_target(mask, i) implies
            #[trigger] lra_formula_linear_at(lra_formula_view(f), i) by {
            assert(lra_formula_linear_at(lra_formula_view(p), i));
            assert(lra_formula_linear_at(lra_formula_view(q), i));
        };
    }
}

// Without a target, extraction rejects exactly malformed rational constants.
proof fn lemma_lra_poly_sentinel(p: Poly)
    ensures
        lra_extract_linear_poly(lra_poly_view(p), -1)
            == if lra_poly_wf(lra_poly_view(p)) { Some((0real, lra_poly_view(p))) } else { None },
    decreases p,
{
    match p {
        Poly::Add(p, q) | Poly::Sub(p, q) | Poly::Mul(p, q) => {
            lemma_lra_poly_sentinel(*p);
            lemma_lra_poly_sentinel(*q);
        },
        _ => {},
    }
}

spec fn lra_pending_poly_wf(work: Seq<&Poly>) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] lra_poly_wf(lra_poly_view(*work[i]))
}

proof fn lemma_lra_pending_poly_push(work: Seq<&Poly>, p: &Poly)
    ensures
        lra_pending_poly_wf(work.push(p))
            == (lra_pending_poly_wf(work) && lra_poly_wf(lra_poly_view(*p))),
{
    if lra_pending_poly_wf(work.push(p)) {
        assert(lra_poly_wf(lra_poly_view(*work.push(p).last())));
        assert forall|i: int| 0 <= i < work.len() implies #[trigger] lra_poly_wf(lra_poly_view(*work[i])) by {
            assert(work[i] == work.push(p)[i]);
            assert(lra_poly_wf(lra_poly_view(*work.push(p)[i])));
        };
    }
}

spec fn lra_poly_check_size(work: Seq<&Poly>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lra_poly_check_size(work.drop_last()) + lra_poly_size(*work.last()) }
}

proof fn lemma_lra_poly_check_size_push(work: Seq<&Poly>, p: &Poly)
    ensures lra_poly_check_size(work.push(p)) == lra_poly_check_size(work) + lra_poly_size(*p),
{
    assert(work.push(p).drop_last() =~= work);
}

fn lra_poly_constants_wf(p: &Poly) -> (ok: bool)
    ensures ok == lra_poly_wf(lra_poly_view(*p)),
{
    let mut work = Vec::new();
    work.push(p);
    proof {
        lemma_lra_pending_poly_push(Seq::empty(), p);
    }
    while work.len() > 0
        invariant lra_pending_poly_wf(work@) == lra_poly_wf(lra_poly_view(*p)),
        decreases lra_poly_check_size(work@),
    {
        let ghost prior_work = work@;
        let node = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(node));
            lemma_lra_pending_poly_push(rest, node);
            lemma_lra_poly_check_size_push(rest, node);
            assert(lra_poly_size(*node) > 0);
        }
        match node {
            Poly::Const(q) => {
                if !exact_rat_is_wf(q) {
                    return false;
                }
            },
            Poly::Var(_) => {},
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                let a = &**a;
                let b = &**b;
                work.push(b);
                work.push(a);
                proof {
                    lemma_lra_pending_poly_push(rest, b);
                    lemma_lra_pending_poly_push(rest.push(b), a);
                    lemma_lra_poly_check_size_push(rest, b);
                    lemma_lra_poly_check_size_push(rest.push(b), a);
                }
            },
        }
    }
    true
}

spec fn lra_formula_constants_wf(f: CoreFormula) -> bool
    decreases f,
{
    match f {
        CoreFormula::Atom(a) => lra_poly_wf(lra_poly_view(a.lhs)) && lra_poly_wf(lra_poly_view(a.rhs)),
        CoreFormula::Rel { .. } | CoreFormula::Tp(_) => true,
        CoreFormula::Neg(p) | CoreFormula::Prev(_, p) | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p) | CoreFormula::Eventually(_, p)
        | CoreFormula::ExR(p) | CoreFormula::ExAdom(p) => lra_formula_constants_wf(*p),
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) =>
            lra_formula_constants_wf(*p) && lra_formula_constants_wf(*q),
    }
}

proof fn lemma_lra_linearity_constants_wf(f: CoreFormula, mask: Seq<bool>)
    requires lra_linear_under_mask(f, mask),
    ensures lra_formula_constants_wf(f),
    decreases f,
{
    match f {
        CoreFormula::Atom(a) => {
            assert(lra_linearity_target(mask, -1));
            assert(lra_formula_linear_at(lra_formula_view(f), -1));
            lemma_lra_poly_sentinel(a.lhs);
            lemma_lra_poly_sentinel(a.rhs);
        },
        CoreFormula::Neg(p) | CoreFormula::Prev(_, p) | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p) | CoreFormula::Eventually(_, p) => {
            lemma_lra_mask_linear_unary(f, *p, mask);
            lemma_lra_linearity_constants_wf(*p, mask);
        },
        CoreFormula::ExR(p) | CoreFormula::ExAdom(p) => {
            let b = matches!(f, CoreFormula::ExR(_));
            lemma_lra_mask_linear_binder(*p, mask, b);
            lemma_lra_linearity_constants_wf(*p, mask.push(b));
        },
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => {
            lemma_lra_mask_linear_binary(f, *p, *q, mask);
            lemma_lra_linearity_constants_wf(*p, mask);
            lemma_lra_linearity_constants_wf(*q, mask);
        },
        _ => {},
    }
}

spec fn lra_pending_constants_wf(work: Seq<(&CoreFormula, usize)>) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] lra_formula_constants_wf(*work[i].0)
}

proof fn lemma_lra_pending_constants_push(work: Seq<(&CoreFormula, usize)>, node: &CoreFormula, depth: usize)
    ensures
        lra_pending_constants_wf(work.push((node, depth)))
            == (lra_pending_constants_wf(work) && lra_formula_constants_wf(*node)),
{
    if lra_pending_constants_wf(work.push((node, depth))) {
        assert(lra_formula_constants_wf(*work.push((node, depth)).last().0));
        assert forall|i: int| 0 <= i < work.len() implies #[trigger] lra_formula_constants_wf(*work[i].0) by {
            assert(work[i] == work.push((node, depth))[i]);
            assert(lra_formula_constants_wf(*work.push((node, depth))[i].0));
        };
    }
}

fn lra_atom_linear_under_mask(a: &ArithAtom, mask: &[bool], _node: &CoreFormula) -> (ok: bool)
    requires *_node == CoreFormula::Atom(*a), lra_formula_constants_wf(*_node),
    ensures ok == lra_linear_under_mask(*_node, mask@),
{
    proof {
        lemma_lra_poly_sentinel(a.lhs);
        lemma_lra_poly_sentinel(a.rhs);
    }
    assert(lra_formula_linear_at(lra_formula_view(*_node), -1));
    let n = mask.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n == mask@.len(),
            *_node == CoreFormula::Atom(*a),
            lra_formula_linear_at(lra_formula_view(*_node), -1),
            forall|j: int| 0 <= j < i && lra_linearity_target(mask@, j) ==>
                #[trigger] lra_formula_linear_at(lra_formula_view(*_node), j),
        decreases n - i,
    {
        if mask[n - 1 - i] {
            assert(lra_linearity_target(mask@, i as int));
            if lra_fold_poly(&a.lhs, Some(i)).is_none() || lra_fold_poly(&a.rhs, Some(i)).is_none() {
                assert(!lra_formula_linear_at(lra_formula_view(*_node), i as int));
                return false;
            }
            assert(lra_formula_linear_at(lra_formula_view(*_node), i as int));
        }
        i += 1;
    }
    assert forall|j: int| lra_linearity_target(mask@, j) implies
        #[trigger] lra_formula_linear_at(lra_formula_view(*_node), j) by {
        if j != -1 {
            assert(0 <= j < i);
        }
    };
    true
}

fn lra_philly_env_is_wf(env: &[ExactRat]) -> (ok: bool)
    ensures ok == env_rat_wf(env@),
{
    let mut i = 0;
    while i < env.len()
        invariant
            i <= env@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] env@[j]).wf(),
        decreases env@.len() - i,
    {
        if !exact_rat_is_wf(&env[i]) {
            return false;
        }
        i += 1;
    }
    true
}

spec fn lra_snapshot_row_contains(row: Seq<ExactRat>, point: (int, int)) -> bool {
    exists|k: int| 0 <= k < row.len() && rat_eq((#[trigger] row[k]).view_rat(), point)
}

fn lra_snapshot_row_has_timepoint(row: &[ExactRat], point: &ExactRat) -> (found: bool)
    requires
        point.wf(),
        forall|k: int| 0 <= k < row@.len() ==> (#[trigger] row@[k]).wf(),
    ensures
        found == lra_snapshot_row_contains(row@, point.view_rat()),
{
    let mut k = 0;
    while k < row.len()
        invariant
            k <= row@.len(),
            point.wf(),
            forall|m: int| 0 <= m < row@.len() ==> (#[trigger] row@[m]).wf(),
            forall|m: int| 0 <= m < k ==> !rat_eq((#[trigger] row@[m]).view_rat(), point.view_rat()),
        decreases row@.len() - k,
    {
        if row[k].eq_rat(point) {
            assert(rat_eq(row@[k as int].view_rat(), point.view_rat()));
            return true;
        }
        k += 1;
    }
    false
}

spec fn lra_snapshot_relation_contains(rows: Seq<Vec<ExactRat>>, point: (int, int)) -> bool {
    exists|j: int| 0 <= j < rows.len() && #[trigger] lra_snapshot_row_contains(rows[j]@, point)
}

fn lra_snapshot_relation_has_timepoint(rows: &[Vec<ExactRat>], point: &ExactRat) -> (found: bool)
    requires
        point.wf(),
        forall|j: int, k: int| 0 <= j < rows@.len() && 0 <= k < rows@[j]@.len()
            ==> (#[trigger] rows@[j]@[k]).wf(),
    ensures
        found == lra_snapshot_relation_contains(rows@, point.view_rat()),
{
    let mut j = 0;
    while j < rows.len()
        invariant
            j <= rows@.len(),
            point.wf(),
            forall|m: int, k: int| 0 <= m < rows@.len() && 0 <= k < rows@[m]@.len()
                ==> (#[trigger] rows@[m]@[k]).wf(),
            forall|m: int| 0 <= m < j ==> !#[trigger] lra_snapshot_row_contains(rows@[m]@, point.view_rat()),
        decreases rows@.len() - j,
    {
        let row = rows[j].as_slice();
        if lra_snapshot_row_has_timepoint(row, point) {
            assert(lra_snapshot_row_contains(rows@[j as int]@, point.view_rat()));
            return true;
        }
        j += 1;
    }
    false
}

fn lra_snapshot_has_timepoint(s: &Snapshot, point: &ExactRat) -> (found: bool)
    requires
        point.wf(),
        snapshot_wf_spec(*s),
    ensures
        found == snapshot_contains_rat(*s, point.view_rat()),
{
    let relations = s.relations();
    let mut i = 0;
    let ghost q = point.view_rat();
    while i < relations.len()
        invariant
            relations@ == s.relations_spec(),
            point.view_rat() == q,
            i <= relations@.len(),
            point.wf(),
            snapshot_wf_spec(*s),
            forall|m: int| 0 <= m < i ==> !#[trigger] lra_snapshot_relation_contains(relations@[m].1@, q),
        decreases relations@.len() - i,
    {
        let rows = relations[i].1.as_slice();
        proof {
            assert forall|j: int, k: int| 0 <= j < rows@.len() && 0 <= k < rows@[j]@.len()
                implies (#[trigger] rows@[j]@[k]).wf() by {
                assert(relations@[i as int].1@[j]@[k].wf());
            }
        }
        if lra_snapshot_relation_has_timepoint(rows, point) {
            proof {
                assert(lra_snapshot_relation_contains(rows@, q));
                let j = choose|j: int| 0 <= j < rows@.len()
                    && #[trigger] lra_snapshot_row_contains(rows@[j]@, q);
                let k = choose|k: int| 0 <= k < rows@[j]@.len()
                    && rat_eq((#[trigger] rows@[j]@[k]).view_rat(), q);
                assert(relations@[i as int].1@[j]@[k].wf());
                assert(snapshot_contains_rat(*s, q));
            }
            return true;
        }
        i += 1;
    }
    proof {
        if snapshot_contains_rat(*s, q) {
            let (i, j, k) = choose|i: int, j: int, k: int|
                0 <= i < relations@.len()
                && 0 <= j < relations@[i].1@.len()
                && 0 <= k < relations@[i].1@[j]@.len()
                && (#[trigger] relations@[i].1@[j]@[k]).wf()
                && rat_eq(relations@[i].1@[j]@[k].view_rat(), q);
            assert(lra_snapshot_row_contains(relations@[i].1@[j]@, q));
            assert(lra_snapshot_relation_contains(relations@[i].1@, q));
            assert(false);
        }
    }
    false
}

fn lra_philly_event_times_in_snapshots(trace: &IndexedTrace) -> (ok: bool)
    requires trace.wf_spec(),
    ensures ok == lra_event_times_in_snapshot_spec(*trace),
{
    let snapshots = trace.snapshots();
    let base = trace.base_idx();
    let mut i = 0;
    while i < snapshots.len()
        invariant
            trace.wf_spec(),
            snapshots@ == trace.snapshots_spec(),
            i <= snapshots@.len(),
            base == trace.base_idx_spec(),
            forall|j: int| 0 <= j < i ==>
                #[trigger] snapshot_contains_rat(snapshots@[j], (base as int + j, 1)),
        decreases snapshots@.len() - i,
    {
        let timepoint = ExactRat::from_i128((base + i) as i128);
        assert(snapshot_wf_spec(snapshots@[i as int]));
        if !lra_snapshot_has_timepoint(&snapshots[i], &timepoint) {
            proof {
                assert(!snapshot_contains_rat(snapshots@[i as int], (base as int + i, 1)));
                assert(!lra_event_times_in_snapshot_spec(*trace));
            }
            return false;
        }
        i += 1;
    }
    true
}

#[derive(Clone, Copy)]
enum LraArityNode<'a> {
    Query(&'a ExecutableQuery),
    Affine(&'a QueryPlan),
    Matrix(&'a ParametricMatrix),
    Expr(&'a ConstAffineExpr),
    Poly(&'a Poly),
    Args(&'a [ConstAffineExpr], usize),
}

type LraArityFrame<'a> = (LraArityNode<'a>, u128, Ghost<nat>);

enum LraArityStep<'a> {
    TooShort,
    Done,
    One(LraArityFrame<'a>),
    Two(LraArityFrame<'a>, LraArityFrame<'a>),
}

spec fn lra_arity_poly_weight(p: LraPoly) -> nat
    decreases p,
{
    match p {
        LraPoly::Add(p, q) | LraPoly::Sub(p, q) | LraPoly::Mul(p, q) =>
            1 + lra_arity_poly_weight(*p) + lra_arity_poly_weight(*q),
        _ => 1,
    }
}

spec fn lra_arity_args_weight(args: Seq<LraPoly>) -> nat
    decreases args.len(),
{
    if args.len() == 0 { 1 }
    else { 1 + lra_arity_poly_weight(args[0]) + lra_arity_args_weight(args.drop_first()) }
}

spec fn lra_arity_matrix_weight(m: ParametricMatrix) -> nat
    decreases m,
{
    match m {
        ParametricMatrix::Atom(a) =>
            1 + lra_arity_poly_weight(lra_poly_view(a.bound)) + match a.slope {
                Some(p) => lra_arity_poly_weight(lra_poly_view(p)),
                None => 0,
            },
        ParametricMatrix::Neg(p) => 1 + lra_arity_matrix_weight(*p),
        ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) =>
            1 + lra_arity_matrix_weight(*p) + lra_arity_matrix_weight(*q),
    }
}

spec fn lra_arity_tree_weight(tree: LraEvalTree) -> nat
    decreases tree,
{
    match tree {
        LraEvalTree::Atom(_, p, q) => 1 + lra_arity_poly_weight(p) + lra_arity_poly_weight(q),
        LraEvalTree::Rel(_, args) => 1 + lra_arity_args_weight(args),
        LraEvalTree::Tp(_) => 1,
        LraEvalTree::Matrix(m) => 1 + lra_arity_matrix_weight(m),
        LraEvalTree::Unary(_, p) => 1 + lra_arity_tree_weight(*p),
        LraEvalTree::Binary(_, p, q) => 1 + lra_arity_tree_weight(*p) + lra_arity_tree_weight(*q),
    }
}

spec fn lra_arity_arg_view(args: Seq<ConstAffineExpr>, start: int) -> Seq<LraPoly> {
    Seq::new((args.len() - start) as nat, |i: int| lra_affine_poly_view(args[start + i]))
}

spec fn lra_arity_weight(frame: LraArityFrame) -> nat {
    match frame.0 {
        LraArityNode::Query(q) => 4 * lra_arity_tree_weight(lra_query_eval_tree(*q)) + 1,
        LraArityNode::Affine(p) => 2 * lra_arity_tree_weight(lra_affine_eval_tree(*p)) + 1,
        LraArityNode::Matrix(m) => lra_arity_matrix_weight(*m),
        LraArityNode::Expr(e) => lra_arity_poly_weight(lra_affine_poly_view(*e)),
        LraArityNode::Poly(p) => lra_arity_poly_weight(lra_poly_view(*p)),
        LraArityNode::Args(args, i) => lra_arity_args_weight(lra_arity_arg_view(args@, i as int)),
    }
}

spec fn lra_arity_required(frame: LraArityFrame) -> nat {
    let (node, _, depth) = frame;
    let d = depth@;
    let cap = usize::MAX as nat;
    match node {
        LraArityNode::Query(q) => lra_eval_tree_need(lra_query_eval_tree(*q), d, cap),
        LraArityNode::Affine(p) => lra_eval_tree_need(lra_affine_eval_tree(*p), d, cap),
        LraArityNode::Matrix(m) => lra_matrix_need(*m, d, cap),
        LraArityNode::Expr(e) => lra_poly_need(lra_affine_poly_view(*e), d, cap),
        LraArityNode::Poly(p) => lra_poly_need(lra_poly_view(*p), d, cap),
        LraArityNode::Args(args, i) => {
            let tail = lra_arity_arg_view(args@, i as int);
            lra_needs_max(Seq::new(tail.len(), |j: int| lra_poly_need(tail[j], d, cap)))
        },
    }
}

spec fn lra_arity_frame_valid(frame: LraArityFrame) -> bool {
    lra_arity_depth_valid(frame.1, frame.2@) && match frame.0 {
        LraArityNode::Args(args, i) => i <= args@.len(),
        _ => true,
    }
}

spec fn lra_arity_depth_valid(runtime: u128, exact: nat) -> bool {
    if exact > usize::MAX {
        runtime as int == usize::MAX as int + 1
    } else {
        runtime as nat == exact
    }
}

fn lra_arity_bind(depth: u128, _exact: Ghost<nat>) -> (next: (u128, Ghost<nat>))
    requires lra_arity_depth_valid(depth, _exact@),
    ensures lra_arity_depth_valid(next.0, next.1@), next.1@ == _exact@ + 1,
{
    (if depth > usize::MAX as u128 { depth } else { depth + 1 }, Ghost(_exact@ + 1))
}

fn lra_arity_var_fits(v: usize, depth: u128, _exact: Ghost<nat>, limit: usize) -> (fits: bool)
    requires lra_arity_depth_valid(depth, _exact@),
    ensures fits == (lra_var_need(v as int, _exact@, usize::MAX as nat) <= limit),
{
    if (v as u128) < depth || limit == usize::MAX {
        true
    } else {
        (v as u128) - depth < limit as u128
    }
}

spec fn lra_arity_step_valid(frame: LraArityFrame, limit: usize, step: LraArityStep) -> bool {
    match step {
        LraArityStep::TooShort => lra_arity_required(frame) > limit,
        LraArityStep::Done => lra_arity_required(frame) <= limit,
        LraArityStep::One(p) =>
            lra_arity_frame_valid(p)
                && lra_arity_weight(p) < lra_arity_weight(frame)
                && (lra_arity_required(frame) <= limit <==> lra_arity_required(p) <= limit),
        LraArityStep::Two(p, q) =>
            lra_arity_frame_valid(p) && lra_arity_frame_valid(q)
                && lra_arity_weight(p) + lra_arity_weight(q) < lra_arity_weight(frame)
                && (lra_arity_required(frame) <= limit <==>
                    lra_arity_required(p) <= limit && lra_arity_required(q) <= limit),
    }
}

fn lra_arity_args_step<'a>(
    args: &'a [ConstAffineExpr], i: usize, depth: u128, exact: Ghost<nat>, _limit: usize,
) -> (step: LraArityStep<'a>)
    requires i <= args@.len(), lra_arity_depth_valid(depth, exact@),
    ensures lra_arity_step_valid((LraArityNode::Args(args, i), depth, exact), _limit, step),
{
    use LraArityNode as Node;
    if i == args.len() {
        return LraArityStep::Done;
    }
    let head = (Node::Expr(&args[i]), depth, exact);
    let next = (Node::Args(args, i + 1), depth, exact);
    proof {
        let before = lra_arity_arg_view(args@, i as int);
        let after = lra_arity_arg_view(args@, i as int + 1);
        assert(after =~= before.drop_first());
        assert(before[0] == lra_affine_poly_view(args@[i as int]));
        let cap = usize::MAX as nat;
        let before_n = Seq::new(before.len(), |k: int| lra_poly_need(before[k], exact@, cap));
        let after_n = Seq::new(after.len(), |k: int| lra_poly_need(after[k], exact@, cap));
        assert(after_n =~= before_n.drop_first());
        assert(before_n[0] == lra_poly_need(before[0], exact@, cap));
        assert(lra_arity_weight(head) == lra_arity_poly_weight(before[0]));
        assert(lra_arity_weight(next) == lra_arity_args_weight(after));
        assert(lra_arity_required(head) == before_n[0]);
        assert(lra_arity_arg_view(args@, (i + 1) as int) == after);
        assert(lra_arity_required(next) == lra_needs_max(after_n));
        assert(lra_needs_max(before_n) == lra_need_max(before_n[0], lra_needs_max(after_n)));
    }
    LraArityStep::Two(head, next)
}

#[verifier::spinoff_prover]
fn lra_arity_children<'a>(frame: LraArityFrame<'a>, limit: usize) -> (step: LraArityStep<'a>)
    requires lra_arity_frame_valid(frame),
    ensures lra_arity_step_valid(frame, limit, step),
{
    use LraArityNode as Node;
    use LraArityStep::{Done, One, TooShort, Two};
    let (node, depth, exact) = frame;
    match node {
        Node::Query(q) => return match q {
            ExecutableQuery::Affine(p) => One((Node::Affine(p), depth, exact)),
            ExecutableQuery::Parametric(m) => One((Node::Matrix(m), depth, exact)),
            ExecutableQuery::Adom(p) => { let deeper = lra_arity_bind(depth, exact); One((Node::Query(p), deeper.0, deeper.1)) },
            ExecutableQuery::Neg(p) | ExecutableQuery::Prev(_, p) | ExecutableQuery::Once(_, p)
            | ExecutableQuery::Next(_, p) | ExecutableQuery::Eventually(_, p) => One((Node::Query(p), depth, exact)),
            ExecutableQuery::Conj(p, q) | ExecutableQuery::Disj(p, q)
            | ExecutableQuery::Since(_, p, q) | ExecutableQuery::Until(_, p, q) =>
                Two((Node::Query(p), depth, exact), (Node::Query(q), depth, exact)),
        },
        Node::Affine(p) => return match p {
            QueryPlan::Atom(a) => Two((Node::Expr(&a.lhs), depth, exact), (Node::Expr(&a.rhs), depth, exact)),
            QueryPlan::Rel { args, .. } => {
                let body = args.as_slice();
                proof {
                    let ps = Seq::new(args@.len(), |k: int| lra_affine_poly_view(args@[k]));
                    assert(lra_arity_arg_view(body@, 0) =~= ps);
                }
                return One((Node::Args(body, 0), depth, exact));
            },
            QueryPlan::Tp(idx) =>
                if lra_arity_var_fits(*idx, depth, exact, limit) { Done } else { TooShort },
            QueryPlan::Adom(p) | QueryPlan::Project(p) => { let deeper = lra_arity_bind(depth, exact); One((Node::Affine(p), deeper.0, deeper.1)) },
            QueryPlan::Neg(p) | QueryPlan::Prev(_, p) | QueryPlan::Once(_, p)
            | QueryPlan::Next(_, p) | QueryPlan::Eventually(_, p) => One((Node::Affine(p), depth, exact)),
            QueryPlan::Conj(p, q) | QueryPlan::Disj(p, q)
            | QueryPlan::Since(_, p, q) | QueryPlan::Until(_, p, q) =>
                Two((Node::Affine(p), depth, exact), (Node::Affine(q), depth, exact)),
        },
        Node::Matrix(m) => return match m {
            ParametricMatrix::Atom(a) => match &a.slope {
                Some(p) => Two((Node::Poly(p), depth, exact), (Node::Poly(&a.bound), depth, exact)),
                None => One((Node::Poly(&a.bound), depth, exact)),
            },
            ParametricMatrix::Neg(p) => One((Node::Matrix(p), depth, exact)),
            ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) =>
                Two((Node::Matrix(p), depth, exact), (Node::Matrix(q), depth, exact)),
        },
        Node::Expr(e) => return match e {
            ConstAffineExpr::Const(_c) => {
                assert(lra_poly_need(lra_const_view(*_c), exact@, usize::MAX as nat) == 0);
                return Done;
            },
            ConstAffineExpr::Var(idx) =>
                if lra_arity_var_fits(*idx, depth, exact, limit) { Done } else { TooShort },
            ConstAffineExpr::Add(p, q) | ConstAffineExpr::Sub(p, q) =>
                Two((Node::Expr(p), depth, exact), (Node::Expr(q), depth, exact)),
            ConstAffineExpr::Smul(_c, p) => {
                assert(lra_poly_need(lra_const_view(*_c), exact@, usize::MAX as nat) == 0);
                return One((Node::Expr(p), depth, exact));
            },
        },
        Node::Poly(p) => return match p {
            Poly::Const(_) => Done,
            Poly::Var(idx) => if lra_arity_var_fits(*idx, depth, exact, limit) { Done } else { TooShort },
            Poly::Add(p, q) | Poly::Sub(p, q) | Poly::Mul(p, q) =>
                Two((Node::Poly(p), depth, exact), (Node::Poly(q), depth, exact)),
        },
        Node::Args(args, i) => lra_arity_args_step(args, i, depth, exact, limit),
    }
}

spec fn lra_arity_work_weight(work: Seq<LraArityFrame>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lra_arity_work_weight(work.drop_last()) + lra_arity_weight(work.last()) }
}

spec fn lra_arity_work_ok(work: Seq<LraArityFrame>, limit: usize) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { lra_arity_work_ok(work.drop_last(), limit) && lra_arity_required(work.last()) <= limit }
}

spec fn lra_arity_valid_work(work: Seq<LraArityFrame>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { lra_arity_valid_work(work.drop_last()) && lra_arity_frame_valid(work.last()) }
}

proof fn lemma_lra_arity_push(work: Seq<LraArityFrame>, f: LraArityFrame, limit: usize)
    ensures
        lra_arity_work_weight(work.push(f)) == lra_arity_work_weight(work) + lra_arity_weight(f),
        lra_arity_work_ok(work.push(f), limit) == (lra_arity_work_ok(work, limit) && lra_arity_required(f) <= limit),
        lra_arity_valid_work(work.push(f)) == (lra_arity_valid_work(work) && lra_arity_frame_valid(f)),
{
    assert(work.push(f).drop_last() =~= work);
}

pub(crate) fn lra_arity_fits(q: &ExecutableQuery, limit: usize) -> (fits: bool)
    ensures fits == (lra_query_min_env_spec(*q) <= limit),
{
    let mut work = Vec::new();
    let first = (LraArityNode::Query(q), 0u128, Ghost(0nat));
    work.push(first);
    proof {
        lemma_lra_arity_push(Seq::empty(), first, limit);
    }
    while work.len() > 0
        invariant
            lra_arity_valid_work(work@),
            lra_arity_work_ok(work@, limit) == (lra_query_min_env_spec(*q) <= limit),
        decreases lra_arity_work_weight(work@),
    {
        let ghost prior = work@;
        let f = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior =~= rest.push(f));
            lemma_lra_arity_push(rest, f, limit);
        }
        let step = lra_arity_children(f, limit);
        match step {
            LraArityStep::TooShort => return false,
            LraArityStep::Done => {
                assert(lra_arity_weight(f) > 0);
            },
            LraArityStep::One(p) => {
                work.push(p);
                proof { lemma_lra_arity_push(rest, p, limit); }
            },
            LraArityStep::Two(p, q) => {
                work.push(q);
                work.push(p);
                proof {
                    lemma_lra_arity_push(rest, q, limit);
                    lemma_lra_arity_push(rest.push(q), p, limit);
                }
            },
        }
    }
    true
}

fn lra_philly_plan_is_wf(plan: &LraPhillyCollapsedPlan) -> (ok: bool)
    ensures ok == lra_philly_plan_wf_spec(*plan),
{
    let base = plan.plan();
    let body = base.body();
    let past = base.past();
    let future = base.future();
    let zero = ExactRat::zero();
    if !lra_query_is_wf(body)
        || !exact_rat_is_wf(past)
        || !exact_rat_is_wf(future)
        || past.lt_rat(&zero)
        || future.lt_rat(&zero)
    {
        return false;
    }
    if plan.requires_times_in_data_domain() != plan.sep_tp() {
        return false;
    }
    lra_arity_fits(body, plan.min_env_len())
}

/// Evaluate the certified plan on the anchor's horizon-local window.
/// When separation is enabled, each event's global index must appear in its snapshot.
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
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(LraPhillyRqcError::MalformedTrace);
    }
    if !lra_philly_env_is_wf(env) {
        return Err(LraPhillyRqcError::MalformedEnv);
    }
    if !lra_philly_plan_is_wf(plan) {
        return Err(LraPhillyRqcError::InvalidPlan);
    }
    if env.len() < plan.min_env_len() {
        return Err(LraPhillyRqcError::MalformedEnv);
    }
    if plan.requires_times_in_data_domain() && !lra_philly_event_times_in_snapshots(trace) {
        return Err(LraPhillyRqcError::TimesNotInDataDomain);
    }

    let result = crate::compiler::try_eval_plan(&plan.plan, trace, anchor, env);
    match result {
        Ok(b) => Ok(b),
        Err(NraEvalError::MalformedTrace) => Err(LraPhillyRqcError::MalformedTrace),
        Err(NraEvalError::MalformedEnv) => Err(LraPhillyRqcError::MalformedEnv),
        Err(NraEvalError::InvalidPlan) => Err(LraPhillyRqcError::InvalidPlan),
        Err(NraEvalError::Compile(err)) => Err(LraPhillyRqcError::Compile(err)),
    }
}

#[derive(Clone, Copy)]
enum IndexChange {
    Lift(usize),
    Template(usize),
    Project { slots: usize, depth: usize },
}

impl IndexChange {
    spec fn mapping(self) -> spec_fn(int) -> int {
        match self {
            Self::Lift(amount) => |v: int| v + amount as int,
            Self::Template(depth) => |v: int| if v < depth as int { depth as int - 1 - v } else { v - 1 },
            Self::Project { slots, depth } => |v: int| if v < depth as int { v } else { v + slots as int - 1 },
        }
    }

    spec fn apply(self, v: int) -> int {
        self.mapping()(v)
    }

    fn rename(self, v: usize) -> (res: PhillyResult<usize>)
        ensures
            match res {
                Ok(w) => w as int == self.apply(v as int),
                Err(LraPhillyRqcError::BinderIndexUnderflow) => self.apply(v as int) < 0,
                Err(LraPhillyRqcError::BinderIndexOverflow) => self.apply(v as int) > usize::MAX,
                Err(_) => false,
            },
    {
        match self {
            Self::Lift(amount) => {
                match v.checked_add(amount) {
                    Some(w) => Ok(w),
                    None => Err(LraPhillyRqcError::BinderIndexOverflow),
                }
            },
            Self::Template(depth) => {
                if v < depth {
                    Ok(depth - 1 - v)
                } else {
                    match v.checked_sub(1) {
                        Some(w) => Ok(w),
                        None => Err(LraPhillyRqcError::BinderIndexUnderflow),
                    }
                }
            },
            Self::Project { slots, depth } => {
                if v < depth {
                    return Ok(v);
                }
                let sum = (v as u128) + (slots as u128);
                let Some(projected) = sum.checked_sub(1) else {
                    return Err(LraPhillyRqcError::BinderIndexUnderflow);
                };
                if projected > usize::MAX as u128 {
                    Err(LraPhillyRqcError::BinderIndexOverflow)
                } else {
                    Ok(projected as usize)
                }
            },
        }
    }
}

fn lift_index(v: usize, amount: usize) -> (res: PhillyResult<usize>)
    ensures
        res == if v as int + amount > usize::MAX {
            Err(LraPhillyRqcError::BinderIndexOverflow)
        } else {
            Ok((v as int + amount) as usize)
        },
{
    IndexChange::Lift(amount).rename(v)
}

fn project_index(v: usize, slots: usize, depth: usize) -> (res: PhillyResult<usize>)
    ensures
        ({
            let w = IndexChange::Project { slots, depth }.apply(v as int);
            res == if w < 0 { Err(LraPhillyRqcError::BinderIndexUnderflow) }
                else if w > usize::MAX { Err(LraPhillyRqcError::BinderIndexOverflow) }
                else { Ok(w as usize) }
        }),
{
    IndexChange::Project { slots, depth }.rename(v)
}

spec fn renamed_poly(p: Poly, change: IndexChange) -> LraPoly {
    lra_rename_poly(lra_poly_view(p), change.mapping())
}

spec fn rename_value_models(values: Seq<Poly>) -> Seq<LraPoly> {
    values.map_values(|p: Poly| lra_poly_view(p))
}

spec fn rename_work_result(work: Seq<LraPolyStep>, values: Seq<LraPoly>, change: IndexChange) -> LraPoly
    decreases work.len(),
{
    if work.len() == 0 { values[0] } else {
        let rest = work.drop_last();
        match work.last() {
            LraPolyStep::Visit(p) =>
                rename_work_result(rest, values.push(renamed_poly(*p, change)), change),
            LraPolyStep::Combine(op) => rename_work_result(
                rest,
                values.drop_last().drop_last().push(
                    lra_poly_rebuild(op, values[values.len() - 2], values.last())),
                change,
            ),
        }
    }
}

proof fn lemma_rename_invalid(work: Seq<LraPolyStep>, values: Seq<LraPoly>, change: IndexChange, at: int)
    requires
        lra_work_ready(work, values.len()),
        0 <= at < values.len(),
        !lra_poly_indices_fit(values[at]),
    ensures !lra_poly_indices_fit(rename_work_result(work, values, change)),
    decreases work.len(),
{
    if work.len() != 0 {
        let rest = work.drop_last();
        match work.last() {
            LraPolyStep::Visit(p) => {
                let more = values.push(renamed_poly(*p, change));
                assert(more[at] == values[at]);
                lemma_rename_invalid(rest, more, change, at);
            },
            LraPolyStep::Combine(op) => {
                let next = values.drop_last().drop_last().push(
                    lra_poly_rebuild(op, values[values.len() - 2], values.last()));
                let next_at = if at < values.len() - 2 { at } else { values.len() - 2 };
                if at < values.len() - 2 {
                    assert(next[next_at] == values[at]);
                } else {
                    assert(next[next_at] == lra_poly_rebuild(op, values[values.len() - 2], values.last()));
                    assert(values.last() == values[values.len() - 1]);
                    match op { LraPolyOp::Add => {}, LraPolyOp::Sub => {}, LraPolyOp::Mul => {} }
                }
                lemma_rename_invalid(rest, next, change, next_at);
            },
        }
    }
}

proof fn lemma_rename_expand(
    work: Seq<LraPolyStep>, values: Seq<LraPoly>, change: IndexChange,
    op: LraPolyOp, a: &Poly, b: &Poly,
)
    requires lra_work_ready(work, values.len() + 1),
    ensures
        ({
            let expanded = work.push(LraPolyStep::Combine(op)).push(LraPolyStep::Visit(b)).push(LraPolyStep::Visit(a));
            &&& lra_work_ready(expanded, values.len())
            &&& lra_poly_work_size(expanded) == lra_poly_work_size(work) + 1 + lra_poly_size(*a) + lra_poly_size(*b)
            &&& rename_work_result(expanded, values, change) == rename_work_result(
                work, values.push(lra_rename_poly(
                    lra_poly_rebuild(op, lra_poly_view(*a), lra_poly_view(*b)), change.mapping())),
                change,
            )
        }),
{
    let combine = work.push(LraPolyStep::Combine(op));
    let right = combine.push(LraPolyStep::Visit(b));
    let expanded = right.push(LraPolyStep::Visit(a));
    assert(combine.drop_last() =~= work);
    assert(right.drop_last() =~= combine);
    assert(expanded.drop_last() =~= right);
    let next = values.push(renamed_poly(*a, change)).push(renamed_poly(*b, change));
    assert(next.drop_last().drop_last() =~= values);
    match op { LraPolyOp::Add => {}, LraPolyOp::Sub => {}, LraPolyOp::Mul => {} }
    reveal_with_fuel(lra_work_ready, 4);
    reveal_with_fuel(rename_work_result, 4);
    reveal_with_fuel(lra_poly_work_size, 4);
}

fn rename_poly(p: &Poly, change: IndexChange) -> (res: PhillyResult<Poly>)
    ensures
        match res {
            Ok(out) => lra_poly_view(out) == renamed_poly(*p, change),
            Err(err) => !lra_poly_indices_fit(renamed_poly(*p, change))
                && matches!(err, LraPhillyRqcError::BinderIndexOverflow | LraPhillyRqcError::BinderIndexUnderflow),
        },
{
    let mut work = Vec::new();
    let mut values: Vec<Poly> = Vec::new();
    work.push(LraPolyStep::Visit(p));
    proof {
        assert(work@ =~= seq![LraPolyStep::Visit(p)]);
        assert(work@.drop_last() =~= Seq::<LraPolyStep>::empty());
        assert(rename_value_models(values@) =~= Seq::<LraPoly>::empty());
        reveal_with_fuel(lra_work_ready, 2);
        reveal_with_fuel(rename_work_result, 2);
    }
    while work.len() > 0
        invariant
            lra_work_ready(work@, values@.len()),
            rename_work_result(work@, rename_value_models(values@), change) == renamed_poly(*p, change),
        decreases lra_poly_work_size(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_values = values@;
        let ghost models = rename_value_models(prior_values);
        let step = work.pop().unwrap();
        assert(work@ =~= prior_work.drop_last());
        let ghost resting = work@;
        let result = match step {
            LraPolyStep::Visit(node) => {
                match node {
                    Poly::Var(v) => {
                        let revised = match change.rename(*v) {
                            Ok(w) => w,
                            Err(err) => {
                                let ghost failed = models.push(renamed_poly(*node, change));
                                proof {
                                    assert(!lra_poly_indices_fit(failed[failed.len() - 1]));
                                    lemma_rename_invalid(resting, failed, change, failed.len() - 1);
                                }
                                return Err(err);
                            },
                        };
                        let value = Poly::Var(revised);
                        assert(lra_poly_view(value) == renamed_poly(*node, change));
                        values.push(value);
                        assert(rename_value_models(values@) =~= models.push(lra_poly_view(value)));
                        continue;
                    },
                    Poly::Const(q) => {
                        let value = Poly::Const(q.clone_rat());
                        assert(lra_poly_view(value) == renamed_poly(*node, change));
                        values.push(value);
                        assert(rename_value_models(values@) =~= models.push(lra_poly_view(value)));
                        continue;
                    },
                    Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                        let op = match node {
                            Poly::Add(_, _) => LraPolyOp::Add,
                            Poly::Sub(_, _) => LraPolyOp::Sub,
                            _ => LraPolyOp::Mul,
                        };
                        proof { lemma_rename_expand(resting, models, change, op, &**a, &**b); }
                        work.push(LraPolyStep::Combine(op));
                        work.push(LraPolyStep::Visit(&**b));
                        work.push(LraPolyStep::Visit(&**a));
                        assert(lra_poly_view(*node) == lra_poly_rebuild(op, lra_poly_view(**a), lra_poly_view(**b)));
                        assert(lra_poly_size(*node) == 2 + lra_poly_size(**a) + lra_poly_size(**b));
                        continue;
                    },
                }
            },
            LraPolyStep::Combine(op) => {
                let rhs = values.pop().unwrap();
                let lhs = values.pop().unwrap();
                lra_build_poly(op, lhs, rhs)
            },
        };
        let ghost earlier = values@;
        values.push(result);
        assert(rename_value_models(earlier) =~= models.drop_last().drop_last());
        assert(rename_value_models(values@) =~= rename_value_models(earlier).push(lra_poly_view(result)));
    }
    assert(values@.len() == 1);
    Ok(values.pop().unwrap())
}

fn check_collapse_inputs(sep_tp: bool, f: &CoreFormula) -> (res: PhillyResult<()>)
    ensures
        res == if !has_linear_ex_r_targets_spec(*f) {
            Err(LraPhillyRqcError::NonLinearExRTarget)
        } else if !sep_tp && !has_no_bound_real_lra_tp_spec(*f) {
            Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain)
        } else {
            Ok(())
        },
{
    if !has_linear_ex_r_targets(f) {
        return Err(LraPhillyRqcError::NonLinearExRTarget);
    }
    if !sep_tp && !has_no_bound_real_lra_tp(f) {
        return Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain);
    }
    Ok(())
}

fn make_arith_atom(op: CmpOp, lhs: Poly, rhs: Poly) -> (out: ArithAtom)
    ensures out.op == op, out.lhs == lhs, out.rhs == rhs,
{
    ArithAtom { op, lhs, rhs }
}

fn truth_formula(value: bool) -> (out: CoreFormula)
    ensures lra_formula_view(out) == lra_truth_formula(value),
{
    let lhs = ExactRat::zero();
    let rhs = if value { ExactRat::zero() } else { ExactRat::one() };
    proof { lemma_lra_value_zero_one(); }
    CoreFormula::Atom(make_arith_atom(CmpOp::Eq, Poly::Const(lhs), Poly::Const(rhs)))
}

fn equality_guard(target: usize, body: CoreFormula) -> (res: CoreFormula)
    ensures
        lra_formula_view(res) == lra_ex_adom(lra_conj(lra_eq_vars(0, target as int), lra_formula_view(body))),
{
    let eq = CoreFormula::Atom(make_arith_atom(CmpOp::Eq, Poly::Var(0), Poly::Var(target)));
    let both = CoreFormula::Conj(Box::new(eq), Box::new(body));
    reveal_with_fuel(lra_formula_view, 3);
    assert(lra_formula_view(both) == lra_conj(lra_eq_vars(0,target as int),lra_formula_view(body)));
    CoreFormula::ExAdom(Box::new(both))
}

spec fn no_target_pending(work: Seq<&Poly>, target: int) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true } else {
        no_target_pending(work.drop_last(), target) && lra_poly_no_target(lra_poly_view(*work.last()),target)
    }
}

spec fn no_target_weight(work: Seq<&Poly>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 } else {
        no_target_weight(work.drop_last()) + lra_poly_size(*work.last())
    }
}

proof fn lemma_no_target_push(work: Seq<&Poly>, p: &Poly, target: int)
    ensures
        no_target_pending(work.push(p),target) == (no_target_pending(work,target) && lra_poly_no_target(lra_poly_view(*p),target)),
        no_target_weight(work.push(p)) == no_target_weight(work) + lra_poly_size(*p),
{
    assert(work.push(p).drop_last() =~= work);
}

fn poly_no_target(p: &Poly, target: usize) -> (ok: bool)
    ensures ok == lra_poly_no_target(lra_poly_view(*p),target as int),
{
    let mut work = Vec::new();
    proof { lemma_no_target_push(work@,p,target as int); }
    work.push(p);
    while work.len() > 0
        invariant no_target_pending(work@,target as int) == lra_poly_no_target(lra_poly_view(*p),target as int),
        decreases no_target_weight(work@),
    {
        let ghost prior = work@;
        let node = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior =~= rest.push(node));
            lemma_no_target_push(rest,node,target as int);
        }
        match node {
            Poly::Var(v) if *v == target => return false,
            Poly::Add(lhs,rhs) | Poly::Sub(lhs,rhs) | Poly::Mul(lhs,rhs) => {
                proof {
                    lemma_no_target_push(rest,&**rhs,target as int);
                    lemma_no_target_push(rest.push(&**rhs),&**lhs,target as int);
                }
                work.push(&**rhs);
                work.push(&**lhs);
            },
            Poly::Var(_) | Poly::Const(_) => {},
        }
    }
    true
}

fn bind_active_slots(slots: usize, candidates: &mut Vec<CoreFormula>)
    requires old(candidates)@.len() > 0,
    ensures
        final(candidates)@.len() == old(candidates)@.len(),
        final(candidates)@.drop_last() == old(candidates)@.drop_last(),
        lra_formula_view(final(candidates)@.last()) == lra_bind_active_slots(slots as nat,lra_formula_view(old(candidates)@.last())),
{
    let ghost before = candidates@;
    let mut body = candidates.pop().unwrap();
    let mut remaining = slots;
    while remaining > 0
        invariant
            candidates@ == before.drop_last(),
            lra_bind_active_slots(remaining as nat, lra_formula_view(body))
                == lra_bind_active_slots(slots as nat,lra_formula_view(before.last())),
        decreases remaining,
    {
        body = CoreFormula::ExAdom(Box::new(body));
        remaining -= 1;
    }
    let ghost rest = candidates@;
    candidates.push(body);
    assert(candidates@.drop_last() =~= rest);
}

fn disjoin(mut candidates: Vec<CoreFormula>) -> (out: CoreFormula)
    ensures lra_formula_view(out) == lra_disjoin(candidates@.map_values(|f: CoreFormula| lra_formula_view(f))),
{
    let ghost before = candidates@;
    let ghost models = before.map_values(|p: CoreFormula| lra_formula_view(p));
    let mut result = truth_formula(false);
    proof { assert(models.skip(models.len() as int) =~= Seq::<LraFormula>::empty()); }
    while candidates.len() > 0
        invariant
            models == before.map_values(|p: CoreFormula| lra_formula_view(p)),
            candidates@.len() <= before.len(),
            candidates@ == before.take(candidates@.len() as int),
            lra_formula_view(result) == lra_disjoin(models.skip(candidates@.len() as int)),
        decreases candidates@.len(),
    {
        let ghost prior = candidates@;
        let p = candidates.pop().unwrap();
        proof {
            let at = candidates@.len() as int;
            assert(candidates@ =~= before.take(at));
            assert(0 <= at < before.len());
            assert(models.len() == before.len());
            assert(p == before[at]);
            assert(models.skip(at).len() == models.len()-at);
            assert(models.skip(at)[0] == models[at]);
            assert(models[at] == lra_formula_view(p));
            assert(models.skip(at).drop_first() =~= models.skip(at+1));
        }
        result = CoreFormula::Disj(Box::new(p),Box::new(result));
    }
    assert(models.skip(0) =~= models);
    result
}

#[derive(Clone, Copy)]
enum VirtualPoint<'a> {
    NegInf,
    Exact(&'a Poly),
    After(&'a Poly),
}

impl VirtualPoint<'_> {
    spec fn view(self) -> LraVirtualPoint {
        match self {
            Self::NegInf => LraVirtualPoint::NegInf,
            Self::Exact(p) => LraVirtualPoint::Exact(lra_poly_view(*p)),
            Self::After(p) => LraVirtualPoint::After(lra_poly_view(*p)),
        }
    }
}

fn subst_atom(
    atom: &ArithAtom,
    point: VirtualPoint<'_>,
    slots: usize,
    depth: usize,
) -> (res: PhillyResult<CoreFormula>)
    ensures
        ({
            let model = lra_subst_virtual_point(
                LraFormula::Atom(atom.op, lra_poly_view(atom.lhs), lra_poly_view(atom.rhs)),
                point.view(), slots as nat, depth as int,
            );
            match res {
                Ok(out) => lra_formula_view(out) == model,
                Err(err) => !lra_formula_indices_fit(model) && matches!(err, LraPhillyRqcError::BinderIndexOverflow | LraPhillyRqcError::BinderIndexUnderflow),
            }
        }),
{
    let project = IndexChange::Project { slots, depth };
    let extracted = extract_linear_atom(atom, depth);
    let ghost source = lra_formula_view(CoreFormula::Atom(*atom));
    let ghost model = lra_subst_virtual_point(source, point.view(), slots as nat, depth as int);
    match extracted {
        Some(LinearAtom::Free(a)) if poly_no_target(&a.lhs, depth) && poly_no_target(&a.rhs, depth) => {
            let ghost lhs = renamed_poly(a.lhs, project);
            let ghost rhs = renamed_poly(a.rhs, project);
            assert(model == LraFormula::Atom(a.op, lhs, rhs));
            let out = CoreFormula::Atom(make_arith_atom(
                a.op, rename_poly(&a.lhs, project)?, rename_poly(&a.rhs, project)?,
            ));
            assert(lra_formula_view(out) == model);
            Ok(out)
        },
        Some(LinearAtom::Unit(op, bound)) if poly_no_target(&bound, depth) => {
            let ghost projected = renamed_poly(bound, project);
            assert(model == lra_subst_unit(op, point.view(), projected, depth as int));
            match point {
                VirtualPoint::NegInf => {
                    let ans = eval_neg_inf_cmp(op);
                    proof { match op { CmpOp::Eq | CmpOp::Ne | CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {} } }
                    Ok(truth_formula(ans))
                },
                VirtualPoint::After(t) => {
                    let ghost model_t = lra_poly_view(*t);
                    assert(point.view() == LraVirtualPoint::After(model_t));
                    match op {
                        CmpOp::Eq => {
                            assert(model == lra_truth_formula(false));
                            Ok(truth_formula(false))
                        },
                        CmpOp::Ne => {
                            assert(model == lra_truth_formula(true));
                            Ok(truth_formula(true))
                        },
                        CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {
                            let ghost lifted_model = renamed_poly(*t, IndexChange::Lift(depth));
                            let preceded = matches!(op, CmpOp::Lt | CmpOp::Le);
                            proof {
                                if preceded {
                                    assert(model == LraFormula::Atom(CmpOp::Lt, lifted_model, projected));
                                } else {
                                    assert(model == LraFormula::Atom(CmpOp::Le, projected, lifted_model));
                                }
                            }
                            let bound = rename_poly(&bound, project)?;
                            let lifted = rename_poly(t, IndexChange::Lift(depth))?;
                            if preceded {
                                assert(model == LraFormula::Atom(CmpOp::Lt, lifted_model, projected));
                                Ok(CoreFormula::Atom(make_arith_atom(CmpOp::Lt, lifted, bound)))
                            } else {
                                assert(model == LraFormula::Atom(CmpOp::Le, projected, lifted_model));
                                Ok(CoreFormula::Atom(make_arith_atom(CmpOp::Le, bound, lifted)))
                            }
                        },
                    }
                },
                VirtualPoint::Exact(t) => {
                    let ghost lifted_model = renamed_poly(*t, IndexChange::Lift(depth));
                    assert(point.view() == LraVirtualPoint::Exact(lra_poly_view(*t)));
                    proof {
                        match op {
                            CmpOp::Eq => {}, CmpOp::Ne => {}, CmpOp::Lt => {},
                            CmpOp::Le => {}, CmpOp::Gt => {}, CmpOp::Ge => {},
                        }
                        assert(model == LraFormula::Atom(op, lifted_model, projected));
                    }
                    let bound = rename_poly(&bound, project)?;
                    let lifted = rename_poly(t, IndexChange::Lift(depth))?;
                    Ok(CoreFormula::Atom(make_arith_atom(op, lifted, bound)))
                },
            }
        },
        _ => {
            assert(model == lra_truth_formula(false));
            Ok(truth_formula(false))
        },
    }
}

fn contains_var(args: &[usize], target: usize) -> (found: bool)
    ensures found == args@.map_values(|v: usize| v as int).contains(target as int),
{
    let ghost vars = args@.map_values(|v: usize| v as int);
    let mut i = 0;
    while i < args.len()
        invariant
            i <= args@.len(),
            vars == args@.map_values(|v: usize| v as int),
            forall|j: int| 0 <= j < i ==> #[trigger] vars[j] != target as int,
        decreases args.len() - i,
    {
        if args[i] == target {
            assert(vars[i as int] == target as int);
            return true;
        }
        i += 1;
    }
    false
}

fn subst_relation(
    rel: &String, args: &[usize], _point: VirtualPoint<'_>, slots: usize, depth: usize,
) -> (res: PhillyResult<CoreFormula>)
    ensures
        ({
            let source = LraFormula::Rel(rel@, args@.map_values(|v: usize| v as int));
            let model = lra_subst_virtual_point(source,_point.view(),slots as nat,depth as int);
            match res {
                Ok(out) => lra_formula_view(out) == model,
                Err(err) => !lra_formula_indices_fit(model) && matches!(err, LraPhillyRqcError::BinderIndexOverflow | LraPhillyRqcError::BinderIndexUnderflow),
            }
        }),
{
    if contains_var(args, depth) {
        return Ok(truth_formula(false));
    }
    let ghost vars = args@.map_values(|v: usize| v as int);
    let ghost expected = Seq::new(vars.len(), |j: int|
        if vars[j] < depth as int { vars[j] } else { vars[j] + slots as int - 1 });
    let ghost source = LraFormula::Rel(rel@,vars);
    let ghost model = lra_subst_virtual_point(source,_point.view(),slots as nat,depth as int);
    proof {
        assert(!vars.contains(depth as int));
        let convert = |v: int| if v < depth as int { v } else { v + slots as nat - 1 };
        assert(Seq::new(vars.len(), |j: int| convert(vars[j])) =~= expected);
        assert(model == LraFormula::Rel(rel@,Seq::new(vars.len(), |j: int| convert(vars[j]))));
    }
    let mut renamed = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len()
        invariant
            i == renamed@.len(),
            i <= args@.len(),
            vars == args@.map_values(|v: usize| v as int),
            !vars.contains(depth as int),
            source == LraFormula::Rel(rel@,vars),
            model == lra_subst_virtual_point(source,_point.view(),slots as nat,depth as int),
            model == LraFormula::Rel(rel@,expected),
            expected == Seq::new(vars.len(), |j: int|
                if vars[j] < depth as int { vars[j] } else { vars[j] + slots as int - 1 }),
            forall|j: int| 0 <= j < i ==> (#[trigger] renamed@[j]) as int == expected[j],
        decreases args.len()-i,
    {
        let ghost prior = renamed@;
        let v = args[i];
        let ghost change = IndexChange::Project { slots, depth };
        assert(vars[i as int] == v as int);
        assert(expected[i as int] == change.apply(v as int));
        proof {
            if lra_formula_indices_fit(model) {
                lemma_rel_argument_fit(rel@,expected,i as int);
            }
        }
        let w = project_index(v, slots, depth)?;
        renamed.push(w);
        assert(w as int == expected[i as int]);
        assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] renamed@[j]) as int == expected[j] by {
            if j < i { assert(renamed@[j] == prior[j]); }
        }
        i += 1;
    }
    assert(Seq::new(renamed@.len(), |j: int| renamed@[j] as int) =~= expected);
    let name = rel.clone();
    assert(name@ == rel@);
    let out = CoreFormula::Rel { rel: name, args: renamed };
    assert(lra_formula_view(out) == LraFormula::Rel(rel@,expected));
    Ok(out)
}

fn subst_timepoint(v: usize, _point: VirtualPoint<'_>, slots: usize, depth: usize) -> (res: PhillyResult<CoreFormula>)
    ensures
        ({
            let expected = lra_subst_virtual_point(LraFormula::Tp(v as int),_point.view(),slots as nat,depth as int);
            match res {
                Ok(out) => lra_formula_view(out) == expected,
                Err(e) => !lra_formula_indices_fit(expected)
                    && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow),
            }
        }),
{
    if v == depth {
        Ok(truth_formula(false))
    } else {
        Ok(CoreFormula::Tp(project_index(v,slots,depth)?))
    }
}

fn check_philly_compile_input(sep_tp: bool, f: &CoreFormula) -> (out: PhillyResult<(ExactRat, ExactRat)>)
    ensures
        match out {
            Ok((past,future)) => {
                let h = lra_formula_horizon(lra_formula_view(*f));
                &&& lra_philly_input_error_spec(sep_tp,*f).is_none()
                &&& past.wf() && future.wf()
                &&& h.0 == Some(lra_rat_value(past.view_rat()))
                &&& h.1 == Some(lra_rat_value(future.view_rat()))
                &&& rat_le((0,1),past.view_rat())
                &&& rat_le((0,1),future.view_rat())
            },
            Err(err) => lra_philly_input_error_spec(sep_tp,*f) == Some(err),
        },
{
    if !crate::compiler::lra_source_is_wf(f) {
        return Err(LraPhillyRqcError::Compile(CompileError::MalformedInterval));
    }
    if !crate::compiler::lra_source_guarded(f) {
        return Err(LraPhillyRqcError::Compile(CompileError::UnguardedAdom));
    }
    check_collapse_inputs(sep_tp,f)?;
    let horizon = f.horizon_wf();
    let (Some(past), Some(future)) = (horizon.past, horizon.future) else {
        return Err(LraPhillyRqcError::Compile(CompileError::UnboundedHorizon));
    };
    proof {
        let p = past.view_rat();
        let f = future.view_rat();
        assert(lra_rat_value(p) < 0real <==> p.0 < 0)
            by (nonlinear_arith) requires p.1 > 0;
        assert(lra_rat_value(f) < 0real <==> f.0 < 0)
            by (nonlinear_arith) requires f.1 > 0;
    }
    let zero = ExactRat::zero();
    if past.lt_rat(&zero) || future.lt_rat(&zero) {
        Err(LraPhillyRqcError::Compile(CompileError::MalformedInterval))
    } else {
        Ok((past,future))
    }
}

fn compile_affine_constant(p: &Poly) -> (out: Option<ExactRat>)
    ensures
        bound_constant_view(out) == lra_poly_constant(lra_poly_view(*p)),
        match out { Some(q) => q.wf(), None => true },
{
    match lra_fold_poly(p,None) {
        Some((_, Poly::Const(ref q))) => Some(q.clone_rat()),
        Some(_) => unreachable!(),
        None => None,
    }
}

spec fn bound_constant_view(out: Option<ExactRat>) -> Option<real> {
    match out { Some(q) => Some(lra_rat_value(q.view_rat())), None => None }
}

enum AffineStep<'a> {
    Visit(&'a Poly),
    Add,
    Sub,
    Scale(ExactRat),
}

spec fn affine_weight(tasks: Seq<AffineStep>) -> nat
    decreases tasks.len(),
{
    if tasks.len() == 0 { 0 } else {
        affine_weight(tasks.drop_last()) + match tasks.last() {
            AffineStep::Visit(p) => lra_poly_size(*p),
            _ => 1nat,
        }
    }
}

spec fn affine_ready(tasks: Seq<AffineStep>, n: nat) -> bool
    decreases tasks.len(),
{
    if tasks.len() == 0 { n == 1 } else {
        let tail = tasks.drop_last();
        match tasks.last() {
            AffineStep::Visit(_) => affine_ready(tail,n+1),
            AffineStep::Add | AffineStep::Sub => n >= 2 && affine_ready(tail,(n-1) as nat),
            AffineStep::Scale(_) => n >= 1 && affine_ready(tail,n),
        }
    }
}

spec fn compiled_affine_map(values: Seq<ConstAffineExpr>) -> Seq<Option<LraPoly>> {
    values.map_values(|a: ConstAffineExpr| Some(lra_affine_poly_view(a)))
}

spec fn combine_affine(op: LraPolyOp, lhs: Option<LraPoly>, rhs: Option<LraPoly>) -> Option<LraPoly> {
    match (lhs,rhs) {
        (Some(a),Some(b)) => Some(lra_poly_rebuild(op,a,b)),
        _ => None,
    }
}

spec fn affine_result(tasks: Seq<AffineStep>, values: Seq<Option<LraPoly>>) -> Option<LraPoly>
    decreases tasks.len(),
{
    if tasks.len() == 0 { values[0] } else {
        let tail = tasks.drop_last();
        let top = values.last();
        let left = values[values.len()-2];
        match tasks.last() {
            AffineStep::Visit(p) => affine_result(tail,values.push(lra_compile_affine(lra_poly_view(*p)))),
            AffineStep::Add => affine_result(tail, values.drop_last().drop_last().push(combine_affine(LraPolyOp::Add,left,top))),
            AffineStep::Sub => affine_result(tail, values.drop_last().drop_last().push(combine_affine(LraPolyOp::Sub,left,top))),
            AffineStep::Scale(q) => affine_result(tail,values.drop_last().push(combine_affine(LraPolyOp::Mul,Some(lra_const_view(q)),top))),
        }
    }
}

proof fn lemma_affine_push(tasks: Seq<AffineStep>, item: AffineStep)
    ensures
        tasks.push(item).drop_last() == tasks,
        tasks.push(item).last() == item,
        affine_weight(tasks.push(item)) == affine_weight(tasks) + match item {
            AffineStep::Visit(p) => lra_poly_size(*p),
            _ => 1nat,
        },
{
    assert(tasks.push(item).drop_last() =~= tasks);
}

proof fn lemma_affine_failure(tasks: Seq<AffineStep>, values: Seq<Option<LraPoly>>, bad: int)
    requires affine_ready(tasks,values.len()), 0 <= bad < values.len(), values[bad].is_none(),
    ensures affine_result(tasks,values).is_none(),
    decreases tasks.len(),
{
    if tasks.len() > 0 {
        let tail = tasks.drop_last();
        let top = values.last();
        let left = values[values.len()-2];
        assert(top == values[values.len()-1]);
        match tasks.last() {
            AffineStep::Visit(p) =>
                lemma_affine_failure(tail,values.push(lra_compile_affine(lra_poly_view(*p))),bad),
            AffineStep::Add | AffineStep::Sub => {
                let op = if tasks.last() is Add { LraPolyOp::Add } else { LraPolyOp::Sub };
                let next = values.drop_last().drop_last().push(combine_affine(op,left,top));
                let at = if bad < next.len() - 1 { bad } else { next.len() - 1 };
                lemma_affine_failure(tail,next,at);
            },
            AffineStep::Scale(q) => {
                let next = values.drop_last().push(combine_affine(LraPolyOp::Mul,Some(lra_const_view(q)),top));
                lemma_affine_failure(tail,next,bad);
            },
        }
    }
}

fn compile_affine_direct(p: &Poly) -> (out: Result<ConstAffineExpr,CompileError>)
    ensures
        match out {
            Ok(expr) => Some(lra_affine_poly_view(expr)) == lra_compile_affine(lra_poly_view(*p)),
            Err(e) => e == CompileError::NonAffineProduct && lra_compile_affine(lra_poly_view(*p)).is_none(),
        },
{
    let mut tasks = Vec::new();
    let mut values: Vec<ConstAffineExpr> = Vec::new();
    proof {
        lemma_affine_push(tasks@,AffineStep::Visit(p));
        assert(compiled_affine_map(values@) =~= Seq::<Option<LraPoly>>::empty());
        reveal_with_fuel(affine_ready,2);
        reveal_with_fuel(affine_result,2);
    }
    tasks.push(AffineStep::Visit(p));
    while tasks.len() > 0
        invariant
            affine_ready(tasks@,values@.len()),
            affine_result(tasks@,compiled_affine_map(values@)) == lra_compile_affine(lra_poly_view(*p)),
        decreases affine_weight(tasks@),
    {
        let ghost prior = tasks@;
        let ghost models = compiled_affine_map(values@);
        let task = tasks.pop().unwrap();
        let ghost tail = tasks@;
        assert(prior =~= tail.push(task));
        proof { lemma_affine_push(tail,task); }
        let result = match task {
            AffineStep::Visit(node) => {
                match node {
                    Poly::Const(q) => {
                        if !exact_rat_is_wf(q) {
                            proof {
                                assert(lra_compile_affine(lra_poly_view(*node)).is_none());
                                lemma_affine_failure(tail,models.push(None),models.len() as int);
                            }
                            return Err(CompileError::NonAffineProduct);
                        }
                        ConstAffineExpr::Const(q.clone_rat())
                    },
                    Poly::Var(v) => ConstAffineExpr::Var(*v),
                    Poly::Add(lhs,rhs) | Poly::Sub(lhs,rhs) => {
                        let join = if matches!(node,Poly::Add(..)) { AffineStep::Add } else { AffineStep::Sub };
                        let ghost a = lra_compile_affine(lra_poly_view(**lhs));
                        let ghost b = lra_compile_affine(lra_poly_view(**rhs));
                        proof {
                            let s = tail.push(join);
                            let r = s.push(AffineStep::Visit(&**rhs));
                            lemma_affine_push(tail,join);
                            lemma_affine_push(s,AffineStep::Visit(&**rhs));
                            lemma_affine_push(r,AffineStep::Visit(&**lhs));
                            assert(models.push(a).push(b).drop_last().drop_last() =~= models);
                            reveal_with_fuel(affine_ready,4);
                            reveal_with_fuel(affine_result,4);
                        }
                        tasks.push(join);
                        tasks.push(AffineStep::Visit(&**rhs));
                        tasks.push(AffineStep::Visit(&**lhs));
                        continue;
                    },
                    Poly::Mul(lhs,rhs) => {
                        let (factor, rest) = if let Some(q) = compile_affine_constant(lhs) {
                            (q,&**rhs)
                        } else if let Some(q) = compile_affine_constant(rhs) {
                            (q,&**lhs)
                        } else {
                            proof {
                                assert(lra_compile_affine(lra_poly_view(*node)).is_none());
                                lemma_affine_failure(tail,models.push(None),models.len() as int);
                            }
                            return Err(CompileError::NonAffineProduct);
                        };
                        let op = AffineStep::Scale(factor);
                        proof {
                            let s = tail.push(op);
                            lemma_affine_push(tail,op);
                            lemma_affine_push(s,AffineStep::Visit(rest));
                            let v = lra_compile_affine(lra_poly_view(*rest));
                            assert(models.push(v).drop_last() =~= models);
                            reveal_with_fuel(affine_ready,3);
                            reveal_with_fuel(affine_result,3);
                            assert(lra_compile_affine(lra_poly_view(*node))
                                == combine_affine(LraPolyOp::Mul,Some(lra_const_view(factor)),v));
                        }
                        tasks.push(op);
                        tasks.push(AffineStep::Visit(rest));
                        continue;
                    },
                }
            },
            AffineStep::Add => {
                let rhs = values.pop().unwrap();
                let lhs = values.pop().unwrap();
                ConstAffineExpr::Add(Box::new(lhs),Box::new(rhs))
            },
            AffineStep::Sub => {
                let rhs = values.pop().unwrap();
                let lhs = values.pop().unwrap();
                ConstAffineExpr::Sub(Box::new(lhs),Box::new(rhs))
            },
            AffineStep::Scale(q) => {
                let term = values.pop().unwrap();
                ConstAffineExpr::Smul(q,Box::new(term))
            },
        };
        let ghost previous = values@;
        values.push(result);
        assert(compiled_affine_map(values@) =~= compiled_affine_map(previous).push(Some(lra_affine_poly_view(result))));
        assert(compiled_affine_map(previous) =~= match task {
            AffineStep::Visit(_) => models,
            AffineStep::Scale(_) => models.drop_last(),
            _ => models.drop_last().drop_last(),
        });
    }
    Ok(values.pop().unwrap())
}

#[derive(Clone, Copy)]
enum LowerStep<'a> {
    Visit(&'a CoreFormula),
    Neg,
    Prev(&'a Interval),
    Once(&'a Interval),
    Next(&'a Interval),
    Eventually(&'a Interval),
    ExAdom,
    ExR,
    Conj,
    Disj,
    Since(&'a Interval),
    Until(&'a Interval),
}

spec fn lower_unary(op: LowerStep) -> bool {
    matches!(op, LowerStep::Neg | LowerStep::Prev(_) | LowerStep::Once(_) | LowerStep::Next(_) | LowerStep::Eventually(_) | LowerStep::ExAdom | LowerStep::ExR)
}

spec fn lower_binary(op: LowerStep) -> bool {
    matches!(op, LowerStep::Conj | LowerStep::Disj | LowerStep::Since(_) | LowerStep::Until(_))
}

spec fn lower_combine(op: LowerStep, left: Option<LraFormula>, top: Option<LraFormula>) -> Option<LraFormula> {
    match op {
        LowerStep::Neg => lra_affine_unary(LraUnary::Neg, top),
        LowerStep::Prev(iv) => lra_affine_unary(LraUnary::Prev(*iv), top),
        LowerStep::Once(iv) => lra_affine_unary(LraUnary::Once(*iv), top),
        LowerStep::Next(iv) => lra_affine_unary(LraUnary::Next(*iv), top),
        LowerStep::Eventually(iv) => lra_affine_unary(LraUnary::Eventually(*iv), top),
        LowerStep::ExAdom => lra_affine_unary(LraUnary::ExAdom, top),
        LowerStep::ExR => lra_affine_unary(LraUnary::ExR, top),
        LowerStep::Conj => lra_affine_binary(LraBinary::Conj, left, top),
        LowerStep::Disj => lra_affine_binary(LraBinary::Disj, left, top),
        LowerStep::Since(iv) => lra_affine_binary(LraBinary::Since(*iv), left, top),
        LowerStep::Until(iv) => lra_affine_binary(LraBinary::Until(*iv), left, top),
        LowerStep::Visit(_) => None,
    }
}

enum LowerBranch<'a> {
    Unary(LowerStep<'a>, &'a CoreFormula),
    Binary(LowerStep<'a>, &'a CoreFormula, &'a CoreFormula),
    Leaf,
}

fn lower_branch(f: &CoreFormula) -> (out: LowerBranch<'_>)
    ensures
        match out {
            LowerBranch::Leaf => matches!(f,CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) | CoreFormula::ExR(_)),
            LowerBranch::Unary(op,p) => {
                &&& lower_unary(op)
                &&& !(op is ExR)
                &&& lra_no_ex_r_formula_size(*f) == 1+lra_no_ex_r_formula_size(*p)
                &&& (is_no_ex_r_spec(*f) ==> is_no_ex_r_spec(*p))
                &&& Some(lra_formula_view(*f)) == lower_combine(op,None,Some(lra_formula_view(*p)))
                &&& lra_compile_body(lra_formula_view(*f)) ==
                    lower_combine(op,None,lra_compile_body(lra_formula_view(*p)))
            },
            LowerBranch::Binary(op,p,q) => {
                &&& lower_binary(op)
                &&& lra_no_ex_r_formula_size(*f) == 1+lra_no_ex_r_formula_size(*p)+lra_no_ex_r_formula_size(*q)
                &&& (is_no_ex_r_spec(*f) ==> is_no_ex_r_spec(*p) && is_no_ex_r_spec(*q))
                &&& Some(lra_formula_view(*f)) == lower_combine(op,Some(lra_formula_view(*p)),Some(lra_formula_view(*q)))
                &&& lra_compile_body(lra_formula_view(*f)) ==
                    lower_combine(op,lra_compile_body(lra_formula_view(*p)),lra_compile_body(lra_formula_view(*q)))
            },
        },
{
    match f {
        CoreFormula::Neg(p) => LowerBranch::Unary(LowerStep::Neg,&**p),
        CoreFormula::Prev(iv,p) => LowerBranch::Unary(LowerStep::Prev(iv),&**p),
        CoreFormula::Once(iv,p) => LowerBranch::Unary(LowerStep::Once(iv),&**p),
        CoreFormula::Next(iv,p) => LowerBranch::Unary(LowerStep::Next(iv),&**p),
        CoreFormula::Eventually(iv,p) => LowerBranch::Unary(LowerStep::Eventually(iv),&**p),
        CoreFormula::ExAdom(p) => LowerBranch::Unary(LowerStep::ExAdom,&**p),
        CoreFormula::Conj(p,q) => LowerBranch::Binary(LowerStep::Conj,&**p,&**q),
        CoreFormula::Disj(p,q) => LowerBranch::Binary(LowerStep::Disj,&**p,&**q),
        CoreFormula::Since(iv,p,q) => LowerBranch::Binary(LowerStep::Since(iv),&**p,&**q),
        CoreFormula::Until(iv,p,q) => LowerBranch::Binary(LowerStep::Until(iv),&**p,&**q),
        _ => LowerBranch::Leaf,
    }
}

fn copy_interval(iv: &Interval) -> (out: Interval)
    ensures out == *iv,
{
    use crate::interval::RightBound;
    let right = match &iv.right {
        RightBound::Infinite => RightBound::Infinite,
        RightBound::Finite(q) => RightBound::Finite(q.clone_rat()),
    };
    Interval { left: iv.left.clone_rat(), right, left_open: iv.left_open, right_open: iv.right_open }
}

fn lower_build_unary(op: LowerStep, p: QueryPlan) -> (out: QueryPlan)
    requires lower_unary(op),
    ensures lra_query_formula_view(out) == lower_combine(op,None,lra_query_formula_view(p)),
{
    match op {
        LowerStep::Neg => QueryPlan::Neg(Box::new(p)),
        LowerStep::Prev(iv) => QueryPlan::Prev(copy_interval(iv),Box::new(p)),
        LowerStep::Once(iv) => QueryPlan::Once(copy_interval(iv),Box::new(p)),
        LowerStep::Next(iv) => QueryPlan::Next(copy_interval(iv),Box::new(p)),
        LowerStep::Eventually(iv) => QueryPlan::Eventually(copy_interval(iv),Box::new(p)),
        LowerStep::ExAdom => QueryPlan::Adom(Box::new(p)),
        LowerStep::ExR => QueryPlan::Project(Box::new(p)),
        _ => unreachable!(),
    }
}

fn lower_build_binary(op: LowerStep, p: QueryPlan, q: QueryPlan) -> (out: QueryPlan)
    requires lower_binary(op),
    ensures lra_query_formula_view(out) == lower_combine(op,lra_query_formula_view(p),lra_query_formula_view(q)),
{
    match op {
        LowerStep::Conj => QueryPlan::Conj(Box::new(p),Box::new(q)),
        LowerStep::Disj => QueryPlan::Disj(Box::new(p),Box::new(q)),
        LowerStep::Since(iv) => QueryPlan::Since(copy_interval(iv),Box::new(p),Box::new(q)),
        LowerStep::Until(iv) => QueryPlan::Until(copy_interval(iv),Box::new(p),Box::new(q)),
        _ => unreachable!(),
    }
}

fn lower_relation_vars(args: &[usize]) -> (out: Vec<ConstAffineExpr>)
    ensures
        out@.len() == args@.len(),
        forall|i: int| 0 <= i < args@.len() ==> (#[trigger] out@[i]) == ConstAffineExpr::Var(args@[i]),
{
    let mut out = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len()
        invariant
            i <= args@.len(), out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]) == ConstAffineExpr::Var(args@[j]),
        decreases args.len()-i,
    {
        let v = args[i];
        let ghost prior = out@;
        out.push(ConstAffineExpr::Var(v));
        assert forall|j: int| 0 <= j <= i implies (#[trigger] out@[j]) == ConstAffineExpr::Var(args@[j]) by {
            if j < i { assert(out@[j] == prior[j]); }
        }
        i += 1;
    }
    out
}

fn lower_leaf(f: &CoreFormula) -> (out: PhillyResult<QueryPlan>)
    requires
        matches!(f,CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) | CoreFormula::ExR(_)),
        is_no_ex_r_spec(*f),
    ensures
        match out {
            Ok(q) => lra_query_formula_view(q) == lra_compile_body(lra_formula_view(*f)) && lra_query_formula_view(q).is_some(),
            Err(err) => err == LraPhillyRqcError::Compile(CompileError::NonAffineProduct)
                && lra_compile_body(lra_formula_view(*f)).is_none(),
        },
{
    match f {
        CoreFormula::Atom(a) => {
            let lhs = match compile_affine_direct(&a.lhs) {
                Ok(x) => x, Err(e) => return Err(LraPhillyRqcError::Compile(e)),
            };
            let rhs = match compile_affine_direct(&a.rhs) {
                Ok(x) => x, Err(e) => return Err(LraPhillyRqcError::Compile(e)),
            };
            Ok(QueryPlan::Atom(ConstAffineAtom { op: a.op, lhs, rhs }))
        },
        CoreFormula::Rel { rel, args } => {
            let lowered = lower_relation_vars(args.as_slice());
            let rel2 = rel.clone();
            proof {
                assert forall|i: int| 0 <= i < lowered@.len() implies
                    #[trigger] lra_affine_var(lowered@[i]) == Some(args@[i] as int) by {
                    assert(lowered@[i] == ConstAffineExpr::Var(args@[i]));
                }
                assert(Seq::new(lowered@.len(), |k: int| lra_affine_var(lowered@[k]).unwrap()) =~= Seq::new(args@.len(),|k: int| args@[k] as int));
            }
            Ok(QueryPlan::Rel { rel: rel2, args: lowered })
        },
        CoreFormula::Tp(v) => Ok(QueryPlan::Tp(*v)),
        _ => Err(LraPhillyRqcError::Compile(CompileError::NonAffineProduct)),
    }
}

spec fn lower_weight(tasks: Seq<LowerStep>) -> nat
    decreases tasks.len(),
{
    if tasks.len() == 0 { 0 } else {
        lower_weight(tasks.drop_last()) + match tasks.last() {
            LowerStep::Visit(f) => 2 * lra_no_ex_r_formula_size(*f),
            _ => 1nat,
        }
    }
}

spec fn lower_ready(tasks: Seq<LowerStep>, n: nat) -> bool
    decreases tasks.len(),
{
    if tasks.len() == 0 { n == 1 } else {
        let tail = tasks.drop_last();
        match tasks.last() {
            LowerStep::Visit(f) => is_no_ex_r_spec(*f) && lower_ready(tail,n+1),
            op if lower_unary(op) => n >= 1 && lower_ready(tail,n),
            _ => n >= 2 && lower_ready(tail,(n-1) as nat),
        }
    }
}

spec fn lower_value_views(values: Seq<QueryPlan>) -> Seq<Option<LraFormula>> {
    values.map_values(|p: QueryPlan| lra_query_formula_view(p))
}

spec fn lower_result(tasks: Seq<LowerStep>, values: Seq<Option<LraFormula>>) -> Option<LraFormula>
    decreases tasks.len(),
{
    if tasks.len() == 0 { values[0] } else {
        let tail = tasks.drop_last();
        let top = values.last();
        let left = values[values.len()-2];
        match tasks.last() {
            LowerStep::Visit(p) => lower_result(tail,values.push(lra_compile_body(lra_formula_view(*p)))),
            op if lower_unary(op) => lower_result(tail,values.drop_last().push(lower_combine(op,None,top))),
            op => lower_result(tail,values.drop_last().drop_last().push(lower_combine(op,left,top))),
        }
    }
}

proof fn lemma_lower_push(tasks: Seq<LowerStep>, step: LowerStep)
    ensures
        tasks.push(step).drop_last() == tasks,
        tasks.push(step).last() == step,
        lower_weight(tasks.push(step)) == lower_weight(tasks) + match step {
            LowerStep::Visit(f) => 2*lra_no_ex_r_formula_size(*f),
            _ => 1nat,
        },
{
    assert(tasks.push(step).drop_last() =~= tasks);
}

proof fn lemma_lower_fail(tasks: Seq<LowerStep>, values: Seq<Option<LraFormula>>, bad: int)
    requires lower_ready(tasks,values.len()), 0 <= bad < values.len(), values[bad].is_none(),
    ensures lower_result(tasks,values).is_none(),
    decreases tasks.len(),
{
    if tasks.len() > 0 {
        let tail = tasks.drop_last();
        let top = values.last();
        let left = values[values.len()-2];
        assert(top == values[values.len()-1]);
        match tasks.last() {
            LowerStep::Visit(f) => lemma_lower_fail(tail,values.push(lra_compile_body(lra_formula_view(*f))),bad),
            op if lower_unary(op) => {
                let next = values.drop_last().push(lower_combine(op,None,top));
                lemma_lower_fail(tail,next,bad);
            },
            op => {
                let next = values.drop_last().drop_last().push(lower_combine(op,left,top));
                let at = if bad < next.len()-1 { bad } else { next.len()-1 };
                lemma_lower_fail(tail,next,at);
            },
        }
    }
}

pub(crate) fn compile_lra_leaf(f: &CoreFormula) -> (out: Option<QueryPlan>)
    requires
        *f is Tp || *f is Rel || *f is Atom,
        core_formula_all_wf_spec(*f),
    ensures
        match out {
            Some(q) => (forall|t: IndexedTrace, i: int, e: Seq<real>, lo: int, hi: int|
                #[trigger] crate::compiler::lra_eval_tree(lra_affine_eval_tree(q), t, i, e, lo, hi)
                    == crate::compiler::lra_eval_tree(crate::compiler::lra_formula_eval_tree(lra_formula_view(*f)), t, i, e, lo, hi))
                && (forall|d: nat, cap: nat|
                    #[trigger] lra_eval_tree_need(lra_affine_eval_tree(q), d, cap)
                        == lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(lra_formula_view(*f)), d, cap)),
            None => lra_compile_body(lra_formula_view(*f)).is_none(),
        },
{
    proof {
        assert(is_no_ex_r_spec(*f));
    }
    let q = match lower_leaf(f) {
        Ok(query) => query,
        Err(_) => return None,
    };
    proof {
        let source = lra_formula_view(*f);
        let body = lra_compile_body(source).unwrap();
        lemma_affine_plan_view(q, body);
        assert forall|t: IndexedTrace, i: int, e: Seq<real>, lo: int, hi: int|
            #[trigger] crate::compiler::lra_eval_tree(lra_affine_eval_tree(q), t, i, e, lo, hi)
                == crate::compiler::lra_eval_tree(crate::compiler::lra_formula_eval_tree(source), t, i, e, lo, hi) by {
            if let LraFormula::Atom(_, x, y) = source {
                lemma_compile_affine_sound(x, lra_compile_affine(x).unwrap(), e, 0, 0);
                lemma_compile_affine_sound(y, lra_compile_affine(y).unwrap(), e, 0, 0);
            }
        }
        assert forall|d: nat, cap: nat|
            #[trigger] lra_eval_tree_need(lra_affine_eval_tree(q), d, cap)
                == lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(source), d, cap) by {
            lemma_lower_arity_and_wf(source, body, d, cap);
        }
    }
    Some(q)
}


fn compile_body_direct(f: &CoreFormula) -> (out: PhillyResult<ExecutableQuery>)
    requires is_no_ex_r_spec(*f),
    ensures
        match out {
            Ok(q) => lra_affine_query_view(q) == lra_compile_body(lra_formula_view(*f))
                && lra_affine_query_view(q).is_some(),
            Err(e) => e == LraPhillyRqcError::Compile(CompileError::NonAffineProduct)
                && lra_compile_body(lra_formula_view(*f)).is_none(),
        },
{
    let mut tasks = Vec::new();
    let mut values: Vec<QueryPlan> = Vec::new();
    proof {
        lemma_lower_push(tasks@,LowerStep::Visit(f));
        assert(lower_value_views(values@) =~= Seq::<Option<LraFormula>>::empty());
        reveal_with_fuel(lower_ready,2);
        reveal_with_fuel(lower_result,2);
    }
    tasks.push(LowerStep::Visit(f));
    while tasks.len() > 0
        invariant
            lower_ready(tasks@,values@.len()),
            lower_result(tasks@,lower_value_views(values@)) == lra_compile_body(lra_formula_view(*f)),
            forall|i: int| 0 <= i < values@.len() ==> #[trigger] lra_query_formula_view(values@[i]).is_some(),
        decreases lower_weight(tasks@),
    {
        let ghost prior = tasks@;
        let ghost models = lower_value_views(values@);
        let task = tasks.pop().unwrap();
        let ghost tail = tasks@;
        assert(prior =~= tail.push(task));
        proof { lemma_lower_push(tail,task); }
        let value = match task {
            LowerStep::Visit(node) => {
                match lower_branch(node) {
                    LowerBranch::Leaf => match lower_leaf(node) {
                        Ok(q) => q,
                        Err(e) => {
                            proof { lemma_lower_fail(tail,models.push(None),models.len() as int); }
                            return Err(e);
                        },
                    },
                    LowerBranch::Unary(op,p) => {
                        proof {
                            let s = tail.push(op);
                            lemma_lower_push(tail,op);
                            lemma_lower_push(s,LowerStep::Visit(p));
                            let v = lra_compile_body(lra_formula_view(*p));
                            assert(models.push(v).drop_last() =~= models);
                            reveal_with_fuel(lower_ready,3);
                            reveal_with_fuel(lower_result,3);
                        }
                        tasks.push(op);
                        tasks.push(LowerStep::Visit(p));
                        continue;
                    },
                    LowerBranch::Binary(op,p,q) => {
                        proof {
                            let s = tail.push(op);
                            let r = s.push(LowerStep::Visit(q));
                            lemma_lower_push(tail,op);
                            lemma_lower_push(s,LowerStep::Visit(q));
                            lemma_lower_push(r,LowerStep::Visit(p));
                            let a = lra_compile_body(lra_formula_view(*p));
                            let b = lra_compile_body(lra_formula_view(*q));
                            assert(models.push(a).push(b).drop_last().drop_last() =~= models);
                            reveal_with_fuel(lower_ready,4);
                            reveal_with_fuel(lower_result,4);
                        }
                        tasks.push(op);
                        tasks.push(LowerStep::Visit(q));
                        tasks.push(LowerStep::Visit(p));
                        continue;
                    },
                }
            },
            LowerStep::Neg | LowerStep::Prev(_) | LowerStep::Once(_) | LowerStep::Next(_) | LowerStep::Eventually(_) | LowerStep::ExAdom | LowerStep::ExR => {
                let p = values.pop().unwrap();
                lower_build_unary(task,p)
            },
            LowerStep::Conj | LowerStep::Disj | LowerStep::Since(_) | LowerStep::Until(_) => {
                let q = values.pop().unwrap();
                let p = values.pop().unwrap();
                lower_build_binary(task,p,q)
            },
        };
        let ghost before = values@;
        values.push(value);
        assert(lower_value_views(values@) =~= lower_value_views(before).push(lra_query_formula_view(value)));
        assert(lower_value_views(before) =~= match task {
            LowerStep::Visit(_) => models,
            _ if lower_unary(task) => models.drop_last(),
            _ => models.drop_last().drop_last(),
        });
    }
    Ok(ExecutableQuery::Affine(values.pop().unwrap()))
}

#[derive(Clone, Copy)]
enum ExactEnvNode<'a> {
    Formula(&'a CoreFormula),
    Poly(&'a Poly),
    Vars(&'a [usize],usize),
}

type ExactEnvFrame<'a> = (ExactEnvNode<'a>,u128,Ghost<nat>);

spec fn exact_env_args(args: Seq<usize>, start: int) -> Seq<LraPoly> {
    Seq::new((args.len()-start) as nat,|j: int| LraPoly::Var(args[j+start] as int))
}

spec fn exact_env_step_need(frame: ExactEnvFrame) -> nat {
    let (node,_,depth) = frame;
    let cap = usize::MAX as nat + 1;
    match node {
        ExactEnvNode::Formula(f) => lra_eval_tree_need(
            crate::compiler::lra_formula_eval_tree(lra_formula_view(*f)),depth@,cap),
        ExactEnvNode::Poly(p) => lra_poly_need(lra_poly_view(*p),depth@,cap),
        ExactEnvNode::Vars(args,start) => {
            let tail = exact_env_args(args@,start as int);
            lra_needs_max(Seq::new(tail.len(),|j: int| lra_poly_need(tail[j],depth@,cap)))
        },
    }
}

spec fn exact_env_frame_weight(frame: ExactEnvFrame) -> nat {
    match frame.0 {
        ExactEnvNode::Formula(f) => 4*lra_arity_tree_weight(crate::compiler::lra_formula_eval_tree(lra_formula_view(*f))),
        ExactEnvNode::Poly(p) => lra_arity_poly_weight(lra_poly_view(*p)),
        ExactEnvNode::Vars(args,start) => (args@.len()-start as int+1) as nat,
    }
}

spec fn exact_env_frame_ok(frame: ExactEnvFrame) -> bool {
    lra_arity_depth_valid(frame.1,frame.2@) &&
        match frame.0 { ExactEnvNode::Vars(args,start) => start <= args@.len(), _ => true }
}

spec fn exact_env_weight(work: Seq<ExactEnvFrame>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 } else {
        exact_env_weight(work.drop_last()) + exact_env_frame_weight(work.last())
    }
}

spec fn exact_env_pending(work: Seq<ExactEnvFrame>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 } else {
        lra_need_max(exact_env_pending(work.drop_last()),exact_env_step_need(work.last()))
    }
}

spec fn exact_env_valid(work: Seq<ExactEnvFrame>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true } else {
        exact_env_valid(work.drop_last()) && exact_env_frame_ok(work.last())
    }
}

proof fn lemma_exact_env_push(work: Seq<ExactEnvFrame>, item: ExactEnvFrame)
    ensures
        work.push(item).drop_last() == work,
        work.push(item).last() == item,
        exact_env_weight(work.push(item)) == exact_env_weight(work)+exact_env_frame_weight(item),
        exact_env_pending(work.push(item)) == lra_need_max(exact_env_pending(work),exact_env_step_need(item)),
        exact_env_valid(work.push(item)) == (exact_env_valid(work) && exact_env_frame_ok(item)),
{
    assert(work.push(item).drop_last() =~= work);
}

enum ExactEnvStep<'a> {
    Width(u128),
    One(ExactEnvFrame<'a>),
    Two(ExactEnvFrame<'a>,ExactEnvFrame<'a>),
    WidthAnd(u128,ExactEnvFrame<'a>),
}

fn env_var_need(v: usize, depth: u128, _exact: Ghost<nat>) -> (out: u128)
    requires lra_arity_depth_valid(depth,_exact@),
    ensures out as nat == lra_var_need(v as int,_exact@,usize::MAX as nat+1),
{
    if (v as u128) < depth { 0 } else { (v as u128) - depth + 1 }
}

proof fn lemma_args_weight_at_least_len(args: Seq<LraPoly>)
    ensures lra_arity_args_weight(args) >= args.len()+1,
    decreases args.len(),
{
    if args.len() > 0 { lemma_args_weight_at_least_len(args.drop_first()); }
}

fn exact_env_step(frame: ExactEnvFrame<'_>) -> (out: ExactEnvStep<'_>)
    requires exact_env_frame_ok(frame),
    ensures
        match out {
            ExactEnvStep::Width(n) => exact_env_step_need(frame) == n as nat && exact_env_frame_weight(frame)>0,
            ExactEnvStep::One(p) => {
                &&& exact_env_frame_ok(p)
                &&& exact_env_step_need(frame) == exact_env_step_need(p)
                &&& exact_env_frame_weight(frame)>exact_env_frame_weight(p)
            },
            ExactEnvStep::Two(p,q) => {
                &&& exact_env_frame_ok(p) && exact_env_frame_ok(q)
                &&& exact_env_step_need(frame) == lra_need_max(exact_env_step_need(p),exact_env_step_need(q))
                &&& exact_env_frame_weight(frame)>exact_env_frame_weight(p)+exact_env_frame_weight(q)
            },
            ExactEnvStep::WidthAnd(n,q) => {
                &&& exact_env_frame_ok(q)
                &&& exact_env_step_need(frame) == lra_need_max(n as nat,exact_env_step_need(q))
                &&& exact_env_frame_weight(frame)>exact_env_frame_weight(q)
            },
        },
{
    use ExactEnvStep::{One,Two,Width,WidthAnd};
    use ExactEnvNode::{Formula, Vars};
    let (node,depth,exact) = frame;
    match node {
        ExactEnvNode::Poly(p) => match p {
            Poly::Const(_) => Width(0),
            Poly::Var(v) => Width(env_var_need(*v,depth,exact)),
            Poly::Add(p,q) | Poly::Sub(p,q) | Poly::Mul(p,q) =>
                Two((ExactEnvNode::Poly(p),depth,exact),(ExactEnvNode::Poly(q),depth,exact)),
        },
        Vars(args,start) => {
            if start == args.len() {
                assert(exact_env_args(args@,start as int).len() == 0);
                return Width(0);
            }
            let v = env_var_need(args[start],depth,exact);
            proof {
                let cap = usize::MAX as nat + 1;
                let here = exact_env_args(args@,start as int);
                let rest = exact_env_args(args@,start as int+1);
                assert(here[0] == LraPoly::Var(args@[start as int] as int));
                assert(here.drop_first() =~= rest);
                assert(Seq::new(here.len(),|j: int| lra_poly_need(here[j],exact@,cap)).drop_first()
                    =~= Seq::new(rest.len(),|j: int| lra_poly_need(rest[j],exact@,cap)));
            }
            WidthAnd(v,(Vars(args,start+1),depth,exact))
        },
        Formula(f) => match f {
            CoreFormula::Atom(a) => Two((ExactEnvNode::Poly(&a.lhs),depth,exact),(ExactEnvNode::Poly(&a.rhs),depth,exact)),
            CoreFormula::Rel { rel: _rel,args } => {
                let vars = args.as_slice();
                proof {
                    let ps = exact_env_args(vars@,0);
                    assert(ps =~= Seq::new(args@.len(),|j: int| LraPoly::Var(args@[j] as int)));
                    let ids = Seq::new(args@.len(), |j: int| args@[j] as int);
                    let formula = lra_formula_view(*f);
                    let tree = crate::compiler::lra_formula_eval_tree(formula);
                    assert(formula == LraFormula::Rel(_rel@,ids));
                    assert(Seq::new(ids.len(), |j: int| LraPoly::Var(ids[j])) =~= ps);
                    assert(tree == LraEvalTree::Rel(_rel@,ps));
                    lemma_args_weight_at_least_len(ps);
                    assert(exact_env_frame_weight(frame) > exact_env_frame_weight((Vars(vars,0),depth,exact)));
                    assert(exact_env_step_need(frame) == exact_env_step_need((Vars(vars,0),depth,exact)));
                }
                One((Vars(vars,0),depth,exact))
            },
            CoreFormula::Tp(v) => Width(env_var_need(*v,depth,exact)),
            CoreFormula::Neg(p) | CoreFormula::Prev(_,p) | CoreFormula::Once(_,p)
            | CoreFormula::Next(_,p) | CoreFormula::Eventually(_,p) => One((Formula(p),depth,exact)),
            CoreFormula::ExR(p) | CoreFormula::ExAdom(p) => {
                let later = lra_arity_bind(depth,exact);
                One((Formula(p),later.0,later.1))
            },
            CoreFormula::Conj(p,q) | CoreFormula::Disj(p,q) | CoreFormula::Since(_,p,q) | CoreFormula::Until(_,p,q) =>
                Two((Formula(p),depth,exact),(Formula(q),depth,exact)),
        },
    }
}

fn max_env_width(a: u128,b: u128) -> (out: u128)
    ensures out as nat == lra_need_max(a as nat,b as nat),
{
    if a < b { b } else { a }
}

fn min_env_len_exact(f: &CoreFormula) -> (out: u128)
    ensures out as nat == core_formula_exact_env_spec(*f),
{
    let mut width = 0u128;
    let mut work = Vec::new();
    let first = (ExactEnvNode::Formula(f),0u128,Ghost(0nat));
    proof { lemma_exact_env_push(work@,first); }
    work.push(first);
    while work.len() > 0
        invariant
            exact_env_valid(work@),
            lra_need_max(width as nat,exact_env_pending(work@)) == core_formula_exact_env_spec(*f),
        decreases exact_env_weight(work@),
    {
        let ghost prior = work@;
        let item = work.pop().unwrap();
        let ghost tail = work@;
        proof {
            assert(prior =~= tail.push(item));
            lemma_exact_env_push(tail,item);
        }
        match exact_env_step(item) {
            ExactEnvStep::Width(n) => width = max_env_width(width,n),
            ExactEnvStep::One(p) => {
                proof { lemma_exact_env_push(tail,p); }
                work.push(p);
            },
            ExactEnvStep::Two(p,q) => {
                proof {
                    lemma_exact_env_push(tail,q);
                    lemma_exact_env_push(tail.push(q),p);
                }
                work.push(q);
                work.push(p);
            },
            ExactEnvStep::WidthAnd(n,q) => {
                width = max_env_width(width,n);
                proof { lemma_exact_env_push(tail,q); }
                work.push(q);
            },
        }
    }
    width
}

proof fn lemma_source_constant_value(p: LraPoly, env: Seq<real>, depth: nat, cap: nat)
    requires lra_poly_constant(p).is_some(),
    ensures
        crate::compiler::lra_real_poly_eval(p,env) == lra_poly_constant(p),
        lra_poly_need(p,depth,cap) == 0,
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_source_constant_value(*l,env,depth,cap);
            lemma_source_constant_value(*r,env,depth,cap);
        },
        _ => {},
    }
}

proof fn lemma_compile_affine_sound(p: LraPoly, q: LraPoly, env: Seq<real>, depth: nat, cap: nat)
    requires lra_compile_affine(p) == Some(q),
    ensures
        crate::compiler::lra_real_poly_eval(p,env) == crate::compiler::lra_real_poly_eval(q,env),
        lra_poly_need(p,depth,cap) == lra_poly_need(q,depth,cap),
        lra_poly_wf(q),
    decreases p,
{
    use crate::compiler::lra_real_poly_eval;
    reveal_with_fuel(lra_compile_affine,2);
    reveal_with_fuel(lra_real_poly_eval,2);
    reveal_with_fuel(lra_poly_need,2);
    reveal_with_fuel(lra_poly_wf,2);
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) => {
            let a = lra_compile_affine(*l).unwrap();
            let b = lra_compile_affine(*r).unwrap();
            lemma_compile_affine_sound(*l,a,env,depth,cap);
            lemma_compile_affine_sound(*r,b,env,depth,cap);
            if p is Add {
                assert(q == LraPoly::Add(Box::new(a),Box::new(b)));
            } else {
                assert(q == LraPoly::Sub(Box::new(a),Box::new(b)));
            }
        },
        LraPoly::Mul(l,r) => {
            if lra_poly_constant(*l).is_some() {
                lemma_source_constant_value(*l,env,depth,cap);
                let a = lra_poly_constant(*l).unwrap();
                let b = lra_compile_affine(*r).unwrap();
                lemma_compile_affine_sound(*r,b,env,depth,cap);
                assert(q == LraPoly::Mul(Box::new(LraPoly::Const(a)),Box::new(b)));
                assert(lra_real_poly_eval(*l,env) == Some(a));
            } else {
                lemma_source_constant_value(*r,env,depth,cap);
                let a = lra_poly_constant(*r).unwrap();
                let b = lra_compile_affine(*l).unwrap();
                lemma_compile_affine_sound(*l,b,env,depth,cap);
                assert(q == LraPoly::Mul(Box::new(LraPoly::Const(a)),Box::new(b)));
                assert(lra_real_poly_eval(*r,env) == Some(a));
                let vr = crate::compiler::lra_real_poly_eval(*r,env).unwrap();
                if let Some(vl) = crate::compiler::lra_real_poly_eval(*l,env) {
                    assert(vr*vl == vl*vr) by (nonlinear_arith);
                }
            }
        },
        _ => {},
    }
}

proof fn lemma_affine_plan_view(p: QueryPlan, f: LraFormula)
    requires lra_query_formula_view(p) == Some(f),
    ensures lra_affine_eval_tree(p) == crate::compiler::lra_formula_eval_tree(f),
    decreases p,
{
    match p {
        QueryPlan::Rel { args,.. } => {
            let from_vars = Seq::new(args@.len(),|k: int| lra_affine_var(args@[k]).unwrap());
            assert(Seq::new(args@.len(),|k: int| lra_affine_poly_view(args@[k]))
                =~= Seq::new(from_vars.len(),|k: int| LraPoly::Var(from_vars[k]))) by {
                assert forall|k: int| 0 <= k < args@.len() implies
                    #[trigger] lra_affine_poly_view(args@[k]) == LraPoly::Var(from_vars[k]) by {
                    assert(lra_affine_var(args@[k]).is_some());
                    match args@[k] {
                        ConstAffineExpr::Var(_) => {},
                        _ => { assert(false); },
                    }
                }
            }
        },
        QueryPlan::Neg(p) | QueryPlan::Prev(_,p) | QueryPlan::Once(_,p) | QueryPlan::Next(_,p)
        | QueryPlan::Eventually(_,p) | QueryPlan::Adom(p) | QueryPlan::Project(p) =>
            lemma_affine_plan_view(*p,lra_query_formula_view(*p).unwrap()),
        QueryPlan::Conj(p,q) | QueryPlan::Disj(p,q) | QueryPlan::Since(_,p,q) | QueryPlan::Until(_,p,q) => {
            lemma_affine_plan_view(*p,lra_query_formula_view(*p).unwrap());
            lemma_affine_plan_view(*q,lra_query_formula_view(*q).unwrap());
        },
        _ => {},
    }
}

proof fn lemma_lower_arity_and_wf(f: LraFormula, body: LraFormula, d: nat, cap: nat)
    requires lra_compile_body(f) == Some(body), lra_formula_wf(f),
    ensures
        lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(f),d,cap)
            == lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(body),d,cap),
        crate::compiler::lra_eval_tree_wf(crate::compiler::lra_formula_eval_tree(body)),
    decreases f,
{
    match f {
        LraFormula::Atom(_,p,q) => {
            lemma_compile_affine_sound(p,lra_compile_affine(p).unwrap(),Seq::empty(),d,cap);
            lemma_compile_affine_sound(q,lra_compile_affine(q).unwrap(),Seq::empty(),d,cap);
        },
        LraFormula::Rel(_,args) => {
            let ps = Seq::new(args.len(),|k: int| LraPoly::Var(args[k]));
            assert forall|i: int| 0 <= i < args.len() implies
                #[trigger] lra_poly_wf(ps[i]) by {}
        },
        LraFormula::Unary(op,p) => {
            let next_depth = match op { LraUnary::ExR|LraUnary::ExAdom => d+1, _ => d };
            lemma_lower_arity_and_wf(*p,lra_compile_body(*p).unwrap(),next_depth,cap);
        },
        LraFormula::Binary(_,p,q) => {
            lemma_lower_arity_and_wf(*p,lra_compile_body(*p).unwrap(),d,cap);
            lemma_lower_arity_and_wf(*q,lra_compile_body(*q).unwrap(),d,cap);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_lower_eval(
    source: LraFormula, body: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
)
    requires lra_compile_body(source) == Some(body), 0 <= lo <= i < hi <= t.ts_spec().len(),
    ensures
        crate::compiler::lra_eval_tree(crate::compiler::lra_formula_eval_tree(source),t,i,env,lo,hi) ==
        crate::compiler::lra_eval_tree(crate::compiler::lra_formula_eval_tree(body),t,i,env,lo,hi),
    decreases source,
{
    use crate::compiler::{lra_eval_tree, lra_formula_eval_tree, lra_eval_in_range};
    reveal_with_fuel(lra_eval_tree,3);
    let ts = t.ts_spec();
    match source {
        LraFormula::Atom(_,x,y) => {
            lemma_compile_affine_sound(x,lra_compile_affine(x).unwrap(),env,0,0);
            lemma_compile_affine_sound(y,lra_compile_affine(y).unwrap(),env,0,0);
        },
        LraFormula::Unary(op,p) => {
            let lowered = lra_compile_body(*p).unwrap();
            let from = lra_formula_eval_tree(*p);
            let to = lra_formula_eval_tree(lowered);
            match op {
                LraUnary::Neg => lemma_lower_eval(*p,lowered,t,i,env,lo,hi),
                LraUnary::ExR | LraUnary::ExAdom => {
                    assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                        lra_eval_tree(from,t,i,seq![a]+env,lo,hi) ==
                            lra_eval_tree(to,t,i,seq![a]+env,lo,hi) by {
                        lemma_lower_eval(*p,lowered,t,i,seq![a]+env,lo,hi);
                    }
                },
                LraUnary::Prev(_) => { if lo < i { lemma_lower_eval(*p,lowered,t,i-1,env,lo,hi); } },
                LraUnary::Next(_) => { if i+1 < hi { lemma_lower_eval(*p,lowered,t,i+1,env,lo,hi); } },
                LraUnary::Once(_) | LraUnary::Eventually(_) => {
                    assert forall|j: int| #![trigger ts[j]] lo <= j < hi implies
                        lra_eval_tree(from,t,j,env,lo,hi) == lra_eval_tree(to,t,j,env,lo,hi) by {
                        lemma_lower_eval(*p,lowered,t,j,env,lo,hi);
                    }
                },
            }
        },
        LraFormula::Binary(op,p,q) => {
            let p2 = lra_compile_body(*p).unwrap();
            let q2 = lra_compile_body(*q).unwrap();
            let left = lra_formula_eval_tree(*p);
            let left2 = lra_formula_eval_tree(p2);
            let right = lra_formula_eval_tree(*q);
            let right2 = lra_formula_eval_tree(q2);
            match op {
                LraBinary::Conj | LraBinary::Disj => {
                    lemma_lower_eval(*p,p2,t,i,env,lo,hi);
                    lemma_lower_eval(*q,q2,t,i,env,lo,hi);
                },
                LraBinary::Since(_) | LraBinary::Until(_) => {
                    assert forall|j: int| #![trigger ts[j]] lo <= j < hi implies
                        lra_eval_tree(right,t,j,env,lo,hi) == lra_eval_tree(right2,t,j,env,lo,hi) by {
                        lemma_lower_eval(*q,q2,t,j,env,lo,hi);
                    }
                    assert forall|k: int| #![trigger lra_eval_in_range(k,lo,hi)] lo <= k < hi implies
                        lra_eval_tree(left,t,k,env,lo,hi) == lra_eval_tree(left2,t,k,env,lo,hi) by {
                        lemma_lower_eval(*p,p2,t,k,env,lo,hi);
                    }
                },
            }
        },
        _ => {},
    }
}

spec fn cap_at_max(v: nat) -> nat {
    if v > usize::MAX { usize::MAX as nat } else { v }
}

proof fn lemma_poly_env_cap(p: LraPoly, d: nat)
    ensures cap_at_max(lra_poly_need(p,d,usize::MAX as nat+1)) == lra_poly_need(p,d,usize::MAX as nat),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_poly_env_cap(*l,d);
            lemma_poly_env_cap(*r,d);
        },
        _ => {},
    }
}

proof fn lemma_relation_env_cap(args: Seq<LraPoly>, d: nat)
    ensures
        cap_at_max(lra_needs_max(args.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat+1))))
            == lra_needs_max(args.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat))),
    decreases args.len(),
{
    if args.len() > 0 {
        lemma_poly_env_cap(args[0],d);
        let rest = args.drop_first();
        lemma_relation_env_cap(rest,d);
        assert(args.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat+1)).drop_first()
            =~= rest.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat+1)));
        assert(args.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat)).drop_first()
            =~= rest.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat)));
    }
}

proof fn lemma_formula_env_cap(f: LraFormula, d: nat)
    ensures
        cap_at_max(lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(f),d,usize::MAX as nat+1))
            == lra_eval_tree_need(crate::compiler::lra_formula_eval_tree(f),d,usize::MAX as nat),
    decreases f,
{
    match f {
        LraFormula::Atom(_,p,q) => {
            lemma_poly_env_cap(p,d);
            lemma_poly_env_cap(q,d);
        },
        LraFormula::Rel(_,args) => {
            let ps = Seq::new(args.len(),|i: int| LraPoly::Var(args[i]));
            lemma_relation_env_cap(ps,d);
            assert(Seq::new(ps.len(),|i: int| lra_poly_need(ps[i],d,usize::MAX as nat+1)) =~=
                ps.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat+1)));
            assert(Seq::new(ps.len(),|i: int| lra_poly_need(ps[i],d,usize::MAX as nat)) =~=
                ps.map_values(|p:LraPoly| lra_poly_need(p,d,usize::MAX as nat)));
        },
        LraFormula::Unary(op,p) => {
            let next_depth = match op { LraUnary::ExR|LraUnary::ExAdom => d+1, _ => d };
            lemma_formula_env_cap(*p,next_depth);
        },
        LraFormula::Binary(_,p,q) => {
            lemma_formula_env_cap(*p,d);
            lemma_formula_env_cap(*q,d);
        },
        _ => {},
    }
}

fn compile_lra_philly_parts(
    sep_tp: bool, f: &CoreFormula,
) -> (out: PhillyResult<(LraPhillyCollapsedPlan, Ghost<CoreFormula>)>)
    ensures
        match lra_philly_input_error_spec(sep_tp,*f) {
            Some(error) => out == Err(error),
            None if core_formula_exact_env_spec(*f) > usize::MAX => out == Err(LraPhillyRqcError::BinderIndexOverflow),
            None => match out {
                Ok((plan,collapsed)) => {
                    let h = lra_formula_horizon(lra_formula_view(*f));
                    let model = rqc_collapse_lra_philly_spec(sep_tp,*f);
                    &&& lra_philly_plan_wf_spec(plan)
                    &&& plan.sep_tp_spec() == sep_tp
                    &&& plan.min_env_len_spec() as nat == core_formula_min_env_spec(*f)
                    &&& h.0 == Some(lra_rat_value(plan.past_spec().view_rat()))
                    &&& h.1 == Some(lra_rat_value(plan.future_spec().view_rat()))
                    &&& lra_formula_view(collapsed@) == model
                    &&& lra_formula_no_ex_r(model)
                    &&& lra_affine_query_view(plan.body_spec()).is_some()
                    &&& lra_affine_query_view(plan.body_spec()) == lra_compile_body(model)
                    &&& forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
                        #[trigger] lra_collapse_sound_spec(sep_tp,*f,collapsed@,t,i,env)
                },
                Err(LraPhillyRqcError::Compile(CompileError::NonAffineProduct)) =>
                    lra_compile_body(rqc_collapse_lra_philly_spec(sep_tp,*f)).is_none(),
                Err(error) => matches!(error,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow)
                    && !lra_collapse_indices_fit(sep_tp,lra_formula_view(*f)),
            },
        },
{
    let (past, future) = check_philly_compile_input(sep_tp, f)?;
    proof {
        assert(lra_philly_input_error_spec(sep_tp,*f).is_none());
        assert(core_formula_all_wf_spec(*f));
        assert(core_formula_guarded_adom_spec(*f));
    }
    let needed = min_env_len_exact(f);
    if needed > usize::MAX as u128 {
        return Err(LraPhillyRqcError::BinderIndexOverflow);
    }
    let min_env_len = needed as usize;

    let collapsed = rqc_collapse_lra_philly(sep_tp, f)?;
    let body = compile_body_direct(&collapsed)?;
    proof {
        use crate::compiler::{lra_eval_tree_wf,lra_formula_eval_tree,lra_query_eval_tree};
        let source = lra_formula_view(*f);
        let reduced = lra_formula_view(collapsed);
        let compiled = lra_affine_query_view(body).unwrap();
        if let ExecutableQuery::Affine(ref q) = body {
            lemma_affine_plan_view(*q,compiled);
        }
        let cap = usize::MAX as nat;
        lemma_lower_arity_and_wf(reduced,compiled,0,cap);
        lemma_formula_env_cap(source,0);
        assert(min_env_len as nat == core_formula_min_env_spec(*f));
        assert(lra_eval_tree_wf(lra_query_eval_tree(body)));
        assert(lra_query_min_env_spec(body) == core_formula_min_env_spec(collapsed));
    }
    let ctra = crate::compiler::build_lra_ctra(body, past, future);
    let plan = LraPhillyCollapsedPlan {
        plan: ctra,
        sep_tp,
        requires_times_in_data_domain: sep_tp,
        min_env_len,
    };
    proof {
        let model = rqc_collapse_lra_philly_spec(sep_tp,*f);
        assert(plan.plan_spec().wf());
        assert(lra_philly_plan_wf_spec(plan));
        assert(lra_formula_no_ex_r(model));
        assert(lra_affine_query_view(plan.body_spec()).is_some());
        assert(lra_affine_query_view(plan.body_spec()) == lra_compile_body(model));
        assert forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
            #[trigger] lra_collapse_sound_spec(sep_tp,*f,collapsed,t,i,env) by {}
    }
    Ok((plan,Ghost(collapsed)))
}

proof fn lemma_philly_snapshot_domain(trace: IndexedTrace, window: IndexedTrace, lo: int, hi: int)
    requires
        trace.wf_spec(), window.wf_spec(), 0 <= lo < hi <= trace.ts_spec().len(),
        window.ts_spec() == trace.ts_spec().subrange(lo,hi),
        window.snapshots_spec() == trace.snapshots_spec().subrange(lo,hi),
        window.base_idx_spec() as int == trace.base_idx_spec() as int + lo,
        lra_event_times_in_snapshot_spec(trace),
    ensures lra_times_in_data_domain_spec(window),
{
    assert forall|i: int| 0 <= i < window.ts_spec().len() implies
        #[trigger] snapshot_contains_rat(window.snapshots_spec()[i],(window.base_idx_spec() as int+i,1)) by {
        assert(0 <= lo+i < trace.ts_spec().len());
        assert(window.snapshots_spec()[i] == trace.snapshots_spec()[lo+i]);
        assert(window.base_idx_spec() as int+i == trace.base_idx_spec() as int+(lo+i));
        assert(snapshot_contains_rat(trace.snapshots_spec()[lo+i],(trace.base_idx_spec() as int+(lo+i),1)));
    }
    assert(lra_event_times_in_snapshot_spec(window));
    lemma_event_times_in_snapshot_implies_times_in_data_domain(window);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_philly_compile_sound(
    f: CoreFormula, collapsed: CoreFormula, plan: LraPhillyCollapsedPlan,
    t: IndexedTrace, i: usize, env: Seq<ExactRat>,
)
    requires
        core_formula_all_wf_spec(f),
        core_formula_guarded_adom_spec(f),
        lra_philly_plan_wf_spec(plan),
        plan.past_spec().wf(), plan.future_spec().wf(),
        lra_formula_horizon(lra_formula_view(f)) ==
            (Some(lra_rat_value(plan.past_spec().view_rat())), Some(lra_rat_value(plan.future_spec().view_rat()))),
        lra_affine_query_view(plan.body_spec()).is_some(),
        lra_affine_query_view(plan.body_spec()) == lra_compile_body(lra_formula_view(collapsed)),
        forall|w: IndexedTrace, j: usize, val: Seq<ExactRat>|
            #[trigger] lra_collapse_sound_spec(plan.sep_tp_spec(),f,collapsed,w,j,val),
    ensures lra_philly_eval_sound_spec(f,plan,t,i,env),
{
    use crate::compiler::{
        core_lra_real_env, eval_lra_formula_bounds, lra_eval_tree, lra_formula_eval_tree, lra_query_eval_tree,
        lemma_lra_tree_rebase,
    };
    use crate::locality::{lemma_core_formula_window_local,lemma_window_exists};
    use crate::trace::{lemma_trace_slice,window_bounds};
    if lra_philly_eval_error_spec(plan,t,i,env).is_none() && core_formula_min_env_spec(f) <= env.len() {
        let ts = t.ts_spec();
        let past = plan.past_spec();
        let future = plan.future_spec();
        let root = lra_formula_view(f);
        let reduced = lra_formula_view(collapsed);
        let compiled = lra_affine_query_view(plan.body_spec()).unwrap();
        let real_env = core_lra_real_env(env);
        if let ExecutableQuery::Affine(q) = plan.body_spec() {
            lemma_affine_plan_view(q,compiled);
        }
        let query = lra_query_eval_tree(plan.body_spec());
        assert(query == lra_formula_eval_tree(compiled));
        assert forall|lo: int, hi: int| #[trigger] window_bounds(ts,i as int,past,future,lo,hi) implies
            hi <= t.snapshots_spec().len() &&
            lra_eval_tree(query,t,i as int,real_env,lo,hi) == eval_lra_spec(f,t,i,env) by {
            let w = lemma_trace_slice(t,lo,hi);
            let j = (i as int-lo) as usize;
            if plan.sep_tp_spec() {
                lemma_philly_snapshot_domain(t,w,lo,hi);
            }
            assert(lra_collapse_sound_spec(plan.sep_tp_spec(),f,collapsed,w,j,env));
            assert(eval_lra_spec(collapsed,w,j,env) == eval_lra_spec(f,w,j,env));
            lemma_lra_tree_rebase(lra_formula_eval_tree(root),t,w,i as int,lo,hi,real_env);
            lemma_lra_tree_rebase(lra_formula_eval_tree(reduced),t,w,i as int,lo,hi,real_env);
            lemma_lower_eval(reduced,compiled,t,i as int,real_env,lo,hi);
            assert(lra_eval_tree(query,t,i as int,real_env,lo,hi) ==
                eval_lra_formula_bounds(root,t,i as int,real_env,lo,hi));
            lemma_core_formula_window_local(f,t,i,env,past,future,lo,hi);
        }
        lemma_window_exists(ts,i as int,past,future);
        let (lo,hi) = choose|lo: int, hi: int| #[trigger] window_bounds(ts,i as int,past,future,lo,hi);
        assert(window_bounds(ts,i as int,past,future,lo,hi));
        assert(eval_lra_philly_plan_spec(plan,t,i,env) == eval_lra_spec(f,t,i,env));
    }
}

#[derive(Clone, Copy)]
enum SubstStep<'a> {
    Visit(&'a CoreFormula,usize),
    Build(LowerStep<'a>),
}

spec fn subst_ready(tasks: Seq<SubstStep>, n: nat) -> bool
    decreases tasks.len(),
{
    if tasks.len() == 0 { n==1 } else {
        let rest = tasks.drop_last();
        match tasks.last() {
            SubstStep::Visit(_,_) => subst_ready(rest,n+1),
            SubstStep::Build(op) if lower_unary(op) => n>=1 && subst_ready(rest,n),
            SubstStep::Build(op) => lower_binary(op) && n>=2 && subst_ready(rest,(n-1) as nat),
        }
    }
}

spec fn subst_weight(tasks: Seq<SubstStep>) -> nat
    decreases tasks.len(),
{
    if tasks.len() == 0 { 0 } else {
        subst_weight(tasks.drop_last()) + match tasks.last() {
            SubstStep::Visit(f,_) => 2*lra_no_ex_r_formula_size(*f),
            SubstStep::Build(_) => 1,
        }
    }
}

spec fn subst_values(values: Seq<CoreFormula>) -> Seq<LraFormula> {
    values.map_values(|p: CoreFormula| lra_formula_view(p))
}

#[derive(Clone, Copy)]
enum PhillyRewrite<'a> {
    Collapse(bool),
    Separate(bool),
    Substitute(VirtualPoint<'a>, usize),
}

spec fn rewrite_model(f: CoreFormula, rewrite: PhillyRewrite, depth: usize) -> LraFormula {
    match rewrite {
        PhillyRewrite::Collapse(sep_tp) => lra_collapse_formula(sep_tp,lra_formula_view(f)),
        PhillyRewrite::Separate(sep_tp) => lra_separate_db(lra_formula_view(f),depth as int,sep_tp),
        PhillyRewrite::Substitute(point,slots) => lra_subst_virtual_point(lra_formula_view(f),point.view(),slots as nat,depth as int),
    }
}

spec fn rewrite_unary(op: LowerStep, rewrite: PhillyRewrite, value: LraFormula) -> LraFormula {
    match (rewrite,op) {
        (PhillyRewrite::Collapse(sep_tp),LowerStep::ExR) => lra_elim_one_ex_r(sep_tp,value),
        _ => lower_combine(op,None,Some(value)).unwrap(),
    }
}

spec fn subst_interpret(tasks: Seq<SubstStep>, values: Seq<LraFormula>, rewrite: PhillyRewrite)
    -> LraFormula
    decreases tasks.len(),
{
    if tasks.len() == 0 { values[0] } else {
        let rest = tasks.drop_last();
        let top = Some(values.last());
        let left = Some(values[values.len()-2]);
        match tasks.last() {
            SubstStep::Visit(f,d) => subst_interpret(rest,values.push(rewrite_model(*f,rewrite,d)),rewrite),
            SubstStep::Build(op) if lower_unary(op) => subst_interpret(
                rest,values.drop_last().push(rewrite_unary(op,rewrite,values.last())),rewrite),
            SubstStep::Build(op) => subst_interpret(
                rest,values.drop_last().drop_last().push(lower_combine(op,left,top).unwrap()),rewrite),
        }
    }
}

spec fn elimination_fits(sep_tp: bool, input: LraFormula) -> bool {
    let separated = lra_separate_db(input,0,sep_tp);
    let templates = lra_collect_templates(separated,0);
    &&& lra_formula_indices_fit(separated)
    &&& lra_formula_indices_fit(lra_subst_virtual_point(separated,LraVirtualPoint::NegInf,0,0))
    &&& forall|i: int| 0 <= i < templates.len() ==> {
        let template = #[trigger] templates[i];
        &&& template.slots <= usize::MAX
        &&& lra_formula_indices_fit(lra_template_candidate(separated,template,false))
        &&& lra_formula_indices_fit(lra_template_candidate(separated,template,true))
    }
}

spec fn rewrite_fits(f: CoreFormula, rewrite: PhillyRewrite, d: usize) -> bool {
    match rewrite {
        PhillyRewrite::Collapse(sep_tp) => lra_collapse_indices_fit(sep_tp,lra_formula_view(f)),
        _ => lra_formula_indices_fit(rewrite_model(f,rewrite,d)),
    }
}

// Record the index checks that remain on the postorder stack, including
// intermediate separated bodies which can disappear in the final formula.
spec fn pending_fits(tasks: Seq<SubstStep>, values: Seq<LraFormula>, rewrite: PhillyRewrite) -> bool
    decreases tasks.len(),
{
    if tasks.len() == 0 { true } else {
        let rest = tasks.drop_last();
        match tasks.last() {
            SubstStep::Visit(f,d) => rewrite_fits(*f,rewrite,d)
                && pending_fits(rest,values.push(rewrite_model(*f,rewrite,d)),rewrite),
            SubstStep::Build(op) if lower_unary(op) =>
                (match (rewrite,op) {
                    (PhillyRewrite::Collapse(sep),LowerStep::ExR) => elimination_fits(sep,values.last()),
                    _ => true,
                }) && pending_fits(rest,values.drop_last().push(rewrite_unary(op,rewrite,values.last())),rewrite),
            SubstStep::Build(op) => pending_fits(rest,values.drop_last().drop_last().push(
                lower_combine(op,Some(values[values.len()-2]),Some(values.last())).unwrap()),rewrite),
        }
    }
}

spec fn rewrite_depths(tasks: Seq<SubstStep>) -> bool
    decreases tasks.len(),
{
    tasks.len() == 0 || (rewrite_depths(tasks.drop_last()) &&
        match tasks.last() { SubstStep::Visit(_,d) => d < tasks.len(), _ => true })
}

proof fn lemma_subst_push(tasks: Seq<SubstStep>, task: SubstStep)
    ensures
        tasks.push(task).drop_last() == tasks,
        tasks.push(task).last() == task,
        subst_weight(tasks.push(task)) == subst_weight(tasks) + match task {
            SubstStep::Visit(f,_) => 2*lra_no_ex_r_formula_size(*f),
            _ => 1nat,
        },
{
    assert(tasks.push(task).drop_last() =~= tasks);
}

fn subst_make_unary(op: LowerStep,p: CoreFormula) -> (out: CoreFormula)
    requires lower_unary(op),
    ensures Some(lra_formula_view(out)) == lower_combine(op,None,Some(lra_formula_view(p))),
{
    match op {
        LowerStep::Neg => CoreFormula::Neg(Box::new(p)),
        LowerStep::Prev(iv) => CoreFormula::Prev(copy_interval(iv),Box::new(p)),
        LowerStep::Once(iv) => CoreFormula::Once(copy_interval(iv),Box::new(p)),
        LowerStep::Next(iv) => CoreFormula::Next(copy_interval(iv),Box::new(p)),
        LowerStep::Eventually(iv) => CoreFormula::Eventually(copy_interval(iv),Box::new(p)),
        LowerStep::ExAdom => CoreFormula::ExAdom(Box::new(p)),
        LowerStep::ExR => CoreFormula::ExR(Box::new(p)),
        _ => unreachable!(),
    }
}

fn subst_make_binary(op: LowerStep,p: CoreFormula,q: CoreFormula) -> (out: CoreFormula)
    requires lower_binary(op),
    ensures Some(lra_formula_view(out)) == lower_combine(op,Some(lra_formula_view(p)),Some(lra_formula_view(q))),
{
    match op {
        LowerStep::Conj => CoreFormula::Conj(Box::new(p),Box::new(q)),
        LowerStep::Disj => CoreFormula::Disj(Box::new(p),Box::new(q)),
        LowerStep::Since(iv) => CoreFormula::Since(copy_interval(iv),Box::new(p),Box::new(q)),
        LowerStep::Until(iv) => CoreFormula::Until(copy_interval(iv),Box::new(p),Box::new(q)),
        _ => unreachable!(),
    }
}

proof fn lemma_subst_unary(
    f: CoreFormula, op: LowerStep, p: CoreFormula, rewrite: PhillyRewrite, d: usize, next: usize,
)
    requires
        lower_unary(op),
        op is ExR ==> !(rewrite is Substitute),
        Some(lra_formula_view(f)) == lower_combine(op,None,Some(lra_formula_view(p))),
        next as int == d as int + (if !(rewrite is Collapse) && (op is ExAdom || op is ExR) { 1int } else { 0int }),
    ensures
        rewrite_model(f,rewrite,d) == rewrite_unary(op,rewrite,rewrite_model(p,rewrite,next)),
        rewrite_fits(f,rewrite,d) ==> rewrite_fits(p,rewrite,next),
        rewrite_fits(f,rewrite,d) ==> match (rewrite,op) {
            (PhillyRewrite::Collapse(sep),LowerStep::ExR) => elimination_fits(sep,rewrite_model(p,rewrite,next)),
            _ => true,
        },
{
    match op {
        LowerStep::Neg => {}, LowerStep::Prev(_) => {}, LowerStep::Once(_) => {},
        LowerStep::Next(_) => {}, LowerStep::Eventually(_) => {}, LowerStep::ExAdom => {}, LowerStep::ExR => {},
        _ => {},
    }
}

proof fn lemma_subst_binary(
    f: CoreFormula, op: LowerStep, p: CoreFormula, q: CoreFormula, rewrite: PhillyRewrite, d: usize,
)
    requires
        lower_binary(op),
        Some(lra_formula_view(f)) == lower_combine(op,Some(lra_formula_view(p)),Some(lra_formula_view(q))),
    ensures Some(rewrite_model(f,rewrite,d))
        == lower_combine(op,Some(rewrite_model(p,rewrite,d)),Some(rewrite_model(q,rewrite,d))),
        rewrite_fits(f,rewrite,d) ==> rewrite_fits(p,rewrite,d) && rewrite_fits(q,rewrite,d),
{
    match op {
        LowerStep::Conj => {}, LowerStep::Disj => {}, LowerStep::Since(_) => {}, LowerStep::Until(_) => {},
        _ => {},
    }
}

fn subst_leaf(f: &CoreFormula, point: VirtualPoint<'_>, slots: usize, depth: usize) -> (out: PhillyResult<CoreFormula>)
    requires matches!(f,CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) | CoreFormula::ExR(_)),
    ensures
        match out {
            Ok(p) => lra_formula_view(p) == rewrite_model(*f,PhillyRewrite::Substitute(point,slots),depth),
            Err(e) => !lra_formula_indices_fit(rewrite_model(*f,PhillyRewrite::Substitute(point,slots),depth))
                && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow),
        },
{
    match f {
        CoreFormula::Atom(atom) => subst_atom(atom,point,slots,depth),
        CoreFormula::Rel { rel,args } => {
            let input = args.as_slice();
            assert(input@.map_values(|v: usize| v as int) =~= Seq::new(args@.len(),|j: int| args@[j] as int));
            subst_relation(rel,input,point,slots,depth)
        },
        CoreFormula::Tp(v) => subst_timepoint(*v,point,slots,depth),
        CoreFormula::ExR(_) => Ok(truth_formula(false)),
        _ => unreachable!(),
    }
}

fn clone_formula_leaf(f: &CoreFormula) -> (out: CoreFormula)
    requires matches!(f,CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_)),
    ensures lra_formula_view(out)==lra_formula_view(*f),
{
    match f {
        CoreFormula::Atom(a) => CoreFormula::Atom(make_arith_atom(
            a.op,crate::nra_compiler::clone_poly(&a.lhs),crate::nra_compiler::clone_poly(&a.rhs),
        )),
        CoreFormula::Rel { rel,args } => {
            let name = rel.clone();
            let vs = args.clone();
            assert(name==*rel);
            assert(vs@ =~= args@);
            CoreFormula::Rel { rel: name, args: vs }
        },
        CoreFormula::Tp(v) => CoreFormula::Tp(*v),
        _ => unreachable!(),
    }
}

#[verifier::rlimit(30)]
fn rewrite_philly_formula(f: &CoreFormula, rewrite: PhillyRewrite<'_>) -> (out: PhillyResult<CoreFormula>)
    ensures
        match out {
            Ok(p) => lra_formula_view(p) == rewrite_model(*f,rewrite,0),
            Err(e) => !rewrite_fits(*f,rewrite,0) && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow),
        },
    decreases if rewrite is Collapse { 5nat } else { 0nat },
{
    let mut tasks = Vec::new();
    let mut values: Vec<CoreFormula> = Vec::new();
    proof {
        lemma_subst_push(tasks@,SubstStep::Visit(f,0));
        assert(subst_values(values@) =~= Seq::<LraFormula>::empty());
        reveal_with_fuel(subst_ready,2);
        reveal_with_fuel(subst_interpret,2);
        reveal_with_fuel(pending_fits,2);
        reveal_with_fuel(rewrite_depths,2);
    }
    tasks.push(SubstStep::Visit(f,0));
    while tasks.len() > 0
        invariant
            subst_ready(tasks@,values@.len()),
            rewrite_depths(tasks@),
            rewrite_fits(*f,rewrite,0) ==> pending_fits(tasks@,subst_values(values@),rewrite),
            subst_interpret(tasks@,subst_values(values@),rewrite) == rewrite_model(*f,rewrite,0),
        decreases subst_weight(tasks@),
    {
        let ghost prior = tasks@;
        let ghost models = subst_values(values@);
        let task = tasks.pop().unwrap();
        let ghost tail = tasks@;
        assert(prior =~= tail.push(task));
        proof {
            lemma_subst_push(tail,task);
            assert(prior.drop_last() =~= tail);
        }
        let value = match task {
            SubstStep::Visit(f,d) => {
                let branch = match (rewrite,f) {
                    (PhillyRewrite::Separate(_) | PhillyRewrite::Collapse(_), CoreFormula::ExR(p)) => {
                        let branch = LowerBranch::Unary(LowerStep::ExR,&**p);
                        assert(Some(lra_formula_view(*f)) == lower_combine(LowerStep::ExR,None,Some(lra_formula_view(**p))));
                        branch
                    },
                    _ => lower_branch(f),
                };
                match branch {
                LowerBranch::Leaf => match rewrite {
                    PhillyRewrite::Separate(sep_tp) => separate_leaf(f,d,sep_tp)?,
                    PhillyRewrite::Collapse(_) => clone_formula_leaf(f),
                    PhillyRewrite::Substitute(point,slots) => subst_leaf(f,point,slots,d)?,
                },
                LowerBranch::Unary(op,p) => {
                    let next = if !matches!(rewrite,PhillyRewrite::Collapse(_)) && matches!(op,LowerStep::ExAdom|LowerStep::ExR) { lift_index(d,1)? } else { d };
                    proof {
                        let s = tail.push(SubstStep::Build(op));
                        lemma_subst_push(tail,SubstStep::Build(op));
                        lemma_subst_push(s,SubstStep::Visit(p,next));
                        assert(lower_unary(op));
                        assert(lra_no_ex_r_formula_size(*f)==1+lra_no_ex_r_formula_size(*p));
                        assert(op is ExR ==> !(rewrite is Substitute));
                        lemma_subst_unary(*f,op,*p,rewrite,d,next);
                        assert(models.push(rewrite_model(*p,rewrite,next)).drop_last() =~= models);
                        reveal_with_fuel(subst_ready,3);
                        reveal_with_fuel(subst_interpret,3);
                        reveal_with_fuel(pending_fits,3);
                        reveal_with_fuel(rewrite_depths,3);
                    }
                    tasks.push(SubstStep::Build(op));
                    tasks.push(SubstStep::Visit(p,next));
                    continue;
                },
                LowerBranch::Binary(op,p,q) => {
                    proof {
                        let s = tail.push(SubstStep::Build(op));
                        let r = s.push(SubstStep::Visit(q,d));
                        lemma_subst_push(tail,SubstStep::Build(op));
                        lemma_subst_push(s,SubstStep::Visit(q,d));
                        lemma_subst_push(r,SubstStep::Visit(p,d));
                        lemma_subst_binary(*f,op,*p,*q,rewrite,d);
                        let a = rewrite_model(*p,rewrite,d);
                        let b = rewrite_model(*q,rewrite,d);
                        assert(models.push(a).push(b).drop_last().drop_last() =~= models);
                        reveal_with_fuel(subst_ready,4);
                        reveal_with_fuel(subst_interpret,4);
                        reveal_with_fuel(pending_fits,4);
                        reveal_with_fuel(rewrite_depths,4);
                    }
                    tasks.push(SubstStep::Build(op));
                    tasks.push(SubstStep::Visit(q,d));
                    tasks.push(SubstStep::Visit(p,d));
                    continue;
                },
                }
            },
            SubstStep::Build(op @ (LowerStep::Neg|LowerStep::Prev(_)|LowerStep::Once(_)
                |LowerStep::Next(_)|LowerStep::Eventually(_)|LowerStep::ExAdom|LowerStep::ExR)) => {
                let p = values.pop().unwrap();
                match (rewrite,op) {
                    (PhillyRewrite::Collapse(sep_tp),LowerStep::ExR) => eliminate_one_ex_r(&p,sep_tp)?,
                    _ => subst_make_unary(op,p),
                }
            },
            SubstStep::Build(op) => {
                let q = values.pop().unwrap();
                let p = values.pop().unwrap();
                subst_make_binary(op,p,q)
            },
        };
        let ghost before = values@;
        values.push(value);
        assert(subst_values(values@) =~= subst_values(before).push(lra_formula_view(value)));
        assert(subst_values(before) =~= match task {
            SubstStep::Visit(_,_) => models,
            SubstStep::Build(op) if lower_unary(op) => models.drop_last(),
            _ => models.drop_last().drop_last(),
        });
    }
    Ok(values.pop().unwrap())
}


fn subst_virtual_point(f: &CoreFormula,point: VirtualPoint<'_>,slots: usize) -> (out: PhillyResult<CoreFormula>)
    ensures match out { Ok(p) => lra_formula_view(p)==rewrite_model(*f,PhillyRewrite::Substitute(point,slots),0),
        Err(e) => !rewrite_fits(*f,PhillyRewrite::Substitute(point,slots),0)
            && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow) },
    decreases 1nat,
{
    rewrite_philly_formula(f,PhillyRewrite::Substitute(point,slots))
}

fn separate_db(f: &CoreFormula,sep_tp: bool) -> (out: PhillyResult<CoreFormula>)
    ensures match out { Ok(p) => lra_formula_view(p)==lra_separate_db(lra_formula_view(*f),0,sep_tp),
        Err(e) => !rewrite_fits(*f,PhillyRewrite::Separate(sep_tp),0)
            && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow) },
    decreases 1nat,
{
    rewrite_philly_formula(f,PhillyRewrite::Separate(sep_tp))
}

fn separate_leaf(f: &CoreFormula, depth: usize, sep_tp: bool) -> (out: PhillyResult<CoreFormula>)
    requires matches!(f,CoreFormula::Atom(_) | CoreFormula::Tp(_) | CoreFormula::Rel { .. }),
    ensures match out { Ok(p) => lra_formula_view(p)==lra_separate_db(lra_formula_view(*f),depth as int,sep_tp),
        Err(e) => !lra_formula_indices_fit(lra_separate_db(lra_formula_view(*f),depth as int,sep_tp))
            && e==LraPhillyRqcError::BinderIndexOverflow },
{
    match f {
        CoreFormula::Atom(a) => Ok(CoreFormula::Atom(make_arith_atom(
            a.op,crate::nra_compiler::clone_poly(&a.lhs),crate::nra_compiler::clone_poly(&a.rhs),
        ))),
        CoreFormula::Tp(v) if sep_tp && *v==depth => {
            proof { reveal_with_fuel(lra_formula_indices_fit,4); }
            let at = lift_index(*v,1)?;
            Ok(equality_guard(at,CoreFormula::Tp(0)))
        },
        CoreFormula::Tp(v) => Ok(CoreFormula::Tp(*v)),
        CoreFormula::Rel { rel,args } => {
            let s = rel.as_str();
            let vs = args.as_slice();
            proof { assert(vs@.map_values(|v: usize| v as int) =~= Seq::new(args@.len(),|j: int| args@[j] as int)); }
            separate_rel(s,vs,depth)
        },
        _ => unreachable!(),
    }
}

struct Template {
    slots: usize,
    boundary: Poly,
}

spec fn template_view(t: Template) -> LraTemplate {
    LraTemplate { slots: t.slots as nat, boundary: lra_poly_view(t.boundary) }
}

spec fn templates_view(res: Seq<Template>) -> Seq<LraTemplate> {
    res.map_values(|t: Template| template_view(t))
}

// A return frame for each active binder bounds the current depth by
// the number of pending frames. This avoids treating a depth check as
// an overflow in the generated candidate's variable indices.
spec fn template_work(tasks: Seq<Option<(&CoreFormula,usize)>>) -> Seq<LraTemplate>
    decreases tasks.len(),
{
    if tasks.len() == 0 { Seq::empty() } else {
        match tasks.last() {
            None => template_work(tasks.drop_last()),
            Some((f,depth)) => lra_collect_templates(lra_formula_view(*f),depth as nat)
                + template_work(tasks.drop_last()),
        }
    }
}

spec fn template_weight(tasks: Seq<Option<(&CoreFormula,usize)>>) -> nat
    decreases tasks.len(),
{
    if tasks.len() == 0 { 0 } else {
        template_weight(tasks.drop_last()) + match tasks.last() {
            None => 1,
            Some((f,_)) => 2 * lra_no_ex_r_formula_size(*f),
        }
    }
}

spec fn template_depths(tasks: Seq<Option<(&CoreFormula,usize)>>) -> bool
    decreases tasks.len(),
{
    tasks.len() == 0 || (template_depths(tasks.drop_last()) &&
        match tasks.last() { Some((_,d)) => d < tasks.len(), None => true })
}

proof fn lemma_template_push(tasks: Seq<Option<(&CoreFormula,usize)>>, node: &CoreFormula, depth: usize)
    requires template_depths(tasks), depth <= tasks.len(),
    ensures
        tasks.push(Some((node,depth))).drop_last() == tasks,
        template_depths(tasks.push(Some((node,depth)))),
        template_work(tasks.push(Some((node,depth)))) ==
            lra_collect_templates(lra_formula_view(*node),depth as nat) + template_work(tasks),
        template_weight(tasks.push(Some((node,depth)))) ==
            template_weight(tasks) + 2*lra_no_ex_r_formula_size(*node),
{
    assert(tasks.push(Some((node,depth))).drop_last() =~= tasks);
}

proof fn lemma_template_index(p: Poly, d: usize)
    requires lra_poly_no_target(lra_poly_view(p),d as int),
    ensures lra_poly_indices_fit(renamed_poly(p,IndexChange::Template(d))),
    decreases p,
{
    match p {
        Poly::Add(a,b) | Poly::Sub(a,b) | Poly::Mul(a,b) => {
            lemma_template_index(*a,d);
            lemma_template_index(*b,d);
        },
        _ => {},
    }
}

fn template_at(node: &CoreFormula, depth: usize) -> (out: PhillyResult<Option<Template>>)
    requires matches!(node,CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) | CoreFormula::ExR(_)),
    ensures
        match out {
            Ok(Some(t)) => lra_collect_templates(lra_formula_view(*node),depth as nat) == seq![template_view(t)],
            Ok(None) => lra_collect_templates(lra_formula_view(*node),depth as nat).len()==0,
            Err(_) => false,
        },
{
    if let CoreFormula::Atom(a) = node {
        if let Some(LinearAtom::Unit(_,boundary)) = extract_linear_atom(a,depth) {
            if poly_no_target(&boundary,depth) {
                proof { lemma_template_index(boundary,depth); }
                let b = rename_poly(&boundary,IndexChange::Template(depth))?;
                let t = Template { slots: depth, boundary: b };
                return Ok(Some(t));
            }
        }
    }
    Ok(None)
}

fn collect_templates(f: &CoreFormula) -> (out: PhillyResult<Vec<Template>>)
    ensures
        match out {
            Ok(ts) => templates_view(ts@) == lra_collect_templates(lra_formula_view(*f),0),
            Err(_) => false,
        },
{
    let mut tasks = Vec::new();
    let mut result = Vec::new();
    proof {
        lemma_template_push(tasks@,f,0);
        assert(templates_view(result@) =~= Seq::<LraTemplate>::empty());
        reveal_with_fuel(template_work,2);
    }
    tasks.push(Some((f,0usize)));
    while tasks.len() > 0
        invariant
            template_depths(tasks@),
            templates_view(result@) + template_work(tasks@) == lra_collect_templates(lra_formula_view(*f),0),
        decreases template_weight(tasks@),
    {
        let ghost prior = tasks@;
        let Some((node,depth)) = tasks.pop().unwrap() else {
            assert(prior =~= tasks@.push(None));
            assert(prior.drop_last() =~= tasks@);
            continue;
        };
        let ghost tail = tasks@;
        let ghost models = templates_view(result@);
        proof {
            assert(prior =~= tail.push(Some((node,depth))));
            assert(prior.drop_last() =~= tasks@);
            lemma_template_push(tail,node,depth);
        }
        let ghost wanted = lra_collect_templates(lra_formula_view(*node),depth as nat);
        match lower_branch(node) {
            LowerBranch::Leaf => {
                if let Some(t) = template_at(node,depth)? {
                    result.push(t);
                    assert(templates_view(result@) =~= models + wanted);
                    assert(templates_view(result@) + template_work(tail) =~= models + (wanted + template_work(tail)));
                } else {
                    assert(wanted =~= Seq::<LraTemplate>::empty());
                }
            },
            LowerBranch::Unary(op,p) => {
                let next = if matches!(op,LowerStep::ExAdom) {
                    tasks.push(None);
                    assert(tasks@.drop_last() =~= tail);
                    assert(template_work(tasks@) == template_work(tail));
                    depth+1
                } else { depth };
                proof {
                    match op {
                        LowerStep::Neg => {}, LowerStep::Prev(_) => {}, LowerStep::Once(_) => {},
                        LowerStep::Next(_) => {}, LowerStep::Eventually(_) => {}, LowerStep::ExAdom => {},
                        _ => {},
                    }
                    assert(wanted == lra_collect_templates(lra_formula_view(*p),next as nat));
                    lemma_template_push(tasks@,p,next);
                }
                tasks.push(Some((p,next)));
            },
            LowerBranch::Binary(_op,p,q) => {
                proof {
                    match _op {
                        LowerStep::Conj => {}, LowerStep::Disj => {}, LowerStep::Since(_) => {}, LowerStep::Until(_) => {},
                        _ => {},
                    }
                    let a = lra_collect_templates(lra_formula_view(*p),depth as nat);
                    let b = lra_collect_templates(lra_formula_view(*q),depth as nat);
                    assert(wanted == a+b);
                    lemma_template_push(tail,q,depth);
                    lemma_template_push(tail.push(Some((q,depth))),p,depth);
                    assert((a+b)+template_work(tail) =~= a+(b+template_work(tail)));
                }
                tasks.push(Some((q,depth)));
                tasks.push(Some((p,depth)));
            },
        }
    }
    assert(templates_view(result@) + template_work(tasks@) =~= templates_view(result@));
    Ok(result)
}

spec fn rel_prefix_hits(args: Seq<int>, target: int, n: nat) -> nat
    decreases n,
{
    if n==0 { 0 } else {
        rel_prefix_hits(args,target,(n-1) as nat) + (if args[n-1] == target { 1nat } else { 0nat })
    }
}

spec fn rel_equality_guard(index: int, h: LraFormula) -> LraFormula {
    lra_ex_adom(lra_conj(lra_eq_vars(0,index),h))
}

spec fn rel_guard_chain(t: int, n: nat, h: LraFormula) -> LraFormula
    decreases n,
{
    if n==0 { h } else { rel_equality_guard(t+1,rel_guard_chain(t+1,(n-1) as nat,h)) }
}

proof fn lemma_guard_chain_fit(target: int, n: nat, body: LraFormula)
    requires target <= usize::MAX, lra_formula_indices_fit(rel_guard_chain(target,n,body)),
    ensures target + n <= usize::MAX, lra_formula_indices_fit(body),
    decreases n,
{
    if n > 0 {
        reveal_with_fuel(lra_formula_indices_fit,4);
        lemma_guard_chain_fit(target+1,(n-1) as nat,body);
    }
}

proof fn lemma_rel_argument_fit(rel: Seq<char>, args: Seq<int>, i: int)
    requires lra_formula_indices_fit(LraFormula::Rel(rel,args)), 0 <= i < args.len(),
    ensures 0 <= args[i] <= usize::MAX,
{
    let f = LraFormula::Rel(rel,args);
    assert(lra_formula_indices_fit(f));
    assert(lra_rel_indices_fit(args));
}

spec fn rel_final_vars(args: Seq<int>, target: int, n: nat) -> Seq<int> {
    Seq::new(args.len(),|i: int|
        if i<n && args[i]==target { rel_prefix_hits(args,target,i as nat) as int }
        else { args[i]+rel_prefix_hits(args,target,n) })
}

proof fn lemma_rel_hit_count(args: Seq<int>, target: int, n: nat)
    ensures rel_prefix_hits(args,target,n)<=n,
    decreases n,
{
    if n>0 { lemma_rel_hit_count(args,target,(n-1) as nat); }
}

proof fn lemma_rel_hits_shift(args: Seq<int>, lifted: Seq<int>, target: int, n: nat)
    requires forall|i: int| 0<=i<n ==> #[trigger] lifted[i]==args[i]+1,
    ensures rel_prefix_hits(args,target,n)==rel_prefix_hits(lifted,target+1,n),
    decreases n,
{
    if n>0 {
        assert(lifted[n-1]==args[n-1]+1);
        lemma_rel_hits_shift(args,lifted,target,(n-1) as nat);
    }
}

proof fn lemma_rel_separate_flat(rel: Seq<char>, args: Seq<int>, target: int, n: nat)
    requires 0<=target, n<=args.len(),
    ensures
        lra_separate_rel(rel,args,target,n) ==
            rel_guard_chain(target,rel_prefix_hits(args,target,n),LraFormula::Rel(rel,rel_final_vars(args,target,n))),
    decreases n,
{
    if n==0 {
        assert(rel_final_vars(args,target,0) =~= args);
    } else {
        let i = (n-1) as nat;
        let outer = rel_final_vars(args,target,n);
        if args[i as int]==target {
            let lifted = Seq::new(args.len(),|j: int| if j==i { 0 } else { args[j]+1 });
            let rest = rel_final_vars(lifted,target+1,i);
            lemma_rel_separate_flat(rel,lifted,target+1,i);
            lemma_rel_hits_shift(args,lifted,target,i);
            assert forall|k: int| 0<=k<args.len() implies #[trigger] rest[k]==outer[k] by {
                if k<i {
                    assert(lifted[k]==args[k]+1);
                    lemma_rel_hits_shift(args,lifted,target,k as nat);
                } else if k==i {
                    assert(lifted[k]==0);
                    assert(rel_prefix_hits(args,target,n)==rel_prefix_hits(args,target,i)+1);
                } else {
                    assert(lifted[k]==args[k]+1);
                }
            }
            assert(rest =~= outer);
        } else {
            lemma_rel_separate_flat(rel,args,target,i);
            let rest = rel_final_vars(args,target,i);
            assert(rel_prefix_hits(args,target,n)==rel_prefix_hits(args,target,i));
            assert forall|k: int| 0<=k<args.len() implies #[trigger] rest[k]==outer[k] by {
                if k==i { assert(args[k]!=target); }
            }
            assert(rest =~= outer);
        }
    }
}

proof fn lemma_rel_guard_chain_extend(t: int, n: nat, h: LraFormula)
    ensures rel_guard_chain(t,n+1,h)==rel_guard_chain(t,n,rel_equality_guard(t+n+1,h)),
    decreases n,
{
    reveal_with_fuel(rel_guard_chain,2);
    assert(rel_guard_chain(t,n+1,h)==rel_equality_guard(t+1,rel_guard_chain(t+1,n,h)));
    if n>0 {
        let smaller = (n-1) as nat;
        let last = rel_equality_guard(t+n+1,h);
        lemma_rel_guard_chain_extend(t+1,smaller,h);
        assert(smaller+1==n);
        assert((t+1)+smaller+1==t+n+1);
        assert(rel_guard_chain(t,n,last)==rel_equality_guard(t+1,rel_guard_chain(t+1,smaller,last)));
    }
}

fn separate_rel(rel: &str, args: &[usize], target: usize) -> (out: PhillyResult<CoreFormula>)
    ensures
        match out {
            Ok(f) => lra_formula_view(f) ==
                lra_separate_rel(rel@,args@.map_values(|v: usize| v as int),target as int,args@.len()),
            Err(e) => !lra_formula_indices_fit(lra_separate_rel(rel@,args@.map_values(|v: usize| v as int),target as int,args@.len()))
                && e==LraPhillyRqcError::BinderIndexOverflow,
        },
{
    // One guard per target occurrence. Visiting in reverse preserves the
    // order of the guards in the recursive separation.
    let ghost vars = args@.map_values(|v: usize| v as int);
    let ghost all = rel_prefix_hits(vars,target as int,vars.len());
    let ghost valid = lra_formula_indices_fit(lra_separate_rel(rel@,vars,target as int,vars.len()));
    proof {
        lemma_rel_separate_flat(rel@,vars,target as int,vars.len());
        if valid {
            lemma_guard_chain_fit(target as int,all,LraFormula::Rel(rel@,rel_final_vars(vars,target as int,vars.len())));
        }
    }
    let mut guards = Vec::new();
    let mut remaining = args.len();
    proof { lemma_rel_hit_count(vars,target as int,vars.len()); }
    while remaining>0
        invariant
            remaining<=args@.len(),
            valid == lra_formula_indices_fit(lra_separate_rel(rel@,vars,target as int,vars.len())),
            valid ==> target as int + all <= usize::MAX,
            vars==args@.map_values(|v: usize| v as int),
            all==rel_prefix_hits(vars,target as int,vars.len()),
            guards@.len()+rel_prefix_hits(vars,target as int,remaining as nat)==all,
            all<=args@.len(),
            forall|i: int| 0<=i<guards@.len() ==> (#[trigger] guards@[i]) as int == target as int+i+1,
        decreases remaining,
    {
        remaining-=1;
        if args[remaining]==target {
            let ghost old = guards@;
            let index = lift_index(target,guards.len()+1)?;
            guards.push(index);
            assert forall|i: int| 0<=i<guards@.len() implies
                (#[trigger] guards@[i]) as int==target as int+i+1 by {
                if i<old.len() { assert(guards@[i]==old[i]); }
            }
        }
    }

    // The rank from the left gives the final index of each fresh variable.
    let mut rank = 0usize;
    let mut i = 0usize;
    let mut lifted = Vec::with_capacity(args.len());
    let ghost final_vars = rel_final_vars(vars,target as int,vars.len());
    while i<args.len()
        invariant
            i<=args@.len(), lifted@.len()==i,
            valid == lra_formula_indices_fit(lra_separate_rel(rel@,vars,target as int,vars.len())),
            valid ==> lra_formula_indices_fit(LraFormula::Rel(rel@,final_vars)),
            vars==args@.map_values(|v: usize| v as int),
            guards@.len()==rel_prefix_hits(vars,target as int,vars.len()),
            rank as nat==rel_prefix_hits(vars,target as int,i as nat),
            final_vars==rel_final_vars(vars,target as int,vars.len()),
            forall|j: int| 0<=j<lifted@.len() ==> (#[trigger] lifted@[j]) as int == final_vars[j],
        decreases args.len()-i,
    {
        let ghost prior = lifted@;
        let old = args[i];
        let index = if old==target {
            let fresh = rank;
            proof { lemma_rel_hit_count(vars,target as int,i as nat); }
            rank+=1;
            fresh
        } else {
            proof {
                if valid {
                    lemma_rel_argument_fit(rel@,final_vars,i as int);
                    assert(final_vars[i as int] == old as int + guards@.len());
                }
            }
            lift_index(old,guards.len())?
        };
        lifted.push(index);
        assert(index as int==final_vars[i as int]);
        assert forall|j: int| 0<=j<=i implies (#[trigger] lifted@[j]) as int==final_vars[j] by {
            if j<i { assert(lifted@[j]==prior[j]); }
        }
        i+=1;
    }

    let mut body = CoreFormula::Rel { rel: rel.to_owned(), args: lifted };
    let ghost initial = LraFormula::Rel(rel@,final_vars);
    let ghost n = guards@.len();
    proof {
        assert(Seq::new(lifted@.len(),|j: int| lifted@[j] as int) =~= final_vars);
        assert(lra_formula_view(body)==initial);
        lemma_rel_separate_flat(rel@,vars,target as int,vars.len());
    }
    while guards.len()>0
        invariant
            forall|j: int| 0<=j<guards@.len() ==> (#[trigger] guards@[j]) as int == target as int+j+1,
            rel_guard_chain(target as int,guards@.len(),lra_formula_view(body))
                == rel_guard_chain(target as int,n,initial),
        decreases guards.len(),
    {
        let ghost prior = guards@;
        let ghost b = lra_formula_view(body);
        let index = guards.pop().unwrap();
        proof {
            assert(index as int==target as int+guards@.len()+1);
            lemma_rel_guard_chain_extend(target as int,guards@.len(),b);
        }
        body = equality_guard(index,body);
    }
    Ok(body)
}

proof fn lemma_bind_slots_indices(n: nat, f: LraFormula)
    ensures lra_formula_indices_fit(lra_bind_active_slots(n,f)) == lra_formula_indices_fit(f),
    decreases n,
{
    if n > 0 { lemma_bind_slots_indices((n-1) as nat,lra_ex_adom(f)); }
}

fn append_candidates(body: &CoreFormula, templates: &[Template], after: bool, candidates: &mut Vec<CoreFormula>)
    -> (out: PhillyResult<()>)
    ensures match out {
        Ok(_) => subst_values(final(candidates)@) == subst_values(old(candidates)@)
            + Seq::new(templates@.len(), |i: int|
                lra_template_candidate(lra_formula_view(*body),template_view(templates@[i]),after)),
        Err(e) => (exists|i: int| 0 <= i < templates@.len() && !lra_formula_indices_fit(
            lra_template_candidate(lra_formula_view(*body),template_view(#[trigger] templates@[i]),after)))
            && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow),
    },
    decreases 2nat,
{
    let ghost prefix = subst_values(candidates@);
    let ghost model = Seq::new(templates@.len(), |i: int|
        lra_template_candidate(lra_formula_view(*body),template_view(templates@[i]),after));
    let mut i = 0usize;
    assert(model.take(0) =~= Seq::<LraFormula>::empty());
    while i < templates.len()
        invariant
            i<=templates@.len(),
            model == Seq::new(templates@.len(), |j: int|
                lra_template_candidate(lra_formula_view(*body),template_view(templates@[j]),after)),
            subst_values(candidates@)==prefix+model.take(i as int),
        decreases templates@.len()-i,
    {
        let template = &templates[i];
        let point = if after { VirtualPoint::After(&template.boundary) } else { VirtualPoint::Exact(&template.boundary) };
        let subst = match subst_virtual_point(body,point,template.slots) {
            Ok(f) => f,
            Err(e) => {
                proof {
                    let sub = lra_subst_virtual_point(lra_formula_view(*body),point.view(),template.slots as nat,0);
                    lemma_bind_slots_indices(template.slots as nat,sub);
                    assert(!lra_formula_indices_fit(lra_template_candidate(
                        lra_formula_view(*body),template_view(templates@[i as int]),after)));
                }
                return Err(e);
            },
        };
        let ghost prior = candidates@;
        candidates.push(subst);
        let ghost with_subst = candidates@;
        bind_active_slots(template.slots,candidates);
        proof {
            assert(with_subst.drop_last() =~= prior);
            assert(with_subst.last()==subst);
            assert(lra_formula_view(candidates@.last())==model[i as int]);
            assert(subst_values(candidates@) =~= subst_values(prior).push(model[i as int]));
            assert(model.take(i as int+1) =~= model.take(i as int).push(model[i as int]));
            assert((prefix+model.take(i as int)).push(model[i as int]) =~= prefix+model.take(i as int+1));
        }
        i += 1;
    }
    assert(model.take(i as int) =~= model);
    Ok(())
}

fn eliminate_one_ex_r(f: &CoreFormula,sep_tp: bool) -> (out: PhillyResult<CoreFormula>)
    ensures match out {
        Ok(p) => lra_formula_view(p)==lra_elim_one_ex_r(sep_tp,lra_formula_view(*f)),
        Err(e) => !elimination_fits(sep_tp,lra_formula_view(*f))
            && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow),
    },
    decreases 3nat,
{
    let body = separate_db(f,sep_tp)?;
    let templates = collect_templates(&body)?;
    let view = templates.as_slice();
    let neg_inf = subst_virtual_point(&body,VirtualPoint::NegInf,0)?;
    let mut candidates = Vec::new();
    candidates.push(neg_inf);
    let ghost zero = seq![lra_formula_view(neg_inf)];
    assert(subst_values(candidates@) =~= zero);
    proof {
        if elimination_fits(sep_tp,lra_formula_view(*f)) {
            assert forall|i: int| 0 <= i < view@.len() implies
                lra_formula_indices_fit(lra_template_candidate(lra_formula_view(body),template_view(#[trigger] view@[i]),false))
                && lra_formula_indices_fit(lra_template_candidate(lra_formula_view(body),template_view(view@[i]),true)) by {
                assert(lra_collect_templates(lra_formula_view(body),0)[i] == template_view(view@[i]));
            }
        }
    }
    append_candidates(&body,view,false,&mut candidates)?;
    append_candidates(&body,view,true,&mut candidates)?;
    proof {
        let ts = lra_collect_templates(lra_formula_view(body),0);
        let exact = Seq::new(ts.len(), |i: int| lra_template_candidate(lra_formula_view(body),ts[i],false));
        let after = Seq::new(ts.len(), |i: int| lra_template_candidate(lra_formula_view(body),ts[i],true));
        assert(ts =~= templates_view(view@));
        assert(exact =~= Seq::new(view@.len(), |i: int|
            lra_template_candidate(lra_formula_view(body),template_view(view@[i]),false)));
        assert(after =~= Seq::new(view@.len(), |i: int|
            lra_template_candidate(lra_formula_view(body),template_view(view@[i]),true)));
        assert(subst_values(candidates@) == zero+exact+after);
    }
    Ok(disjoin(candidates))
}

fn collapse_formula(sep_tp: bool, f: &CoreFormula) -> (out: PhillyResult<CoreFormula>)
    ensures match out {
        Ok(p) => lra_formula_view(p)==lra_collapse_formula(sep_tp,lra_formula_view(*f)),
        Err(e) => !lra_collapse_indices_fit(sep_tp,lra_formula_view(*f))
            && matches!(e,LraPhillyRqcError::BinderIndexOverflow|LraPhillyRqcError::BinderIndexUnderflow),
    },
{
    rewrite_philly_formula(f,PhillyRewrite::Collapse(sep_tp))
}

} // verus!

type PhillyResult<T> = Result<T, LraPhillyRqcError>;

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
    fn exact_target_linearity_preserves_cancellation_and_scope() {
        let q = |num, den| Poly::Const(ExactRat::new(num, den));
        let cancelled = q(1, 3)
            .mul(Poly::Var(0))
            .add(q(1, 5).mul(Poly::Var(0)))
            .sub(q(8, 15).mul(Poly::Var(0)));
        assert!(has_linear_ex_r_targets(&ex_r(atom(
            CmpOp::Eq,
            cancelled.mul(Poly::Var(1)),
            constant(0),
        ))));
        let product = || atom(CmpOp::Eq, Poly::Var(0).mul(Poly::Var(1)), constant(0));
        assert!(has_linear_ex_r_targets(&conj(adom(product()), product())));
        assert!(!has_linear_ex_r_targets(&conj(adom(product()), ex_r(product()))));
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
    fn philly_environment_check_handles_saturation_and_scoped_relation_arguments() {
        let v = ConstAffineExpr::Var;
        let relation = QueryPlan::Rel {
            rel: "R".into(),
            args: vec![v(0), v(5)],
        };
        let query = ExecutableQuery::Affine(QueryPlan::Project(Box::new(relation)));
        assert!(lra_arity_fits(&query, 5));
        assert!(!lra_arity_fits(&query, 4));
        let matrix = ExecutableQuery::Parametric(ParametricMatrix::Atom(
            crate::compiler::ParametricAtom {
                bound: Poly::Var(0),
                slope: Some(Poly::Var(usize::MAX)),
                op: CmpOp::Eq,
            },
        ));
        assert!(lra_arity_fits(&matrix, usize::MAX));
        assert!(!lra_arity_fits(&matrix, usize::MAX - 1));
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
