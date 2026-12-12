//! Active-domain Restricted Quantifier Collapse (RQC) and bounded-horizon
//! compilation for two-sided LIA/Presburger Extended MFOLTL (`CrvBlock5/RqcLIA.lean`).
//!
//! The executable pass follows the Lean separation, scaling, and cut construction.

use std::fmt;
use vstd::prelude::*;

use crate::int_num::ExactInt;
use crate::lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot,
    LiaCTRAPlan, LiaCompileError, LiaEvalError, LiaExecutableQuery, LiaQueryPlan,
};
#[cfg(verus_keep_ghost)]
use crate::lia_compiler::{
    eval_lia_plan_spec, eval_lia_spec, int_formula_min_env_spec, int_trace_len_spec,
    int_trace_wf_spec, lia_query_min_env_spec, presburger_affine_env_len, presburger_env_max,
    presburger_query_env_len, presburger_var_req,
};
#[cfg(verus_keep_ghost)]
use crate::lia_rqc::cmp_eval_int_spec;
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_eq, rat_le, rat_wf, rat_zero};
#[cfg(verus_keep_ghost)]
use crate::interval::{Interval, RightBound};
use crate::rqc::CmpOp;
use crate::trace::exact_rat_is_wf;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_mod, lemma_mod_equivalence,
    lemma_mod_mod,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::{lemma_mul_equality_converse, lemma_mul_strictly_positive};

// The runtime constant is outside Verus. Keep the ghost bound in sync at compile time.
const _: () = assert!(crate::lia_rqc::MAX_LIA_ENUM_PERIOD == 16_384);

verus! {

/// Error returned by Philly-style Presburger active-domain collapse, compilation, and
/// horizon-local plan evaluation (`CRV.compileLiaPhillyRqcWith`, `CRV.rqcCollapseLiaPhillyWith`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiaPhillyRqcError {
    /// `Tp(v)` occurs under `ExZ` when `sep_tp == false`.
    BoundIntTpRequiresTimesInDomain,
    /// `ExZ`-bound `Tp(v)` could not be separated into an active data-domain equality.
    UnsupportedBoundIntTp,
    /// An event's global timepoint is missing from its own snapshot (`CRV.LiaEventTimesInSnapshot`).
    TimesNotInDataDomain,
    /// Formula uses an `ExZ`-quantified variable non-linearly (`!IntFormula.LinearInExZ`).
    NonLinearExZTarget,
    /// Cross-context target LCM or cut-sampling modulus overflowed `BigInt`/`usize` bounds.
    PeriodOverflow,
    /// De Bruijn variable index underflow during binder erasure.
    BinderIndexUnderflow,
    /// De Bruijn variable index overflow during binder lifting or template slot allocation.
    BinderIndexOverflow,
    /// Input trace failed well-formedness (`IntIndexedTrace::is_wf`) or anchor bounds.
    MalformedTrace,
    /// Environment slice contains fewer bindings than `min_env_len()`.
    MalformedEnv,
    /// Compiled plan failed well-formedness checks.
    InvalidPlan,
    /// Underlying LIA CTRA compilation failure.
    Compile(LiaCompileError),
    /// Runtime LIA evaluation error.
    Eval(LiaEvalError),
}

/// Certified `ExZ`-free two-sided LIA Philly CTRA plan (`CRV.LiaCTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct LiaPhillyCollapsedPlan {
    pub(crate) plan: LiaCTRAPlan,
    pub(crate) sep_tp: bool,
    pub(crate) requires_times_in_data_domain: bool,
    pub(crate) min_env_len: usize,
}

// These ghost projections read the same AST and snapshot storage as the
// iterative Rust implementation. They retain the data used by the contracts.

/// Polynomial shape retaining exactly the data used by `IntPoly.LinearIn`.
pub ghost enum IntPolyLinearityView {
    Const,
    Var(usize),
    AddOrSub(Box<IntPolyLinearityView>, Box<IntPolyLinearityView>),
    Mul(Box<IntPolyLinearityView>, Box<IntPolyLinearityView>),
}

/// Formula shape for `NoExZ`, `LinearInExZ`, and `NoBoundExZTp`.
pub ghost enum IntFormulaBinderView {
    Rel,
    Tp(usize),
    Cmp(IntPolyLinearityView, IntPolyLinearityView),
    Congr(IntPolyLinearityView),
    Unary(Box<IntFormulaBinderView>),
    Binary(Box<IntFormulaBinderView>, Box<IntFormulaBinderView>),
    ExAdom(Box<IntFormulaBinderView>),
    ExZ(Box<IntFormulaBinderView>),
}

pub open spec fn int_formula_binder_view(f: IntFormula) -> IntFormulaBinderView
    decreases f,
{
    match f {
        IntFormula::Atom(a) => presburger_atom_binder_view(a),
        IntFormula::Rel { .. } => IntFormulaBinderView::Rel,
        IntFormula::Tp(v) => IntFormulaBinderView::Tp(v),
        IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => IntFormulaBinderView::Unary(Box::new(int_formula_binder_view(*p))),
        IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => IntFormulaBinderView::Binary(Box::new(int_formula_binder_view(*p)), Box::new(int_formula_binder_view(*q))),
        IntFormula::ExAdom(p) => IntFormulaBinderView::ExAdom(Box::new(int_formula_binder_view(*p))),
        IntFormula::ExZ(p) => IntFormulaBinderView::ExZ(Box::new(int_formula_binder_view(*p))),
    }
}

/// For an affine body, retain the constructors relevant to `LiaQueryPlan.NoProject`.
pub ghost enum LiaQueryProjectView {
    Leaf,
    Unary(Box<LiaQueryProjectView>),
    Binary(Box<LiaQueryProjectView>, Box<LiaQueryProjectView>),
    Project,
}

/// `Some` identifies an `Affine` executable body and exposes its query shape.
pub open spec fn lia_affine_query_view(q: LiaExecutableQuery) -> Option<LiaQueryProjectView> {
    match q {
        LiaExecutableQuery::Affine(p) => Some(presburger_query_project_view(p)),
        LiaExecutableQuery::Parametric(_)
            | LiaExecutableQuery::Neg(_)
            | LiaExecutableQuery::Conj(_, _)
            | LiaExecutableQuery::Disj(_, _)
            | LiaExecutableQuery::Adom(_)
            | LiaExecutableQuery::Prev(_, _)
            | LiaExecutableQuery::Next(_, _)
            | LiaExecutableQuery::Once(_, _)
            | LiaExecutableQuery::Eventually(_, _)
            | LiaExecutableQuery::Since(_, _, _)
            | LiaExecutableQuery::Until(_, _, _) => None,
    }
}

/// Whether a snapshot contains the integer in any relation tuple.
pub open spec fn int_snapshot_contains_spec(snapshot: IntSnapshot, value: int) -> bool {
    let rels = snapshot.relations_spec();
    exists|r: int, row: int, col: int|
        0 <= r < rels.len() && 0 <= row < rels[r].1@.len() && 0 <= col < rels[r].1@[row]@.len()
            && #[trigger] rels[r].1@[row]@[col].view_int() == value
}

/// Input checks used by `CRV.compileLiaPhillyRqcWith`.
pub open spec fn int_formula_intervals_wf_spec(f: IntFormula) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(_)
            | IntFormula::Rel { .. }
            | IntFormula::Tp(_) => true,
        IntFormula::Neg(p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => int_formula_intervals_wf_spec(*p),
        IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q) => (int_formula_intervals_wf_spec(*p) && int_formula_intervals_wf_spec(*q)),
        IntFormula::Prev(i, p)
            | IntFormula::Once(i, p)
            | IntFormula::Next(i, p)
            | IntFormula::Eventually(i, p) => (i.well_formed_spec() && int_formula_intervals_wf_spec(*p)),
        IntFormula::Since(i, p, q)
            | IntFormula::Until(i, p, q) => (i.well_formed_spec() && (int_formula_intervals_wf_spec(*p) && int_formula_intervals_wf_spec(*q))),
    }
}
pub open spec fn int_formula_guarded_adom_spec(f: IntFormula) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(_)
            | IntFormula::Rel { .. }
            | IntFormula::Tp(_) => true,
        IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExZ(p) => int_formula_guarded_adom_spec(*p),
        IntFormula::ExAdom(p) => (int_formula_guarded_adom_spec(*p) && presburger_int_binds_at(0, *p)),
        IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => (int_formula_guarded_adom_spec(*p) && int_formula_guarded_adom_spec(*q)),
    }
}
pub open spec fn int_formula_horizon_spec(f: IntFormula) -> (Option<(int, int)>, Option<(int, int)>) {
    if int_formula_intervals_wf_spec(f) { presburger_horizon(f) } else { (None, None) }
}

/// Every congruence modulus is positive, as checked by `IntFormula::all_moduli_valid`.
pub open spec fn int_formula_moduli_valid_spec(f: IntFormula) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(a) => presburger_atom_moduli_valid(a),
        IntFormula::Rel { .. }
            | IntFormula::Tp(_) => true,
        IntFormula::Neg(p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => int_formula_moduli_valid_spec(*p),
        IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => (int_formula_moduli_valid_spec(*p) && int_formula_moduli_valid_spec(*q)),
    }
}

pub open spec fn presburger_poly_binder_view(f: IntPoly) -> IntPolyLinearityView
    decreases f,
{
    match f {
        IntPoly::Const(_) => IntPolyLinearityView::Const,
        IntPoly::Var(v) => IntPolyLinearityView::Var(v),
        IntPoly::Add(p, q)
            | IntPoly::Sub(p, q) => IntPolyLinearityView::AddOrSub(Box::new(presburger_poly_binder_view(*p)), Box::new(presburger_poly_binder_view(*q))),
        IntPoly::Mul(p, q) => IntPolyLinearityView::Mul(Box::new(presburger_poly_binder_view(*p)), Box::new(presburger_poly_binder_view(*q))),
    }
}

pub open spec fn presburger_atom_binder_view(f: IntArithAtom) -> IntFormulaBinderView {
    match f {
        IntArithAtom::Cmp { lhs: p, rhs: q, .. } => IntFormulaBinderView::Cmp(presburger_poly_binder_view(p), presburger_poly_binder_view(q)),
        IntArithAtom::Congr { expr: p, .. } => IntFormulaBinderView::Congr(presburger_poly_binder_view(p)),
    }
}

pub open spec fn presburger_query_project_view(f: LiaQueryPlan) -> LiaQueryProjectView
    decreases f,
{
    match f {
        LiaQueryPlan::Atom(_)
            | LiaQueryPlan::Rel { .. }
            | LiaQueryPlan::Tp(_) => LiaQueryProjectView::Leaf,
        LiaQueryPlan::Neg(p)
            | LiaQueryPlan::Adom(p)
            | LiaQueryPlan::Prev(_, p)
            | LiaQueryPlan::Once(_, p)
            | LiaQueryPlan::Next(_, p)
            | LiaQueryPlan::Eventually(_, p) => LiaQueryProjectView::Unary(Box::new(presburger_query_project_view(*p))),
        LiaQueryPlan::Conj(p, q)
            | LiaQueryPlan::Disj(p, q)
            | LiaQueryPlan::Since(_, p, q)
            | LiaQueryPlan::Until(_, p, q) => LiaQueryProjectView::Binary(Box::new(presburger_query_project_view(*p)), Box::new(presburger_query_project_view(*q))),
        LiaQueryPlan::Project(_) => LiaQueryProjectView::Project,
    }
}

pub open spec fn presburger_atom_moduli_valid(f: IntArithAtom) -> bool {
    match f {
        IntArithAtom::Cmp { .. } => true,
        IntArithAtom::Congr { modulus, .. } => 0 < modulus,
    }
}

pub open spec fn presburger_int_binds_at(depth: nat, f: IntFormula) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(_)
            | IntFormula::Tp(_)
            | IntFormula::Neg(_) => false,
        IntFormula::Rel { args, .. } => exists|k: int| 0 <= k < args@.len() && (#[trigger] args@[k]) as nat == depth,
        IntFormula::Conj(p, q) => (presburger_int_binds_at(depth, *p) || presburger_int_binds_at(depth, *q)),
        IntFormula::Disj(p, q) => (presburger_int_binds_at(depth, *p) && presburger_int_binds_at(depth, *q)),
        IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => presburger_int_binds_at(depth, *p),
        IntFormula::Since(_, _, q)
            | IntFormula::Until(_, _, q) => presburger_int_binds_at(depth, *q),
        IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => presburger_int_binds_at(depth + 1, *p),
    }
}

pub open spec fn presburger_horizon(f: IntFormula) -> (Option<(int, int)>, Option<(int, int)>)
    decreases f,
{
    match f {
        IntFormula::Atom(_)
            | IntFormula::Rel { .. }
            | IntFormula::Tp(_) => (Some(rat_zero()), Some(rat_zero())),
        IntFormula::Neg(p)
            | IntFormula::ExAdom(p)
            | IntFormula::ExZ(p) => presburger_horizon(*p),
        IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q) => (presburger_horizon_max(presburger_horizon(*p).0, presburger_horizon(*q).0), presburger_horizon_max(presburger_horizon(*p).1, presburger_horizon(*q).1)),
        IntFormula::Prev(i, p)
            | IntFormula::Once(i, p) => (presburger_horizon_add(presburger_upper_span(i), presburger_horizon(*p).0), presburger_horizon(*p).1),
        IntFormula::Since(i, p, q) => (presburger_horizon_add(presburger_upper_span(i), presburger_horizon_max(presburger_horizon(*p).0, presburger_horizon(*q).0)), presburger_horizon_max(presburger_horizon(*p).1, presburger_horizon(*q).1)),
        IntFormula::Next(i, p)
            | IntFormula::Eventually(i, p) => (presburger_horizon(*p).0, presburger_horizon_add(presburger_upper_span(i), presburger_horizon(*p).1)),
        IntFormula::Until(i, p, q) => (presburger_horizon_max(presburger_horizon(*p).0, presburger_horizon(*q).0), presburger_horizon_add(presburger_upper_span(i), presburger_horizon_max(presburger_horizon(*p).1, presburger_horizon(*q).1))),
    }
}

pub open spec fn presburger_horizon_add(a: Option<(int, int)>, b: Option<(int, int)>) -> Option<(int, int)> {
    match (a, b) {
        (Some(x), Some(y)) => Some(rat_add(x, y)),
        _ => None,
    }
}

pub open spec fn presburger_horizon_max(a: Option<(int, int)>, b: Option<(int, int)>) -> Option<(int, int)> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if rat_le(x, y) { y } else { x }),
        _ => None,
    }
}

pub open spec fn presburger_upper_span(i: Interval) -> Option<(int, int)> {
    match i.right {
        RightBound::Infinite => None,
        RightBound::Finite(b) => Some(b.view_rat()),
    }
}

pub open spec fn no_ex_z_view(f: IntFormulaBinderView) -> bool
    decreases f,
{
    match f {
        IntFormulaBinderView::Cmp(_, _) => true,
        IntFormulaBinderView::Congr(_) => true,
        IntFormulaBinderView::Rel => true,
        IntFormulaBinderView::Tp(_) => true,
        IntFormulaBinderView::Unary(p) => no_ex_z_view(*p),
        IntFormulaBinderView::ExAdom(p) => no_ex_z_view(*p),
        IntFormulaBinderView::Binary(p, q) => no_ex_z_view(*p) && no_ex_z_view(*q),
        IntFormulaBinderView::ExZ(_) => false,
    }
}

/// `CRV.IntFormula.NoExZ`.
pub open spec fn is_no_ex_z_spec(f: IntFormula) -> bool {
    no_ex_z_view(int_formula_binder_view(f))
}

/// A mask indexed by De Bruijn index. An out-of-range index denotes a free variable.
pub open spec fn is_ex_z_index(mask: Seq<bool>, v: usize) -> bool {
    (v as int) < mask.len() && mask[v as int]
}

/// `CRV.IntPoly.NoVarIn` for the variables selected by the binder mask.
pub open spec fn int_poly_no_var_in(
    p: IntPolyLinearityView,
    mask: Seq<bool>,
) -> bool
    decreases p,
{
    match p {
        IntPolyLinearityView::Const => true,
        IntPolyLinearityView::Var(v) => !is_ex_z_index(mask, v),
        IntPolyLinearityView::AddOrSub(a, b) => int_poly_no_var_in(*a, mask) && int_poly_no_var_in(*b, mask),
        IntPolyLinearityView::Mul(a, b) => int_poly_no_var_in(*a, mask) && int_poly_no_var_in(*b, mask),
    }
}

/// Whether `CRV.intPolyConstant` yields a value.
pub open spec fn int_poly_is_constant(p: IntPolyLinearityView) -> bool
    decreases p,
{
    match p {
        IntPolyLinearityView::Const => true,
        IntPolyLinearityView::Var(_) => false,
        IntPolyLinearityView::AddOrSub(a, b) => int_poly_is_constant(*a) && int_poly_is_constant(*b),
        IntPolyLinearityView::Mul(a, b) => int_poly_is_constant(*a) && int_poly_is_constant(*b),
    }
}

/// `CRV.IntPoly.LinearIn`.
pub open spec fn int_poly_linear_in(p: IntPolyLinearityView, mask: Seq<bool>) -> bool
    decreases p,
{
    match p {
        IntPolyLinearityView::Const => true,
        IntPolyLinearityView::Var(v) => true,
        IntPolyLinearityView::AddOrSub(a, b) => int_poly_linear_in(*a, mask) && int_poly_linear_in(*b, mask),
        IntPolyLinearityView::Mul(a, b) => int_poly_no_var_in(*a, mask) && int_poly_no_var_in(*b, mask)
            || int_poly_is_constant(*a) && int_poly_linear_in(*b, mask)
            || int_poly_is_constant(*b) && int_poly_linear_in(*a, mask),
    }
}

/// `CRV.IntFormula.LinearInExZAux`.
pub open spec fn linear_in_ex_z_view(f: IntFormulaBinderView, mask: Seq<bool>) -> bool
    decreases f,
{
    match f {
        IntFormulaBinderView::Cmp(a, b) => int_poly_linear_in(a, mask) && int_poly_linear_in(b, mask),
        IntFormulaBinderView::Congr(p) => int_poly_linear_in(p, mask),
        IntFormulaBinderView::Rel => true,
        IntFormulaBinderView::Tp(_) => true,
        IntFormulaBinderView::Unary(p) => linear_in_ex_z_view(*p, mask),
        IntFormulaBinderView::Binary(p, q) => linear_in_ex_z_view(*p, mask) && linear_in_ex_z_view(*q, mask),
        IntFormulaBinderView::ExAdom(p) => linear_in_ex_z_view(*p, seq![false] + mask),
        IntFormulaBinderView::ExZ(p) => linear_in_ex_z_view(*p, seq![true] + mask),
    }
}

/// `CRV.IntFormula.LinearInExZ`.
pub open spec fn is_linear_in_ex_z_spec(f: IntFormula) -> bool {
    linear_in_ex_z_view(int_formula_binder_view(f), Seq::empty())
}

/// `CRV.IntFormula.NoBoundExZTpAux`.
pub open spec fn no_bound_ex_z_tp_view(f: IntFormulaBinderView, mask: Seq<bool>) -> bool
    decreases f,
{
    match f {
        IntFormulaBinderView::Cmp(_, _) => true,
        IntFormulaBinderView::Congr(_) => true,
        IntFormulaBinderView::Rel => true,
        IntFormulaBinderView::Tp(v) => !is_ex_z_index(mask, v),
        IntFormulaBinderView::Unary(p) => no_bound_ex_z_tp_view(*p, mask),
        IntFormulaBinderView::Binary(p, q) => no_bound_ex_z_tp_view(*p, mask) && no_bound_ex_z_tp_view(*q, mask),
        IntFormulaBinderView::ExAdom(p) => no_bound_ex_z_tp_view(*p, seq![false] + mask),
        IntFormulaBinderView::ExZ(p) => no_bound_ex_z_tp_view(*p, seq![true] + mask),
    }
}

/// `CRV.IntFormula.NoBoundExZTp`.
pub open spec fn has_no_bound_ex_z_tp_spec(f: IntFormula) -> bool {
    no_bound_ex_z_tp_view(int_formula_binder_view(f), Seq::empty())
}

/// Membership in `CRV.IntIndexedTrace.dataValues`.
pub open spec fn int_trace_active_domain_contains_spec(t: IntIndexedTrace, value: int) -> bool {
    exists|j: int| 0 <= j < t.snapshots_spec().len()
        && #[trigger] int_snapshot_contains_spec(t.snapshots_spec()[j], value)
}

/// `CRV.IntTimesInDataDomain` uses global integer timepoint indices.
pub open spec fn int_times_in_data_domain_spec(t: IntIndexedTrace) -> bool {
    forall|i: int| 0 <= i < int_trace_len_spec(t)
        ==> #[trigger] int_trace_active_domain_contains_spec(t, t.base_idx_spec() as int + i)
}

/// `CRV.LiaEventTimesInSnapshot` requires each global timepoint in its own snapshot.
pub open spec fn int_event_times_in_snapshot_spec(trace: IntIndexedTrace) -> bool {
    &&& trace.snapshots_spec().len() == int_trace_len_spec(trace)
    &&& forall|i: int| 0 <= i < int_trace_len_spec(trace)
        ==> #[trigger] int_snapshot_contains_spec(trace.snapshots_spec()[i], trace.base_idx_spec() as int + i)
}

pub proof fn lemma_int_event_times_in_snapshot_implies_times_in_data_domain(trace: IntIndexedTrace)
    requires
        int_event_times_in_snapshot_spec(trace),
    ensures
        int_times_in_data_domain_spec(trace),
{
    assert forall|i: int| 0 <= i < int_trace_len_spec(trace) implies
        #[trigger] int_trace_active_domain_contains_spec(trace, trace.base_idx_spec() as int + i)
    by {
        let tp = trace.base_idx_spec() as int + i;
        assert(int_snapshot_contains_spec(trace.snapshots_spec()[i], tp));
        assert(exists|j: int| 0 <= j < trace.snapshots_spec().len()
            && #[trigger] int_snapshot_contains_spec(trace.snapshots_spec()[j], tp));
    }
}

/// A contiguous slice preserves the pairing of each snapshot with its global index.
pub proof fn lemma_int_event_times_in_snapshot_slice(
    trace: IntIndexedTrace, slice: IntIndexedTrace, lo: int, hi_excl: int,
)
    requires
        int_event_times_in_snapshot_spec(trace),
        0 <= lo,
        lo <= hi_excl,
        hi_excl <= int_trace_len_spec(trace),
        int_trace_len_spec(slice) == hi_excl - lo,
        slice.snapshots_spec() =~= trace.snapshots_spec().subrange(lo, hi_excl),
        slice.base_idx_spec() as int == trace.base_idx_spec() as int + lo,
    ensures
        int_event_times_in_snapshot_spec(slice),
{
    assert forall|i: int| 0 <= i < int_trace_len_spec(slice) implies
        #[trigger] int_snapshot_contains_spec(
            slice.snapshots_spec()[i], slice.base_idx_spec() as int + i,
        )
    by {
        let source = lo + i;
        assert(int_snapshot_contains_spec(
            trace.snapshots_spec()[source], trace.base_idx_spec() as int + source,
        ));
        assert(slice.snapshots_spec()[i] == trace.snapshots_spec()[source]);
    }
}

pub open spec fn lia_query_project_free(q: LiaQueryProjectView) -> bool
    decreases q,
{
    match q {
        LiaQueryProjectView::Leaf => true,
        LiaQueryProjectView::Unary(p) => lia_query_project_free(*p),
        LiaQueryProjectView::Binary(p, q) => lia_query_project_free(*p) && lia_query_project_free(*q),
        LiaQueryProjectView::Project => false,
    }
}

/// `CRV.LiaQueryPlan.NoProject` for the affine body returned by the Philly compiler.
pub open spec fn lia_query_no_project_spec(q: LiaExecutableQuery) -> bool {
    match lia_affine_query_view(q) {
        None => false,
        Some(body) => lia_query_project_free(body),
    }
}

pub open spec fn scaled_cmp_flip_spec(coeff_neg: bool, op: CmpOp) -> CmpOp {
    if coeff_neg { op.rev_spec() } else { op }
}

pub open spec fn positive_common_multiple(value: int, a: int, b: int) -> bool {
    value > 0 && value % a == 0 && value % b == 0
}

/// Checked LCM of positive inputs. Failure includes zero inputs or an unrepresentable LCM.
pub open spec fn checked_lcm_u128_spec(a: int, b: int, res: Option<usize>) -> bool {
    match res {
        Some(lcm) => a > 0
            && b > 0
            && positive_common_multiple(lcm as int, a, b)
            && (forall|k: int| #[trigger] positive_common_multiple(k, a, b) ==> lcm as int <= k),
        None => a <= 0 || b <= 0 || !(exists|k: int|
            k <= usize::MAX as int && #[trigger] positive_common_multiple(k, a, b)),
    }
}

pub open spec fn period_within_budget_spec(period: usize) -> bool {
    0 < period && period <= 16_384
}

pub open spec fn lia_philly_plan_wf_spec(p: LiaPhillyCollapsedPlan) -> bool {
    p.plan_spec().wf()
        && lia_query_no_project_spec(p.body_spec())
        && p.requires_times_in_data_domain_spec() == p.sep_tp_spec()
        && lia_query_min_env_spec(p.body_spec()) <= p.min_env_len_spec() as nat
}

impl LiaPhillyCollapsedPlan {
    pub closed spec fn plan_spec(&self) -> LiaCTRAPlan {
        self.plan
    }

    pub open spec fn body_spec(&self) -> LiaExecutableQuery {
        self.plan_spec().body_spec()
    }

    pub open spec fn past_spec(&self) -> ExactRat {
        self.plan_spec().past_spec()
    }

    pub open spec fn future_spec(&self) -> ExactRat {
        self.plan_spec().future_spec()
    }

    pub fn body(&self) -> (res: &LiaExecutableQuery)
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

    pub open spec fn wf(&self) -> bool {
        lia_philly_plan_wf_spec(*self)
    }

    pub fn plan(&self) -> (plan: &LiaCTRAPlan)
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

/// `CRV.lia_cmp_zero_scale_pos`.
pub proof fn lemma_scaled_cmp_pos(op: CmpOp, q: int, x: int)
    requires
        q > 0,
    ensures
        cmp_eval_int_spec(op, q * x, 0) <==> cmp_eval_int_spec(op, x, 0),
{
    if x > 0 {
        lemma_mul_strictly_positive(q, x);
    } else if x < 0 {
        lemma_mul_strictly_positive(q, -x);
        assert(q * x == -(q * -x)) by (nonlinear_arith);
    }
}

/// `CRV.lia_cmp_zero_scale_neg`.
pub proof fn lemma_scaled_cmp_neg(op: CmpOp, q: int, x: int)
    requires
        q > 0,
    ensures
        cmp_eval_int_spec(scaled_cmp_flip_spec(true, op), -q * x, 0) <==> cmp_eval_int_spec(op, x, 0),
{
    lemma_scaled_cmp_pos(op, q, x);
    assert((-q) * x == -(q * x)) by (nonlinear_arith);
}

/// Reconstruct the unit-coefficient comparison in `CRV.eval_scaleIntAtom_iff`.
pub proof fn lemma_scaled_cmp_unit_reconstruct(
    op: CmpOp, c: int, scale: int, q: int, z: int, g: int,
)
    requires
        c != 0,
        q > 0,
        scale == q * (if c < 0 { -c } else { c }),
    ensures
        cmp_eval_int_spec(scaled_cmp_flip_spec(c < 0, op), scale * z + (if c < 0 { -q } else { q }) * g, 0) <==> cmp_eval_int_spec(op, c * z + g, 0),
{
    if c < 0 {
        assert(scale * z + (-q) * g == (-q) * (c * z + g)) by (nonlinear_arith)
            requires scale == q * (-c);
        lemma_scaled_cmp_neg(op, q, c * z + g);
    } else {
        assert(scale * z + q * g == q * (c * z + g)) by (nonlinear_arith)
            requires scale == q * c;
        lemma_scaled_cmp_pos(op, q, c * z + g);
    }
}

/// Reconstruct the unit-coefficient congruence using the witnesses for divisibility
/// of the original and the scaled difference (`CRV.lia_congr_scale_mul`).
pub proof fn lemma_scaled_congr_unit_reconstruct(
    c: int, scale: int, q: int, z: int, g: int, r: int, modulus: int,
)
    requires
        c != 0,
        q > 0,
        modulus > 0,
        scale == q * (if c < 0 { -c } else { c }),
    ensures
        (scale * z + (if c < 0 { -q } else { q }) * g) % (q * modulus) == (if c < 0 { -q } else { q }) * r % (q * modulus) <==> (c * z + g) % modulus == r % modulus,
{
    let sign = if c < 0 { -1int } else { 1int };
    let factor = if c < 0 { -q } else { q };
    let x = c * z + g;
    let scaled_x = scale * z + factor * g;
    let scaled_r = factor * r;
    let scaled_modulus = q * modulus;
    assert(scale == factor * c) by {
        if c < 0 {
            assert((-q) * c == q * (-c)) by (nonlinear_arith);
        }
    }
    assert(scale * z + factor * g - factor * r == factor * (c * z + g - r))
        by (nonlinear_arith)
        requires scale == factor * c;
    lemma_mul_strictly_positive(q, modulus);
    lemma_mod_equivalence(x, r, modulus);
    lemma_mod_equivalence(scaled_x, scaled_r, scaled_modulus);
    let diff = x - r;
    let scaled_diff = scaled_x - scaled_r;
    if diff % modulus == 0 {
        let witness = diff / modulus;
        lemma_fundamental_div_mod(diff, modulus);
        assert(scaled_diff == (sign * witness) * scaled_modulus) by (nonlinear_arith)
            requires
                diff == modulus * witness,
                scaled_diff == factor * diff,
                scaled_modulus == q * modulus,
                sign == 1 && factor == q || sign == -1 && factor == -q;
        lemma_fundamental_div_mod_converse_mod(
            scaled_diff, scaled_modulus, sign * witness, 0,
        );
    }
    if scaled_diff % scaled_modulus == 0 {
        let scaled_witness = scaled_diff / scaled_modulus;
        lemma_fundamental_div_mod(scaled_diff, scaled_modulus);
        let witness = sign * scaled_witness;
        assert(q * diff == q * (witness * modulus)) by (nonlinear_arith)
            requires
                scaled_diff == scaled_modulus * scaled_witness,
                scaled_diff == factor * diff,
                scaled_modulus == q * modulus,
                witness == sign * scaled_witness,
                sign == 1 && factor == q || sign == -1 && factor == -q;
        lemma_mul_equality_converse(q, diff, witness * modulus);
        lemma_fundamental_div_mod_converse_mod(diff, modulus, witness, 0);
    }
}

/// `CRV.lia_emod_eq_of_period`, with a witness for `modulus ∣ period`.
pub proof fn lemma_period_multiple_mod_invariant(
    x: int, y: int, modulus: int, period: int, multiple: int,
)
    requires
        modulus > 0,
        multiple > 0,
        period == modulus * multiple,
        x % period == y % period,
    ensures
        x % modulus == y % modulus,
{
    lemma_mod_mod(x, modulus, multiple);
    lemma_mod_mod(y, modulus, multiple);
}

/// `CRV.lia_cmp_cut_congr`.
pub proof fn lemma_unit_cut_order_invariant(op: CmpOp, x: int, y: int, g: int)
    requires
        (x < -g) <==> (y < -g),
        (x == -g) <==> (y == -g),
    ensures
        cmp_eval_int_spec(op, x + g, 0) <==> cmp_eval_int_spec(op, y + g, 0),
{
}

fn scaled_cmp_op(coeff_neg: bool, op: CmpOp) -> (res: CmpOp)
    ensures res == scaled_cmp_flip_spec(coeff_neg, op),
{
    if coeff_neg { op.rev() } else { op }
}

fn check_lia_philly_period_budget(period: usize) -> (res: Result<(), LiaPhillyRqcError>)
    ensures
        res == if period_within_budget_spec(period) {
            Ok(())
        } else {
            Err(LiaPhillyRqcError::PeriodOverflow)
        },
{
    if period > 0 && period <= 16_384 {
        Ok(())
    } else {
        Err(LiaPhillyRqcError::PeriodOverflow)
    }
}

fn checked_lcm_philly_period(a: u128, b: u128) -> (res: Option<usize>)
    ensures checked_lcm_u128_spec(a as int, b as int, res),
{
    if a == 0 || b == 0 {
        return None;
    }

    let mut x = a;
    let mut y = b;
    // The two directions of the change of basis give Bezout and divisibility.
    let ghost mut u = 1int;
    let ghost mut v = 0int;
    let ghost mut w = 0int;
    let ghost mut z = 1int;
    let ghost mut ax = 1int;
    let ghost mut ay = 0int;
    let ghost mut bx = 0int;
    let ghost mut b_y = 1int;
    while y != 0
        invariant
            a > 0, b > 0, x > 0,
            x as int == u * a as int + v * b as int,
            y as int == w * a as int + z * b as int,
            a as int == ax * x as int + ay * y as int,
            b as int == bx * x as int + b_y * y as int,
        decreases y,
    {
        let r = x % y;
        proof {
            let xx = x as int;
            let yy = y as int;
            let aa = a as int;
            let bb = b as int;
            let qq = xx / yy;
            let rr = r as int;
            lemma_fundamental_div_mod(xx, yy);
            assert(rr == (u - qq * w) * aa + (v - qq * z) * bb) by (nonlinear_arith)
                requires xx == u * aa + v * bb, yy == w * aa + z * bb, xx == yy * qq + rr;
            assert(aa == (ay + qq * ax) * yy + ax * rr) by (nonlinear_arith)
                requires aa == ax * xx + ay * yy, xx == yy * qq + rr;
            assert(bb == (b_y + qq * bx) * yy + bx * rr) by (nonlinear_arith)
                requires bb == bx * xx + b_y * yy, xx == yy * qq + rr;
            let (new_w, new_z) = (u - qq * w, v - qq * z);
            u = w;
            v = z;
            w = new_w;
            z = new_z;
            let (new_ax, new_bx) = (ay + qq * ax, b_y + qq * bx);
            ay = ax;
            b_y = bx;
            ax = new_ax;
            bx = new_bx;
        }
        x = y;
        y = r;
    }

    let ghost aa = a as int;
    let ghost bb = b as int;
    let ghost g = x as int;
    proof {
        assert(aa == ax * g);
        assert(bb == bx * g);
        lemma_fundamental_div_mod_converse_mod(aa, g, ax, 0);
        lemma_fundamental_div_mod_converse_mod(bb, g, bx, 0);
        lemma_fundamental_div_mod(aa, g);
        lemma_fundamental_div_mod(bb, g);
        lemma_mul_equality_converse(g, aa / g, ax);
        lemma_mul_equality_converse(g, bb / g, bx);
        assert(ax > 0 && bx > 0) by (nonlinear_arith)
            requires aa > 0, bb > 0, g > 0, aa == ax * g, bb == bx * g;
    }
    let factor = a / x;
    let ghost lcm = factor as int * bb;
    proof {
        lemma_mul_strictly_positive(ax, bb);
        assert(lcm == aa * bx) by (nonlinear_arith)
            requires lcm == ax * bb, aa == ax * g, bb == bx * g;
        lemma_fundamental_div_mod_converse_mod(lcm, aa, bx, 0);
        lemma_fundamental_div_mod_converse_mod(lcm, bb, ax, 0);
        assert(positive_common_multiple(lcm, aa, bb));
        assert forall|k: int| #[trigger] positive_common_multiple(k, aa, bb) implies lcm <= k by {
            lemma_fundamental_div_mod(k, aa);
            lemma_fundamental_div_mod(k, bb);
            let s = k / aa;
            let t = k / bb;
            let m = u * t + v * s;
            assert(g * t == u * (aa * t) + v * (bb * t)) by (nonlinear_arith)
                requires g == u * aa + v * bb;
            assert(u * (aa * t) + v * (bb * t) == u * (aa * t) + v * (aa * s));
            assert(u * (aa * t) + v * (aa * s) == aa * (u * t + v * s)) by (nonlinear_arith);
            assert(aa * m == g * (ax * m)) by (nonlinear_arith)
                requires aa == ax * g;
            lemma_mul_equality_converse(g, t, ax * m);
            assert(k == lcm * m) by (nonlinear_arith)
                requires k == bb * t, t == ax * m, lcm == ax * bb;
            assert(m >= 1 && lcm <= k) by (nonlinear_arith)
                requires k > 0, lcm > 0, k == lcm * m;
        }
    }

    match factor.checked_mul(b) {
        Some(value) if value <= usize::MAX as u128 => Some(value as usize),
        _ => {
            assert(lcm > usize::MAX as int);
            assert(!(exists|k: int| k <= usize::MAX as int
                && #[trigger] positive_common_multiple(k, aa, bb)));
            None
        }
    }
}

fn add_index(index: usize, delta: usize) -> (res: Result<usize, LiaPhillyRqcError>)
    ensures
        match res {
            Ok(value) => value as int == index as int + delta as int,
            Err(err) => err == LiaPhillyRqcError::BinderIndexOverflow
                && index as int + delta as int > usize::MAX,
        },
{
    match index.checked_add(delta) {
        Some(value) => Ok(value),
        None => Err(LiaPhillyRqcError::BinderIndexOverflow),
    }
}

fn project_index(v: usize, target: usize, slots: usize) -> (res: Result<usize, LiaPhillyRqcError>)
    ensures
        match res {
            Ok(value) => v != target && value as int ==
                if v < target { v as int } else { v as int - 1 + slots as int },
            Err(LiaPhillyRqcError::BinderIndexUnderflow) => v == target,
            Err(LiaPhillyRqcError::BinderIndexOverflow) =>
                v > target && v as int - 1 + slots as int > usize::MAX,
            Err(_) => false,
        },
{
    if v < target {
        Ok(v)
    } else if v > target {
        add_index(v - 1, slots)
    } else {
        Err(LiaPhillyRqcError::BinderIndexUnderflow)
    }
}

fn coefficient_abs(coeff: &ExactInt) -> (res: Result<usize, LiaPhillyRqcError>)
    ensures
        ({
            let absolute = if coeff.view_int() < 0 { -coeff.view_int() } else { coeff.view_int() };
            match res {
                Ok(value) => value as int == absolute,
                Err(err) => err == LiaPhillyRqcError::PeriodOverflow && absolute > usize::MAX,
            }
        }),
{
    match coeff.abs_int().try_to_usize() {
        Some(value) => Ok(value),
        None => Err(LiaPhillyRqcError::PeriodOverflow),
    }
}

fn extend_period(period: usize, factor: u128) -> (res: Result<usize, LiaPhillyRqcError>)
    ensures
        match res {
            Ok(value) => period_within_budget_spec(value)
                && checked_lcm_u128_spec(period as int, factor as int, Some(value)),
            Err(err) => err == LiaPhillyRqcError::PeriodOverflow && !(exists|candidate: usize|
                period_within_budget_spec(candidate) && #[trigger]
                checked_lcm_u128_spec(period as int, factor as int, Some(candidate))),
        },
{
    let joined = checked_lcm_philly_period(period as u128, factor);
    match joined {
        Some(value) => {
            if let Err(err) = check_lia_philly_period_budget(value) {
                proof {
                    let a = period as int;
                    let b = factor as int;
                    assert forall|candidate: usize| #[trigger]
                        checked_lcm_u128_spec(a, b, Some(candidate))
                        implies !period_within_budget_spec(candidate) by {
                        assert(positive_common_multiple(value as int, a, b));
                        assert(positive_common_multiple(candidate as int, a, b));
                        assert(candidate == value);
                    };
                }
                Err(err)
            } else {
                Ok(value)
            }
        },
        None => {
            proof {
                let a = period as int;
                let b = factor as int;
                assert forall|candidate: usize| #[trigger]
                    checked_lcm_u128_spec(a, b, Some(candidate)) implies false by {
                    assert(positive_common_multiple(candidate as int, a, b));
                };
            }
            Err(LiaPhillyRqcError::PeriodOverflow)
        },
    }
}

// Replacing a pending node with its children removes one node from the remaining count.
spec fn lia_no_ex_z_formula_size(f: IntFormula) -> nat
    decreases f,
{
    match f {
        IntFormula::Neg(p)
        | IntFormula::Prev(_, p)
        | IntFormula::Once(_, p)
        | IntFormula::Next(_, p)
        | IntFormula::Eventually(_, p)
        | IntFormula::ExAdom(p)
        | IntFormula::ExZ(p) => 1 + lia_no_ex_z_formula_size(*p),
        IntFormula::Conj(p, q)
        | IntFormula::Disj(p, q)
        | IntFormula::Since(_, p, q)
        | IntFormula::Until(_, p, q) => 1 + lia_no_ex_z_formula_size(*p) + lia_no_ex_z_formula_size(*q),
        _ => 1,
    }
}

spec fn lia_no_ex_z_work_size(work: Seq<&IntFormula>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_no_ex_z_work_size(work.drop_last()) + lia_no_ex_z_formula_size(*work.last()) }
}

spec fn lia_no_ex_z_pending(work: Seq<&IntFormula>) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] is_no_ex_z_spec(*work[i])
}

proof fn lemma_lia_no_ex_z_push(work: Seq<&IntFormula>, node: &IntFormula)
    ensures
        lia_no_ex_z_pending(work.push(node)) == (lia_no_ex_z_pending(work) && is_no_ex_z_spec(*node)),
        lia_no_ex_z_work_size(work.push(node)) == lia_no_ex_z_work_size(work) + lia_no_ex_z_formula_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    if lia_no_ex_z_pending(work.push(node)) {
        assert(is_no_ex_z_spec(*work.push(node)[work.len() as int]));
        assert forall|i: int| 0 <= i < work.len() implies #[trigger] is_no_ex_z_spec(*work[i]) by {
            assert(work[i] == work.push(node)[i]);
            assert(is_no_ex_z_spec(*work.push(node)[i]));
        }
    }
}

/// Check whether f contains zero integer quantifiers with an explicit work stack.
pub fn is_no_ex_z(f: &IntFormula) -> (res: bool)
    ensures
        res == is_no_ex_z_spec(*f),
{
    let mut work: Vec<&IntFormula> = Vec::new();
    work.push(f);
    proof {
        lemma_lia_no_ex_z_push(Seq::empty(), f);
    }
    while work.len() > 0
        invariant
            lia_no_ex_z_pending(work@) == is_no_ex_z_spec(*f),
        decreases lia_no_ex_z_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_lia_no_ex_z_push(remaining, node);
        }
        match node {
            IntFormula::ExZ(_) => return false,
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p)
            | IntFormula::ExAdom(p) => {
                let p = &**p;
                work.push(p);
                proof {
                    lemma_lia_no_ex_z_push(remaining, p);
                }
            },
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_lia_no_ex_z_push(remaining, q);
                    lemma_lia_no_ex_z_push(remaining.push(q), p);
                }
            },
            IntFormula::Atom(IntArithAtom::Cmp { .. })
            | IntFormula::Atom(IntArithAtom::Congr { .. })
            | IntFormula::Rel { .. }
            | IntFormula::Tp(_) => {},
        }
    }
    true
}

struct PolyShape {
    constant: bool,
    target_free: bool,
    linear: bool,
}

enum PolyShapeStep<'a> {
    Visit(&'a IntPoly),
    Join(bool),
}

spec fn lia_poly_shape(p: IntPoly, mask: Seq<bool>) -> PolyShape {
    let v = presburger_poly_binder_view(p);
    PolyShape {
        constant: int_poly_is_constant(v),
        target_free: int_poly_no_var_in(v, mask),
        linear: int_poly_linear_in(v, mask),
    }
}

spec fn lia_join_poly_shapes(multiply: bool, a: PolyShape, b: PolyShape) -> PolyShape {
    let target_free = a.target_free && b.target_free;
    PolyShape {
        constant: a.constant && b.constant,
        target_free,
        linear: if multiply {
            target_free || (a.constant && b.linear) || (b.constant && a.linear)
        } else {
            a.linear && b.linear
        },
    }
}

fn join_poly_shapes(multiply: bool, a: PolyShape, b: PolyShape) -> (res: PolyShape)
    ensures
        res == lia_join_poly_shapes(multiply, a, b),
{
    let target_free = a.target_free && b.target_free;
    PolyShape {
        constant: a.constant && b.constant,
        target_free,
        linear: if multiply {
            target_free || (a.constant && b.linear) || (b.constant && a.linear)
        } else {
            a.linear && b.linear
        },
    }
}

// Abstract evaluator for the pending postorder operations. A Visit can be
// replaced by visiting its children and joining the resulting summaries.
spec fn lia_finish_poly_shape(
    pending: Seq<PolyShapeStep>, values: Seq<PolyShape>, mask: Seq<bool>,
) -> Option<Seq<PolyShape>>
    decreases pending.len(),
{
    if pending.len() == 0 {
        Some(values)
    } else {
        let rest = pending.drop_last();
        match pending.last() {
            PolyShapeStep::Visit(p) =>
                lia_finish_poly_shape(rest, values.push(lia_poly_shape(*p, mask)), mask),
            PolyShapeStep::Join(multiply) =>
                if values.len() < 2 { None } else {
                    let right = values.last();
                    let left = values.drop_last().last();
                    let prefix = values.drop_last().drop_last();
                    lia_finish_poly_shape(rest,
                        prefix.push(lia_join_poly_shapes(multiply, left, right)), mask)
                },
        }
    }
}

spec fn lia_poly_visit_cost(p: IntPoly) -> nat
    decreases p,
{
    match p {
        IntPoly::Add(a, b) | IntPoly::Sub(a, b) | IntPoly::Mul(a, b) =>
            2 + lia_poly_visit_cost(*a) + lia_poly_visit_cost(*b),
        _ => 1,
    }
}

spec fn lia_poly_work_cost(work: Seq<PolyShapeStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 } else {
        let cost = match work.last() {
            PolyShapeStep::Visit(p) => lia_poly_visit_cost(*p),
            PolyShapeStep::Join(_) => 1nat,
        };
        lia_poly_work_cost(work.drop_last()) + cost
    }
}

proof fn lemma_lia_poly_shape_steps(
    pending: Seq<PolyShapeStep>, values: Seq<PolyShape>, mask: Seq<bool>,
    left: &IntPoly, right: &IntPoly, multiply: bool,
)
    ensures
        lia_finish_poly_shape(pending.push(PolyShapeStep::Join(multiply))
            .push(PolyShapeStep::Visit(right)).push(PolyShapeStep::Visit(left)), values, mask)
        == lia_finish_poly_shape(pending, values.push(lia_join_poly_shapes(multiply,
            lia_poly_shape(*left, mask), lia_poly_shape(*right, mask))), mask),
        lia_poly_work_cost(pending.push(PolyShapeStep::Join(multiply))
            .push(PolyShapeStep::Visit(right)).push(PolyShapeStep::Visit(left)))
        == lia_poly_work_cost(pending) + 1 + lia_poly_visit_cost(*right) + lia_poly_visit_cost(*left),
{
    let join = pending.push(PolyShapeStep::Join(multiply));
    let visit_right = join.push(PolyShapeStep::Visit(right));
    let visit_left = visit_right.push(PolyShapeStep::Visit(left));
    let a = lia_poly_shape(*left, mask);
    let b = lia_poly_shape(*right, mask);
    assert(visit_left.drop_last() =~= visit_right);
    assert(visit_right.drop_last() =~= join);
    assert(join.drop_last() =~= pending);
    assert(lia_poly_work_cost(join) == lia_poly_work_cost(pending) + 1);
    assert(lia_poly_work_cost(visit_right) == lia_poly_work_cost(join) + lia_poly_visit_cost(*right));
    assert(lia_poly_work_cost(visit_left) == lia_poly_work_cost(visit_right) + lia_poly_visit_cost(*left));
    assert(values.push(a).push(b).drop_last() =~= values.push(a));
    assert(values.push(a).drop_last() =~= values);
    assert(lia_finish_poly_shape(visit_left, values, mask)
        == lia_finish_poly_shape(visit_right, values.push(a), mask));
    assert(lia_finish_poly_shape(visit_right, values.push(a), mask)
        == lia_finish_poly_shape(join, values.push(a).push(b), mask));
}

fn poly_linear_in(p: &IntPoly, mask: &[bool]) -> (res: bool)
    ensures
        res == int_poly_linear_in(presburger_poly_binder_view(*p), mask@.reverse()),
{
    let ghost binders = mask@.reverse();
    let mut pending = Vec::new();
    let mut values: Vec<PolyShape> = Vec::new();
    pending.push(PolyShapeStep::Visit(p));
    proof {
        let empty = Seq::<PolyShapeStep>::empty();
        assert(pending@.drop_last() =~= empty);
        let expected = lia_poly_shape(*p, binders);
        assert(values@.push(expected) =~= seq![expected]);
        assert(lia_finish_poly_shape(pending@, values@, binders)
            == lia_finish_poly_shape(empty, values@.push(expected), binders));
    }

    while pending.len() > 0
        invariant
            lia_finish_poly_shape(pending@, values@, binders) == Some(seq![lia_poly_shape(*p, binders)]),
            binders == mask@.reverse(),
        decreases lia_poly_work_cost(pending@),
    {
        let ghost before = pending@;
        let ghost prior_values = values@;
        let step = pending.pop().unwrap();
        let ghost rest = pending@;
        proof {
            assert(before.drop_last() =~= rest);
        }
        match step {
            PolyShapeStep::Visit(IntPoly::Const(_)) => {
                values.push(PolyShape { constant: true, target_free: true, linear: true });
            },
            PolyShapeStep::Visit(IntPoly::Var(v)) => {
                let bound = *v < mask.len() && mask[mask.len() - 1 - *v];
                proof {
                    if *v < mask@.len() {
                        assert(binders[*v as int] == mask@[mask@.len() as int - 1 - *v as int]);
                    }
                }
                values.push(PolyShape { constant: false, target_free: !bound, linear: true });
            },
            PolyShapeStep::Visit(node) => {
                let (multiply, left, right) = match node {
                    IntPoly::Add(a, b) | IntPoly::Sub(a, b) => (false, &**a, &**b),
                    IntPoly::Mul(a, b) => (true, &**a, &**b),
                    _ => unreachable!(),
                };
                pending.push(PolyShapeStep::Join(multiply));
                pending.push(PolyShapeStep::Visit(right));
                pending.push(PolyShapeStep::Visit(left));
                proof {
                    assert(lia_poly_shape(*node, binders) == lia_join_poly_shapes(
                        multiply, lia_poly_shape(*left, binders), lia_poly_shape(*right, binders)));
                    lemma_lia_poly_shape_steps(rest, prior_values, binders, left, right, multiply);
                }
            },
            PolyShapeStep::Join(multiply) => {
                assert(prior_values.len() >= 2);
                let right = values.pop().unwrap();
                let left = values.pop().unwrap();
                values.push(join_poly_shapes(multiply, left, right));
            },
        }
    }
    values.pop().unwrap().linear
}

/// Check whether every `ExZ`-quantified variable occurs linearly in `f`.
pub fn is_linear_in_ex_z(f: &IntFormula) -> (res: bool)
    ensures
        res == is_linear_in_ex_z_spec(*f),
{
    proof { reveal(lia_scope_property); }
    check_lia_binders(f, LiaScopeCheck::Linearity)
}

/// Check whether no `Tp(v)` refers to an `ExZ`-bound variable in `f`.
pub fn has_no_bound_ex_z_tp(f: &IntFormula) -> (res: bool)
    ensures
        res == has_no_bound_ex_z_tp_spec(*f),
{
    proof { reveal(lia_scope_property); }
    check_lia_binders(f, LiaScopeCheck::Timepoint)
}

#[derive(Clone, Copy)]
enum LiaScopeCheck {
    Linearity,
    Timepoint,
}

#[verifier::opaque]
spec fn lia_scope_property(f: IntFormula, mask: Seq<bool>, check: LiaScopeCheck) -> bool {
    let v = int_formula_binder_view(f);
    match check {
        LiaScopeCheck::Linearity => linear_in_ex_z_view(v, mask),
        LiaScopeCheck::Timepoint => no_bound_ex_z_tp_view(v, mask),
    }
}

proof fn lemma_lia_scope_decompose(f: IntFormula, mask: Seq<bool>, check: LiaScopeCheck)
    ensures
        match f {
            IntFormula::ExAdom(p) =>
                lia_scope_property(f, mask, check) == lia_scope_property(*p, seq![false] + mask, check),
            IntFormula::ExZ(p) =>
                lia_scope_property(f, mask, check) == lia_scope_property(*p, seq![true] + mask, check),
            IntFormula::Neg(p) | IntFormula::Prev(_, p) | IntFormula::Once(_, p)
            | IntFormula::Next(_, p) | IntFormula::Eventually(_, p) =>
                lia_scope_property(f, mask, check) == lia_scope_property(*p, mask, check),
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) =>
                lia_scope_property(f, mask, check)
                    == (lia_scope_property(*p, mask, check) && lia_scope_property(*q, mask, check)),
            _ => true,
        },
{
    reveal(lia_scope_property);
}

fn check_lia_scope_leaf(node: &IntFormula, mask: &[bool], check: LiaScopeCheck) -> (res: bool)
    requires
        matches!(node, IntFormula::Tp(_) | IntFormula::Rel { .. } | IntFormula::Atom(_)),
    ensures
        res == lia_scope_property(*node, mask@.reverse(), check),
{
    proof { reveal(lia_scope_property); }
    match node {
        IntFormula::Tp(v) => {
            if matches!(check, LiaScopeCheck::Timepoint) && *v < mask.len() {
                !mask[mask.len() - 1 - *v]
            } else {
                true
            }
        },
        IntFormula::Atom(IntArithAtom::Cmp { lhs, rhs, .. }) =>
            !matches!(check, LiaScopeCheck::Linearity)
                || (poly_linear_in(lhs, mask) && poly_linear_in(rhs, mask)),
        IntFormula::Atom(IntArithAtom::Congr { expr, .. }) =>
            !matches!(check, LiaScopeCheck::Linearity) || poly_linear_in(expr, mask),
        IntFormula::Rel { .. } => true,
        _ => unreachable!(),
    }
}

type LiaScopeFrame<'a> = (&'a IntFormula, usize);

spec fn lia_scope_frame_holds(frame: LiaScopeFrame, mask: Seq<bool>, check: LiaScopeCheck) -> bool {
    lia_scope_property(*frame.0, mask.take(frame.1 as int).reverse(), check)
}

spec fn lia_scope_pending(work: Seq<LiaScopeFrame>, mask: Seq<bool>, check: LiaScopeCheck) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] lia_scope_frame_holds(work[i], mask, check)
}

// The next frame is deepest, so restoring its depth keeps all older frames' masks.
spec fn lia_scope_depths(work: Seq<LiaScopeFrame>, depth: int) -> bool {
    &&& forall|i: int| 0 <= i < work.len() ==> (#[trigger] work[i]).1 as int <= depth
    &&& forall|i: int, j: int| #![trigger work[i], work[j]]
        0 <= i < j < work.len() ==> work[i].1 <= work[j].1
}

spec fn lia_scope_size(work: Seq<LiaScopeFrame>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_scope_size(work.drop_last()) + lia_no_ex_z_formula_size(*work.last().0) }
}

proof fn lemma_lia_scope_push(
    work: Seq<LiaScopeFrame>, frame: LiaScopeFrame, mask: Seq<bool>, check: LiaScopeCheck,
)
    ensures
        lia_scope_pending(work.push(frame), mask, check)
            == (lia_scope_pending(work, mask, check) && lia_scope_frame_holds(frame, mask, check)),
        lia_scope_depths(work.push(frame), mask.len() as int)
            == (lia_scope_depths(work, frame.1 as int) && frame.1 as int <= mask.len()),
        lia_scope_size(work.push(frame)) == lia_scope_size(work) + lia_no_ex_z_formula_size(*frame.0),
{
    let next = work.push(frame);
    assert(next.drop_last() =~= work);
    if lia_scope_pending(next, mask, check) {
        assert(lia_scope_frame_holds(next[work.len() as int], mask, check));
        assert forall|i: int| 0 <= i < work.len() implies #[trigger] lia_scope_frame_holds(work[i], mask, check) by {
            assert(work[i] == next[i]);
            assert(lia_scope_frame_holds(next[i], mask, check));
        }
    }
    if lia_scope_depths(next, mask.len() as int) {
        assert(frame.1 as int <= mask.len());
        assert forall|i: int| 0 <= i < work.len() implies (#[trigger] work[i]).1 as int <= frame.1 by {
            assert(next[i] == work[i]);
            assert(next[work.len() as int] == frame);
        }
    }
}

proof fn lemma_lia_scope_same_prefix(
    work: Seq<LiaScopeFrame>, a: Seq<bool>, b: Seq<bool>, depth: int, check: LiaScopeCheck,
)
    requires
        0 <= depth <= a.len(),
        depth <= b.len(),
        a.take(depth) == b.take(depth),
        lia_scope_depths(work, depth),
    ensures
        lia_scope_pending(work, a, check) == lia_scope_pending(work, b, check),
{
    assert forall|i: int|
        #![trigger lia_scope_frame_holds(work[i], a, check)]
        #![trigger lia_scope_frame_holds(work[i], b, check)]
        0 <= i < work.len() implies
        lia_scope_frame_holds(work[i], a, check) == lia_scope_frame_holds(work[i], b, check) by {
        let d = work[i].1 as int;
        assert(d <= depth);
        assert(a.take(d) =~= a.take(depth).take(d));
        assert(b.take(d) =~= b.take(depth).take(d));
    }
}

proof fn lemma_lia_scope_reverse_push(mask: Seq<bool>, b: bool)
    ensures
        mask.push(b).reverse() == seq![b] + mask.reverse(),
{
    assert(mask.push(b).reverse() =~= seq![b] + mask.reverse());
}

fn check_lia_binders(f: &IntFormula, check: LiaScopeCheck) -> (res: bool)
    ensures
        res == lia_scope_property(*f, Seq::empty(), check),
{
    let mut work: Vec<LiaScopeFrame> = Vec::new();
    let mut mask: Vec<bool> = Vec::new();
    work.push((f, 0));
    proof {
        lemma_lia_scope_push(Seq::empty(), (f, 0usize), mask@, check);
        assert(mask@.take(0).reverse() =~= Seq::<bool>::empty());
    }
    while work.len() > 0
        invariant
            lia_scope_depths(work@, mask@.len() as int),
            lia_scope_pending(work@, mask@, check) == lia_scope_property(*f, Seq::empty(), check),
        decreases lia_scope_size(work@),
    {
        let ghost before = work@;
        let ghost previous_mask = mask@;
        let (node, depth) = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push((node, depth)));
            lemma_lia_scope_push(remaining, (node, depth), previous_mask, check);
        }
        mask.truncate(depth);
        let ghost restored = mask@;
        proof {
            assert(restored == previous_mask.take(depth as int));
            assert(restored.take(depth as int) =~= restored);
            lemma_lia_scope_same_prefix(remaining, previous_mask, restored, depth as int, check);
            lemma_lia_scope_decompose(*node, restored.reverse(), check);
        }

        match node {
            IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                let bound_z = matches!(node, IntFormula::ExZ(_));
                mask.push(bound_z);
                let child_depth = mask.len();
                let child = &**p;
                work.push((child, child_depth));
                proof {
                    assert(mask@.take(depth as int) =~= restored);
                    lemma_lia_scope_same_prefix(remaining, restored, mask@, depth as int, check);
                    lemma_lia_scope_reverse_push(restored, bound_z);
                    assert(mask@.take(child_depth as int) =~= mask@);
                    lemma_lia_scope_push(remaining, (child, child_depth), mask@, check);
                }
            },
            IntFormula::Neg(p)
            | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p)
            | IntFormula::Next(_, p)
            | IntFormula::Eventually(_, p) => {
                let child = &**p;
                work.push((child, depth));
                proof {
                    lemma_lia_scope_push(remaining, (child, depth), restored, check);
                }
            },
            IntFormula::Conj(p, q)
            | IntFormula::Disj(p, q)
            | IntFormula::Since(_, p, q)
            | IntFormula::Until(_, p, q) => {
                let left = &**p;
                let right = &**q;
                work.push((right, depth));
                work.push((left, depth));
                proof {
                    lemma_lia_scope_push(remaining, (right, depth), restored, check);
                    lemma_lia_scope_push(remaining.push((right, depth)), (left, depth), restored, check);
                }
            },
            IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                if !check_lia_scope_leaf(node, mask.as_slice(), check) {
                    return false;
                }
            },
        }
    }
    true
}

/// Bottom-up Philly active-domain RQC collapse for LIA.
#[verifier::external_body] /* Lean: CRV::rqcCollapseLiaPhillyWith,
    CRV::rqcCollapseLiaPhilly_noExZ, CRV::rqcCollapseLiaPhilly_sound,
    CRV::rqcCollapseLiaPhillyWith_sound_timesInAdom */
pub fn rqc_collapse_lia_philly(
    sep_tp: bool,
    f: &IntFormula,
) -> (res: Result<IntFormula, LiaPhillyRqcError>)
    ensures
        !int_formula_moduli_valid_spec(*f) ==>
            res == Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus)),
        match res {
            Ok(collapsed) => is_no_ex_z_spec(collapsed)
                && int_formula_moduli_valid_spec(*f)
                && int_formula_moduli_valid_spec(collapsed)
                && int_formula_min_env_spec(collapsed) <= int_formula_min_env_spec(*f)
                && is_linear_in_ex_z_spec(*f)
                && (!sep_tp ==> has_no_bound_ex_z_tp_spec(*f))
                && (forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
                    int_trace_wf_spec(t)
                        && (i as nat) < int_trace_len_spec(t)
                        && env.len() >= int_formula_min_env_spec(*f)
                        && (sep_tp ==> int_times_in_data_domain_spec(t))
                    ==> #[trigger] eval_lia_spec(collapsed, t, i, env) == eval_lia_spec(*f, t, i, env)),
            Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain) =>
                !sep_tp && !has_no_bound_ex_z_tp_spec(*f),
            Err(LiaPhillyRqcError::NonLinearExZTarget) => !is_linear_in_ex_z_spec(*f),
            Err(_) => true,
        },
{
    if !f.all_moduli_valid() {
        return Err(LiaCompileError::InvalidModulus.into());
    }
    if !is_linear_in_ex_z(f) {
        return Err(LiaPhillyRqcError::NonLinearExZTarget);
    }
    if !sep_tp && !has_no_bound_ex_z_tp(f) {
        return Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain);
    }

    fold_formula(f, |node, _, children| match (node, children) {
        (IntFormula::ExZ(_), Children::Unary(body)) => eliminate_ex_z(sep_tp, &body),
        (node, children) => Ok(rebuild_formula(node, children)),
    })
}

/// Trace-independent Presburger Philly RQC and CTRA compilation.
///
/// With `sep_tp` enabled, `CRV::LiaEventTimesInSnapshot` preserves timepoint membership
/// in the anchor window.
#[verifier::external_body] /* Lean: CRV::compileLiaPhillyRqcWith,
    CRV::compileLiaPhillyRqcWith_noProject, CRV::compileLiaPhillyRqcWith_sound,
    CRV::LiaEventTimesInSnapshot */
pub fn compile_lia_philly_rqc(
    sep_tp: bool,
    f: &IntFormula,
) -> (res: Result<LiaPhillyCollapsedPlan, LiaPhillyRqcError>)
    ensures
        if !int_formula_intervals_wf_spec(*f) {
            res == Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval))
        } else if !int_formula_moduli_valid_spec(*f) {
            res == Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))
        } else {
            match int_formula_horizon_spec(*f) {
                (Some(past), Some(future)) =>
                    !(rat_wf(past) && rat_wf(future)
                        && rat_le(rat_zero(), past)
                        && rat_le(rat_zero(), future))
                    ==> res == Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval)),
                _ => true,
            }
        },
        match res {
            Ok(plan) => plan.wf()
                && plan.sep_tp_spec() == sep_tp
                && plan.requires_times_in_data_domain_spec() == sep_tp
                && plan.min_env_len_spec() as nat == int_formula_min_env_spec(*f)
                && rat_le((0, 1), plan.past_spec().view_rat())
                && rat_le((0, 1), plan.future_spec().view_rat())
                && lia_query_min_env_spec(plan.body_spec()) <= int_formula_min_env_spec(*f)
                && is_linear_in_ex_z_spec(*f)
                && (!sep_tp ==> has_no_bound_ex_z_tp_spec(*f))
                && int_formula_intervals_wf_spec(*f)
                && int_formula_moduli_valid_spec(*f)
                && int_formula_guarded_adom_spec(*f)
                && (match int_formula_horizon_spec(*f) {
                    (Some(past), Some(future)) =>
                        rat_eq(past, plan.past_spec().view_rat())
                            && rat_eq(future, plan.future_spec().view_rat()),
                    _ => false,
                })
                && (forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
                    int_trace_wf_spec(t)
                        && (i as nat) < int_trace_len_spec(t)
                        && env.len() >= int_formula_min_env_spec(*f)
                        && (plan.requires_times_in_data_domain_spec() ==> int_event_times_in_snapshot_spec(t))
                    ==> #[trigger] eval_lia_plan_spec(plan.plan_spec(), t, i, env) == eval_lia_spec(*f, t, i, env)),
            Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain) =>
                !sep_tp && !has_no_bound_ex_z_tp_spec(*f),
            Err(LiaPhillyRqcError::NonLinearExZTarget) => !is_linear_in_ex_z_spec(*f),
            Err(_) => true,
        },
{
    if !f.all_intervals_well_formed() {
        return Err(LiaCompileError::MalformedInterval.into());
    }
    if !f.all_moduli_valid() {
        return Err(LiaCompileError::InvalidModulus.into());
    }
    let crate::formula::HorizonPair {
        past: Some(past), future: Some(future),
    } = f.horizon() else {
        return Err(LiaCompileError::UnboundedHorizon.into());
    };
    let zero = ExactRat::zero();
    if !exact_rat_is_wf(&past)
        || !exact_rat_is_wf(&future)
        || past.lt_rat(&zero)
        || future.lt_rat(&zero)
    {
        return Err(LiaCompileError::MalformedInterval.into());
    }
    if !f.event_guarded_adom() {
        return Err(LiaCompileError::UnguardedAdom.into());
    }
    if !sep_tp && !has_no_bound_ex_z_tp(f) {
        return Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain);
    }
    if !is_linear_in_ex_z(f) {
        return Err(LiaPhillyRqcError::NonLinearExZTarget);
    }

    let collapsed = rqc_collapse_lia_philly(sep_tp, f)?;
    let body_plan = fold_formula(&collapsed, |node, _, children| compile_node(node, children))?;
    if !body_plan.is_wf() {
        return Err(LiaPhillyRqcError::InvalidPlan);
    }
    let body = LiaExecutableQuery::Affine(body_plan);
    if !matches_no_project(&body) {
        return Err(LiaPhillyRqcError::InvalidPlan);
    }
    let out = LiaPhillyCollapsedPlan {
        plan: LiaCTRAPlan { body, past, future },
        sep_tp,
        requires_times_in_data_domain: sep_tp,
        min_env_len: f.min_env_len(),
    };
    if !out.is_wf() {
        return Err(LiaPhillyRqcError::InvalidPlan);
    }
    Ok(out)
}

/// Fallible window-local evaluation of a certified [`LiaPhillyCollapsedPlan`].
/// Checks the trace and anchor, plan, time separation, and environment in that order.
pub fn try_eval_lia_philly_plan(
    plan: &LiaPhillyCollapsedPlan,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> (res: Result<bool, LiaPhillyRqcError>)
    ensures
        ({
            let trace_ok = int_trace_wf_spec(*trace) && (anchor as nat) < int_trace_len_spec(*trace);
            let plan_ok = plan.wf();
            let times_ok = !plan.requires_times_in_data_domain_spec()
                || int_event_times_in_snapshot_spec(*trace);
            let env_ok = env@.len() >= plan.min_env_len_spec() as nat;
            match res {
                Ok(ans) => trace_ok && plan_ok && times_ok && env_ok
                    && ans == eval_lia_plan_spec(plan.plan_spec(), *trace, anchor, env@),
                Err(LiaPhillyRqcError::MalformedTrace) => !trace_ok,
                Err(LiaPhillyRqcError::InvalidPlan) => trace_ok && !plan_ok,
                Err(LiaPhillyRqcError::TimesNotInDataDomain) => trace_ok && plan_ok && !times_ok,
                Err(LiaPhillyRqcError::MalformedEnv) => trace_ok && plan_ok && times_ok && !env_ok,
                Err(_) => false,
            }
        }),
{
    if !trace.is_wf() || anchor >= trace.len() {
        return Err(LiaPhillyRqcError::MalformedTrace);
    }
    if !lia_philly_plan_is_wf(plan) {
        return Err(LiaPhillyRqcError::InvalidPlan);
    }
    if plan.requires_times_in_data_domain && !all_event_times_in_own_snapshot(trace) {
        return Err(LiaPhillyRqcError::TimesNotInDataDomain);
    }
    if env.len() < plan.min_env_len {
        return Err(LiaPhillyRqcError::MalformedEnv);
    }
    match crate::lia_compiler::try_eval_lia_plan(plan.plan(), trace, anchor, env) {
        Ok(ans) => Ok(ans),
        Err(err) => Err(LiaPhillyRqcError::Eval(err)),
    }
}

fn lia_philly_plan_is_wf(plan: &LiaPhillyCollapsedPlan) -> (ok: bool)
    ensures
        ok == plan.wf(),
{
    let body = plan.body();
    let past = plan.past();
    let future = plan.future();
    let zero = ExactRat::zero();
    if !crate::lia_compiler::lia_query_is_wf(body)
        || !exact_rat_is_wf(past)
        || !exact_rat_is_wf(future)
        || past.lt_rat(&zero)
        || future.lt_rat(&zero)
    {
        return false;
    }
    if plan.requires_times_in_data_domain != plan.sep_tp {
        return false;
    }
    match body {
        LiaExecutableQuery::Affine(q) => lia_philly_body_fits(q, plan.min_env_len),
        _ => false,
    }
}

spec fn lia_affine_args_fit(args: Seq<ConstIntAffineExpr>, depth: nat, limit: nat) -> bool {
    forall|i: int| 0 <= i < args.len() ==> #[trigger] presburger_affine_env_len(depth, args[i]) <= limit
}

proof fn lemma_lia_affine_args_fit(args: Seq<ConstIntAffineExpr>, depth: nat, limit: nat)
    ensures
        lia_affine_args_fit(args, depth, limit) ==
            (args.fold_left(0nat, |acc: nat, v: ConstIntAffineExpr|
                presburger_env_max(acc, presburger_affine_env_len(depth, v))) <= limit),
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.drop_last();
        lemma_lia_affine_args_fit(rest, depth, limit);
        assert(args =~= rest.push(args.last()));
        assert(lia_affine_args_fit(args, depth, limit)
            == (lia_affine_args_fit(rest, depth, limit)
                && presburger_affine_env_len(depth, args.last()) <= limit));
    }
}

proof fn lemma_lia_affine_args_head(args: Seq<ConstIntAffineExpr>, depth: nat, limit: nat)
    requires
        args.len() > 0,
    ensures
        lia_affine_args_fit(args, depth, limit) == (
            presburger_affine_env_len(depth, args.first()) <= limit
            && lia_affine_args_fit(args.drop_first(), depth, limit)),
{
    if lia_affine_args_fit(args, depth, limit) {
        assert(presburger_affine_env_len(depth, args[0]) <= limit);
        assert forall|i: int| 0 <= i < args.drop_first().len() implies
            #[trigger] presburger_affine_env_len(depth, args.drop_first()[i]) <= limit by {
            assert(args.drop_first()[i] == args[i + 1]);
            assert(presburger_affine_env_len(depth, args[i + 1]) <= limit);
        }
    }
    if presburger_affine_env_len(depth, args.first()) <= limit
        && lia_affine_args_fit(args.drop_first(), depth, limit)
    {
        assert forall|i: int| 0 <= i < args.len() implies
            #[trigger] presburger_affine_env_len(depth, args[i]) <= limit by {
            if i > 0 {
                assert(args.drop_first()[i - 1] == args[i]);
                assert(presburger_affine_env_len(depth, args.drop_first()[i - 1]) <= limit);
            }
        }
    }
}

proof fn lemma_lia_large_depth_affine(v: ConstIntAffineExpr, depth: nat)
    requires
        depth > usize::MAX,
    ensures
        presburger_affine_env_len(depth, v) == 0,
    decreases v,
{
    match v {
        ConstIntAffineExpr::Add(l, r) | ConstIntAffineExpr::Sub(l, r) => {
            lemma_lia_large_depth_affine(*l, depth);
            lemma_lia_large_depth_affine(*r, depth);
        },
        ConstIntAffineExpr::Smul(_, p) => lemma_lia_large_depth_affine(*p, depth),
        _ => {},
    }
}

proof fn lemma_lia_large_depth_query(p: LiaQueryPlan, depth: nat)
    requires
        depth > usize::MAX,
    ensures
        presburger_query_env_len(depth, p) == 0,
    decreases p,
{
    match p {
        LiaQueryPlan::Atom(a) => match a {
            ConstIntAtom::Cmp { lhs, rhs, .. } => {
                lemma_lia_large_depth_affine(lhs, depth);
                lemma_lia_large_depth_affine(rhs, depth);
            },
            ConstIntAtom::Congr { expr, .. } => lemma_lia_large_depth_affine(expr, depth),
        },
        LiaQueryPlan::Rel { args, .. } => {
            assert forall|i: int| 0 <= i < args@.len() implies
                #[trigger] presburger_affine_env_len(depth, args@[i]) <= 0 by {
                lemma_lia_large_depth_affine(args@[i], depth);
            }
            lemma_lia_affine_args_fit(args@, depth, 0);
        },
        LiaQueryPlan::Adom(child) | LiaQueryPlan::Project(child) =>
            lemma_lia_large_depth_query(*child, depth + 1),
        LiaQueryPlan::Neg(child) | LiaQueryPlan::Prev(_, child) | LiaQueryPlan::Once(_, child)
        | LiaQueryPlan::Next(_, child) | LiaQueryPlan::Eventually(_, child) =>
            lemma_lia_large_depth_query(*child, depth),
        LiaQueryPlan::Conj(l, r) | LiaQueryPlan::Disj(l, r) | LiaQueryPlan::Since(_, l, r)
        | LiaQueryPlan::Until(_, l, r) => {
            lemma_lia_large_depth_query(*l, depth);
            lemma_lia_large_depth_query(*r, depth);
        },
        LiaQueryPlan::Tp(_) => {},
    }
}

enum LiaPhillyCheckStep<'a> {
    Query(&'a LiaQueryPlan, u128),
    Term(&'a ConstIntAffineExpr, u128),
    Args(&'a [ConstIntAffineExpr], usize, u128),
}

spec fn lia_philly_check_step(step: LiaPhillyCheckStep, limit: nat) -> bool {
    match step {
        LiaPhillyCheckStep::Query(p, depth) =>
            lia_query_project_free(presburger_query_project_view(*p))
                && presburger_query_env_len(depth as nat, *p) <= limit,
        LiaPhillyCheckStep::Term(p, depth) =>
            presburger_affine_env_len(depth as nat, *p) <= limit,
        LiaPhillyCheckStep::Args(args, start, depth) =>
            start >= args@.len() || lia_affine_args_fit(args@.skip(start as int), depth as nat, limit),
    }
}

spec fn lia_philly_pending_check(work: Seq<LiaPhillyCheckStep>, limit: nat) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] lia_philly_check_step(work[i], limit)
}

spec fn lia_philly_term_cost(f: ConstIntAffineExpr) -> nat
    decreases f,
{
    match f {
        ConstIntAffineExpr::Add(p, q) | ConstIntAffineExpr::Sub(p, q) =>
            1 + lia_philly_term_cost(*p) + lia_philly_term_cost(*q),
        ConstIntAffineExpr::Smul(_, p) => 1 + lia_philly_term_cost(*p),
        _ => 1,
    }
}

spec fn lia_philly_args_cost(args: Seq<ConstIntAffineExpr>) -> nat
    decreases args.len(),
{
    if args.len() == 0 { 1 } else {
        1 + lia_philly_term_cost(args.first()) + lia_philly_args_cost(args.drop_first())
    }
}

spec fn lia_philly_query_cost(f: LiaQueryPlan) -> nat
    decreases f,
{
    match f {
        LiaQueryPlan::Atom(a) => 1 + match a {
            ConstIntAtom::Cmp { lhs, rhs, .. } =>
                lia_philly_term_cost(lhs) + lia_philly_term_cost(rhs),
            ConstIntAtom::Congr { expr, .. } => lia_philly_term_cost(expr),
        },
        LiaQueryPlan::Rel { args, .. } => 1 + lia_philly_args_cost(args@),
        LiaQueryPlan::Adom(p) | LiaQueryPlan::Neg(p) | LiaQueryPlan::Prev(_, p)
        | LiaQueryPlan::Once(_, p) | LiaQueryPlan::Next(_, p) | LiaQueryPlan::Eventually(_, p) =>
            1 + lia_philly_query_cost(*p),
        LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q) | LiaQueryPlan::Since(_, p, q)
        | LiaQueryPlan::Until(_, p, q) => 1 + lia_philly_query_cost(*p) + lia_philly_query_cost(*q),
        LiaQueryPlan::Project(_) | LiaQueryPlan::Tp(_) => 1,
    }
}

spec fn lia_philly_step_cost(step: LiaPhillyCheckStep) -> nat {
    match step {
        LiaPhillyCheckStep::Query(p, _) => lia_philly_query_cost(*p),
        LiaPhillyCheckStep::Term(p, _) => lia_philly_term_cost(*p),
        LiaPhillyCheckStep::Args(args, start, _) =>
            if start >= args@.len() { 1 } else { lia_philly_args_cost(args@.skip(start as int)) },
    }
}

spec fn lia_philly_work_cost(work: Seq<LiaPhillyCheckStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_philly_work_cost(work.drop_last()) + lia_philly_step_cost(work.last()) }
}

proof fn lemma_lia_philly_check_push(
    work: Seq<LiaPhillyCheckStep>, step: LiaPhillyCheckStep, limit: nat,
)
    ensures
        lia_philly_pending_check(work.push(step), limit)
            == (lia_philly_pending_check(work, limit) && lia_philly_check_step(step, limit)),
        lia_philly_work_cost(work.push(step)) == lia_philly_work_cost(work) + lia_philly_step_cost(step),
{
    let next = work.push(step);
    assert(next.drop_last() =~= work);
    if lia_philly_pending_check(next, limit) {
        assert(lia_philly_check_step(next[work.len() as int], limit));
        assert forall|i: int| 0 <= i < work.len() implies #[trigger] lia_philly_check_step(work[i], limit) by {
            assert(work[i] == next[i]);
            assert(lia_philly_check_step(next[i], limit));
        };
    }
}

fn push_lia_philly_step<'a>(work: &mut Vec<LiaPhillyCheckStep<'a>>, step: LiaPhillyCheckStep<'a>, Ghost(limit): Ghost<nat>)
    ensures
        final(work)@ == old(work)@.push(step),
        lia_philly_pending_check(final(work)@, limit)
            == (lia_philly_pending_check(old(work)@, limit) && lia_philly_check_step(step, limit)),
        lia_philly_work_cost(final(work)@) == lia_philly_work_cost(old(work)@) + lia_philly_step_cost(step),
{
    proof { lemma_lia_philly_check_push(old(work)@, step, limit); }
    work.push(step);
}

fn lia_philly_var_fits(v: usize, depth: u128, limit: usize) -> (fits: bool)
    ensures
        fits == (presburger_var_req(depth as nat, v as nat) <= limit),
{
    // At the saturated limit, even the maximum representable request fits.
    limit == usize::MAX || depth > usize::MAX as u128 || v as u128 + 1 <= depth + limit as u128
}

fn lia_philly_body_fits(f: &LiaQueryPlan, limit: usize) -> (fits: bool)
    ensures
        fits == (lia_query_project_free(presburger_query_project_view(*f))
            && presburger_query_env_len(0, *f) <= limit),
{
    let ghost bound = limit as nat;
    let mut work = Vec::new();
    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Query(f, 0), Ghost(bound));
    while work.len() > 0
        invariant
            lia_philly_pending_check(work@, bound)
                == (lia_query_project_free(presburger_query_project_view(*f))
                    && presburger_query_env_len(0, *f) <= limit),
            bound == limit as nat,
        decreases lia_philly_work_cost(work@),
    {
        let ghost before = work@;
        let step = work.pop().unwrap();
        proof {
            assert(before =~= work@.push(step));
            lemma_lia_philly_check_push(work@, step, bound);
        }
        match step {
            LiaPhillyCheckStep::Query(node, depth) => match node {
                LiaQueryPlan::Project(_) => return false,
                LiaQueryPlan::Tp(v) => {
                    if !lia_philly_var_fits(*v, depth, limit) {
                        return false;
                    }
                },
                LiaQueryPlan::Atom(ConstIntAtom::Cmp { lhs, rhs, .. }) => {
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(rhs, depth), Ghost(bound));
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(lhs, depth), Ghost(bound));
                },
                LiaQueryPlan::Atom(ConstIntAtom::Congr { expr, .. }) => {
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(expr, depth), Ghost(bound));
                },
                LiaQueryPlan::Rel { args, .. } => {
                    let rows = args.as_slice();
                    proof {
                        assert(rows@.skip(0) =~= args@);
                        lemma_lia_affine_args_fit(args@, depth as nat, bound);
                    }
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Args(rows, 0, depth), Ghost(bound));
                },
                LiaQueryPlan::Adom(p) => {
                    // Once the depth exceeds every variable index, further binders
                    // leave the environment requirement at zero.
                    let child_depth = if depth > usize::MAX as u128 { depth } else { depth + 1 };
                    proof {
                        if depth > usize::MAX {
                            lemma_lia_large_depth_query(**p, depth as nat);
                            lemma_lia_large_depth_query(**p, depth as nat + 1);
                        }
                    }
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Query(p, child_depth), Ghost(bound));
                },
                LiaQueryPlan::Neg(p) | LiaQueryPlan::Prev(_, p) | LiaQueryPlan::Once(_, p)
                | LiaQueryPlan::Next(_, p) | LiaQueryPlan::Eventually(_, p) => {
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Query(p, depth), Ghost(bound));
                },
                LiaQueryPlan::Conj(p, q) | LiaQueryPlan::Disj(p, q) | LiaQueryPlan::Since(_, p, q)
                | LiaQueryPlan::Until(_, p, q) => {
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Query(q, depth), Ghost(bound));
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Query(p, depth), Ghost(bound));
                },
            },
            LiaPhillyCheckStep::Term(node, depth) => match node {
                ConstIntAffineExpr::Const(_) => {},
                ConstIntAffineExpr::Var(v) => {
                    if !lia_philly_var_fits(*v, depth, limit) {
                        return false;
                    }
                },
                ConstIntAffineExpr::Smul(_, p) => {
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(p, depth), Ghost(bound));
                },
                ConstIntAffineExpr::Add(p, q) | ConstIntAffineExpr::Sub(p, q) => {
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(q, depth), Ghost(bound));
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(p, depth), Ghost(bound));
                },
            },
            LiaPhillyCheckStep::Args(args, i, depth) => {
                if i < args.len() {
                    proof {
                        let j = i as int;
                        let suffix = args@.skip(j);
                        assert(suffix.len() > 0);
                        assert(suffix.first() == args@[j]);
                        assert(suffix.drop_first() =~= args@.skip(j + 1));
                        lemma_lia_affine_args_head(suffix, depth as nat, bound);
                        if j + 1 == args@.len() {
                            assert(args@.skip(j + 1) =~= Seq::<ConstIntAffineExpr>::empty());
                        }
                        assert(lia_philly_args_cost(suffix) == 1 + lia_philly_term_cost(args@[j])
                            + lia_philly_args_cost(args@.skip(j + 1)));
                    }
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Args(args, i + 1, depth), Ghost(bound));
                    push_lia_philly_step(&mut work, LiaPhillyCheckStep::Term(&args[i], depth), Ghost(bound));
                }
            },
        }
        assert(lia_philly_work_cost(work@) < lia_philly_work_cost(before));
        assert(lia_philly_pending_check(work@, bound) == lia_philly_pending_check(before, bound));
    }
    true
}

spec fn lia_event_in_row(row: Seq<ExactInt>, tp: int) -> bool {
    exists|k: int| 0 <= k < row.len() && #[trigger] row[k].view_int() == tp
}

fn lia_row_has_timepoint(row: &[ExactInt], tp: &ExactInt) -> (found: bool)
    ensures
        found == lia_event_in_row(row@, tp.view_int()),
{
    let mut k = 0;
    while k < row.len()
        invariant
            k <= row@.len(),
            forall|i: int| 0 <= i < k ==> #[trigger] row@[i].view_int() != tp.view_int(),
        decreases row@.len() - k,
    {
        if row[k].eq_int(tp) {
            assert(row@[k as int].view_int() == tp.view_int());
            return true;
        }
        k += 1;
    }
    false
}

spec fn lia_event_in_relation(rows: Seq<Vec<ExactInt>>, tp: int) -> bool {
    exists|k: int| 0 <= k < rows.len() && #[trigger] lia_event_in_row(rows[k]@, tp)
}

fn lia_relation_has_timepoint(rows: &[Vec<ExactInt>], tp: &ExactInt) -> (found: bool)
    ensures
        found == lia_event_in_relation(rows@, tp.view_int()),
{
    let mut k = 0;
    while k < rows.len()
        invariant
            k <= rows@.len(),
            forall|i: int| 0 <= i < k ==> !#[trigger] lia_event_in_row(rows@[i]@, tp.view_int()),
        decreases rows@.len() - k,
    {
        if lia_row_has_timepoint(rows[k].as_slice(), tp) {
            assert(lia_event_in_row(rows@[k as int]@, tp.view_int()));
            return true;
        }
        k += 1;
    }
    false
}

fn lia_snapshot_has_timepoint(snapshot: &IntSnapshot, tp: &ExactInt) -> (found: bool)
    ensures
        found == int_snapshot_contains_spec(*snapshot, tp.view_int()),
{
    let rels = snapshot.relations();
    let mut k = 0;
    let ghost value = tp.view_int();
    while k < rels.len()
        invariant
            k <= rels@.len(),
            rels@ == snapshot.relations_spec(),
            value == tp.view_int(),
            forall|i: int| 0 <= i < k ==> !#[trigger] lia_event_in_relation(rels@[i].1@, value),
        decreases rels@.len() - k,
    {
        if lia_relation_has_timepoint(rels[k].1.as_slice(), tp) {
            proof {
                let r = k as int;
                let rows = rels@[r].1@;
                let j = choose|j: int| 0 <= j < rows.len() && #[trigger] lia_event_in_row(rows[j]@, value);
                let m = choose|m: int| 0 <= m < rows[j]@.len() && #[trigger] rows[j]@[m].view_int() == value;
                assert(rels@[r].1@[j]@[m].view_int() == value);
            }
            return true;
        }
        k += 1;
    }
    proof {
        if int_snapshot_contains_spec(*snapshot, value) {
            let (r, j, m) = choose|r: int, j: int, m: int|
                0 <= r < rels@.len() && 0 <= j < rels@[r].1@.len() && 0 <= m < rels@[r].1@[j]@.len()
                    && #[trigger] rels@[r].1@[j]@[m].view_int() == value;
            assert(lia_event_in_row(rels@[r].1@[j]@, value));
            assert(lia_event_in_relation(rels@[r].1@, value));
            assert(false);
        }
    }
    false
}

fn all_event_times_in_own_snapshot(trace: &IntIndexedTrace) -> (ok: bool)
    requires
        trace.wf_spec(),
    ensures
        ok == int_event_times_in_snapshot_spec(*trace),
{
    let snapshots = trace.snapshots();
    let base = trace.base_idx();
    let mut i = 0;
    while i < snapshots.len()
        invariant
            trace.wf_spec(),
            snapshots@ == trace.snapshots_spec(),
            base == trace.base_idx_spec(),
            i <= snapshots@.len(),
            forall|j: int| 0 <= j < i ==>
                #[trigger] int_snapshot_contains_spec(snapshots@[j], base as int + j),
        decreases snapshots@.len() - i,
    {
        let tp = ExactInt::from_i128(base as i128 + i as i128);
        if !lia_snapshot_has_timepoint(&snapshots[i], &tp) {
            assert(!int_snapshot_contains_spec(snapshots@[i as int], base as int + i as int));
            return false;
        }
        i += 1;
    }
    true
}

} // verus!

impl LiaPhillyCollapsedPlan {
    pub fn is_wf(&self) -> bool {
        lia_philly_plan_is_wf(self)
    }
}

fn matches_no_project(query: &LiaExecutableQuery) -> bool {
    let LiaExecutableQuery::Affine(root) = query else {
        return false;
    };
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        match node {
            LiaQueryPlan::Project(_) => return false,
            LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => {}
            LiaQueryPlan::Neg(p)
            | LiaQueryPlan::Adom(p)
            | LiaQueryPlan::Prev(_, p)
            | LiaQueryPlan::Once(_, p)
            | LiaQueryPlan::Next(_, p)
            | LiaQueryPlan::Eventually(_, p) => pending.push(p),
            LiaQueryPlan::Conj(p, q)
            | LiaQueryPlan::Disj(p, q)
            | LiaQueryPlan::Since(_, p, q)
            | LiaQueryPlan::Until(_, p, q) => {
                pending.push(q);
                pending.push(p);
            }
        }
    }
    true
}

impl fmt::Display for LiaPhillyRqcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain => write!(
                f,
                "formula binds Tp(v) under ExZ and requires sep_tp=true"
            ),
            LiaPhillyRqcError::UnsupportedBoundIntTp => {
                write!(f, "cannot separate ExZ-bound Tp(v) into active domain equality")
            }
            LiaPhillyRqcError::TimesNotInDataDomain => {
                write!(f, "an event's global timepoint is missing from its own snapshot")
            }
            LiaPhillyRqcError::NonLinearExZTarget => {
                write!(f, "ExZ-quantified variable occurs nonlinearly (`!IntFormula.LinearInExZ`)")
            }
            LiaPhillyRqcError::PeriodOverflow => {
                write!(f, "target coefficient LCM or cut-sampling period overflowed bounds")
            }
            LiaPhillyRqcError::BinderIndexUnderflow => {
                write!(f, "de Bruijn variable index underflow during LIA Philly RQC")
            }
            LiaPhillyRqcError::BinderIndexOverflow => {
                write!(f, "de Bruijn variable index overflow during LIA Philly RQC")
            }
            LiaPhillyRqcError::MalformedTrace => {
                write!(f, "malformed integer trace or out-of-bounds anchor")
            }
            LiaPhillyRqcError::MalformedEnv => {
                write!(f, "integer environment shorter than plan min_env_len")
            }
            LiaPhillyRqcError::InvalidPlan => {
                write!(f, "Philly LIA RQC plan failed well-formedness checks")
            }
            LiaPhillyRqcError::Compile(err) => write!(f, "LIA CTRA compilation error: {err:?}"),
            LiaPhillyRqcError::Eval(err) => write!(f, "LIA evaluation error: {err}"),
        }
    }
}

impl std::error::Error for LiaPhillyRqcError {}

impl From<LiaCompileError> for LiaPhillyRqcError {
    fn from(err: LiaCompileError) -> Self {
        LiaPhillyRqcError::Compile(err)
    }
}

impl From<LiaEvalError> for LiaPhillyRqcError {
    fn from(err: LiaEvalError) -> Self {
        LiaPhillyRqcError::Eval(err)
    }
}

// Formula folds share the same child ordering for rewriting, compilation, and
// scope checks. Frames borrow their source so error cleanup also stays iterative.
enum Children<T> {
    Leaf,
    Unary(T),
    Binary(T, T),
}

fn formula_children(node: &IntFormula) -> Children<&IntFormula> {
    use IntFormula::*;
    match node {
        Atom(_) | Rel { .. } | Tp(_) => Children::Leaf,
        Neg(p) | ExAdom(p) | ExZ(p) | Prev(_, p) | Once(_, p) | Next(_, p) | Eventually(_, p) => {
            Children::Unary(p)
        }
        Conj(p, q) | Disj(p, q) | Since(_, p, q) | Until(_, p, q) => Children::Binary(p, q),
    }
}

fn fold_formula<T>(
    root: &IntFormula,
    mut build: impl FnMut(&IntFormula, usize, Children<T>) -> Result<T, LiaPhillyRqcError>,
) -> Result<T, LiaPhillyRqcError> {
    enum Step<'a> {
        Enter(&'a IntFormula, usize),
        BuildUnary(&'a IntFormula, usize),
        BuildBinary(&'a IntFormula, usize),
    }
    let mut pending = vec![Step::Enter(root, 0)];
    let mut values = Vec::new();
    while let Some(step) = pending.pop() {
        let (node, depth, children) = match step {
            Step::Enter(node, depth) => match formula_children(node) {
                Children::Leaf => (node, depth, Children::Leaf),
                Children::Unary(p) => {
                    let child_depth = match node {
                        IntFormula::ExAdom(_) | IntFormula::ExZ(_) => add_index(depth, 1)?,
                        _ => depth,
                    };
                    pending.push(Step::BuildUnary(node, depth));
                    pending.push(Step::Enter(p, child_depth));
                    continue;
                }
                Children::Binary(p, q) => {
                    pending.push(Step::BuildBinary(node, depth));
                    pending.push(Step::Enter(q, depth));
                    pending.push(Step::Enter(p, depth));
                    continue;
                }
            },
            Step::BuildUnary(node, depth) => (node, depth, Children::Unary(values.pop().unwrap())),
            Step::BuildBinary(node, depth) => {
                let right = values.pop().unwrap();
                (node, depth, Children::Binary(values.pop().unwrap(), right))
            }
        };
        values.push(build(node, depth, children)?);
    }
    Ok(values.pop().unwrap())
}

fn rebuild_formula(node: &IntFormula, children: Children<IntFormula>) -> IntFormula {
    use IntFormula::*;
    match (node, children) {
        (Atom(_) | Rel { .. } | Tp(_), Children::Leaf) => node.clone(),
        (Neg(_), Children::Unary(p)) => Neg(Box::new(p)),
        (ExAdom(_), Children::Unary(p)) => ExAdom(Box::new(p)),
        (ExZ(_), Children::Unary(p)) => ExZ(Box::new(p)),
        (Prev(i, _), Children::Unary(p)) => Prev(i.clone(), Box::new(p)),
        (Once(i, _), Children::Unary(p)) => Once(i.clone(), Box::new(p)),
        (Next(i, _), Children::Unary(p)) => Next(i.clone(), Box::new(p)),
        (Eventually(i, _), Children::Unary(p)) => Eventually(i.clone(), Box::new(p)),
        (Conj(_, _), Children::Binary(p, q)) => Conj(Box::new(p), Box::new(q)),
        (Disj(_, _), Children::Binary(p, q)) => Disj(Box::new(p), Box::new(q)),
        (Since(i, _, _), Children::Binary(p, q)) => Since(i.clone(), Box::new(p), Box::new(q)),
        (Until(i, _, _), Children::Binary(p, q)) => Until(i.clone(), Box::new(p), Box::new(q)),
        _ => unreachable!("formula frame disagrees with source constructor"),
    }
}

fn compile_node(
    node: &IntFormula,
    children: Children<LiaQueryPlan>,
) -> Result<LiaQueryPlan, LiaPhillyRqcError> {
    use Children::*;
    use LiaQueryPlan as Plan;
    Ok(match (node, children) {
        (IntFormula::Atom(a), Leaf) => {
            Plan::Atom(ConstIntAtom::from_int_atom(a)?.ok_or(LiaCompileError::NonAffineProduct)?)
        }
        (IntFormula::Rel { rel, args }, Leaf) => Plan::Rel {
            rel: rel.clone(),
            args: args.iter().map(|&v| ConstIntAffineExpr::Var(v)).collect(),
        },
        (IntFormula::Tp(v), Leaf) => Plan::Tp(*v),
        (IntFormula::Neg(_), Unary(p)) => Plan::Neg(Box::new(p)),
        (IntFormula::ExAdom(_), Unary(p)) => Plan::Adom(Box::new(p)),
        (IntFormula::ExZ(_), Unary(_)) => return Err(LiaPhillyRqcError::InvalidPlan),
        (IntFormula::Prev(i, _), Unary(p)) => Plan::Prev(i.clone(), Box::new(p)),
        (IntFormula::Once(i, _), Unary(p)) => Plan::Once(i.clone(), Box::new(p)),
        (IntFormula::Next(i, _), Unary(p)) => Plan::Next(i.clone(), Box::new(p)),
        (IntFormula::Eventually(i, _), Unary(p)) => Plan::Eventually(i.clone(), Box::new(p)),
        (IntFormula::Conj(_, _), Binary(p, q)) => Plan::Conj(Box::new(p), Box::new(q)),
        (IntFormula::Disj(_, _), Binary(p, q)) => Plan::Disj(Box::new(p), Box::new(q)),
        (IntFormula::Since(i, _, _), Binary(p, q)) => {
            Plan::Since(i.clone(), Box::new(p), Box::new(q))
        }
        (IntFormula::Until(i, _, _), Binary(p, q)) => {
            Plan::Until(i.clone(), Box::new(p), Box::new(q))
        }
        _ => unreachable!("formula frame disagrees with source constructor"),
    })
}

#[derive(Clone, Copy)]
enum PolyOp {
    Add,
    Sub,
    Mul,
}

impl PolyOp {
    fn apply(self, a: IntPoly, b: IntPoly) -> IntPoly {
        let a = Box::new(a);
        let b = Box::new(b);
        match self {
            Self::Add => IntPoly::Add(a, b),
            Self::Sub => IntPoly::Sub(a, b),
            Self::Mul => IntPoly::Mul(a, b),
        }
    }

    fn exact(self, a: &ExactInt, b: &ExactInt) -> ExactInt {
        match self {
            Self::Add => a.add(b),
            Self::Sub => a.sub(b),
            Self::Mul => a.mul(b),
        }
    }
}

fn fold_poly<T>(
    root: &IntPoly,
    mut constant: impl FnMut(&ExactInt) -> T,
    mut variable: impl FnMut(usize) -> Result<T, LiaPhillyRqcError>,
    mut combine: impl FnMut(PolyOp, T, T) -> Result<T, LiaPhillyRqcError>,
) -> Result<T, LiaPhillyRqcError> {
    enum Step<'a> {
        Enter(&'a IntPoly),
        Build(PolyOp),
    }
    let mut pending = vec![Step::Enter(root)];
    let mut values = Vec::new();
    while let Some(step) = pending.pop() {
        let value = match step {
            Step::Enter(IntPoly::Const(c)) => constant(c),
            Step::Enter(IntPoly::Var(v)) => variable(*v)?,
            Step::Enter(node) => {
                let (op, a, b) = match node {
                    IntPoly::Add(a, b) => (PolyOp::Add, a, b),
                    IntPoly::Sub(a, b) => (PolyOp::Sub, a, b),
                    IntPoly::Mul(a, b) => (PolyOp::Mul, a, b),
                    _ => unreachable!("polynomial leaves were handled above"),
                };
                pending.push(Step::Build(op));
                pending.push(Step::Enter(b));
                pending.push(Step::Enter(a));
                continue;
            }
            Step::Build(op) => {
                let right = values.pop().unwrap();
                combine(op, values.pop().unwrap(), right)?
            }
        };
        values.push(value);
    }
    Ok(values.pop().unwrap())
}

fn int_const(n: i128) -> IntPoly {
    IntPoly::Const(ExactInt::from_i128(n))
}

fn int_cmp(op: CmpOp, lhs: IntPoly, rhs: IntPoly) -> IntFormula {
    IntFormula::Atom(IntArithAtom::cmp(op, lhs, rhs))
}

fn int_congr(expr: IntPoly, modulus: usize, rem: ExactInt) -> IntFormula {
    IntFormula::Atom(IntArithAtom::congr(expr, modulus, rem))
}

fn adom_equality(target: usize, body: IntFormula) -> IntFormula {
    let eq = int_cmp(CmpOp::Eq, IntPoly::Var(0), IntPoly::Var(target));
    IntFormula::ExAdom(Box::new(IntFormula::Conj(Box::new(eq), Box::new(body))))
}

fn separate_db(sep_tp: bool, root: &IntFormula) -> Result<IntFormula, LiaPhillyRqcError> {
    fold_formula(root, |node, target, children| {
        Ok(match node {
            IntFormula::Rel { rel, args } => {
                let slots = args.iter().filter(|&&v| v == target).count();
                if slots == 0 {
                    return Ok(rebuild_formula(node, children));
                }
                // The highest argument position supplies the outermost binder.
                let mut next_slot = 0;
                let args = args
                    .iter()
                    .map(|&v| {
                        if v == target {
                            let slot = next_slot;
                            next_slot += 1;
                            Ok(slot)
                        } else {
                            add_index(v, slots)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let mut body = IntFormula::Rel {
                    rel: rel.clone(),
                    args,
                };
                for remaining in (1..=slots).rev() {
                    body = adom_equality(add_index(target, remaining)?, body);
                }
                body
            }
            IntFormula::Tp(v) if *v == target => {
                if !sep_tp {
                    return Err(LiaPhillyRqcError::UnsupportedBoundIntTp);
                }
                adom_equality(add_index(*v, 1)?, IntFormula::Tp(0))
            }
            _ => rebuild_formula(node, children),
        })
    })
}

struct SplitPoly {
    coeff: ExactInt,
    rest: IntPoly,
    has_target: bool,
    constant: Option<ExactInt>,
}

fn split_target_poly(poly: &IntPoly, target: usize) -> Result<SplitPoly, LiaPhillyRqcError> {
    fold_poly(
        poly,
        |c| SplitPoly {
            coeff: ExactInt::zero(),
            rest: IntPoly::Const(c.clone()),
            has_target: false,
            constant: Some(c.clone()),
        },
        |v| {
            let has_target = v == target;
            let (coeff, rest) = if has_target {
                (ExactInt::one(), int_const(0))
            } else {
                (ExactInt::zero(), IntPoly::Var(v))
            };
            Ok(SplitPoly {
                coeff,
                rest,
                has_target,
                constant: None,
            })
        },
        |op, a, b| {
            let has_target = a.has_target || b.has_target;
            let constant = a
                .constant
                .as_ref()
                .zip(b.constant.as_ref())
                .map(|(a, b)| op.exact(a, b));
            let (coeff, rest) = match op {
                PolyOp::Add | PolyOp::Sub => {
                    (op.exact(&a.coeff, &b.coeff), op.apply(a.rest, b.rest))
                }
                PolyOp::Mul if !has_target => (ExactInt::zero(), op.apply(a.rest, b.rest)),
                PolyOp::Mul => {
                    let (constant, other_coeff, other_rest) = if let Some(k) = a.constant {
                        (k, b.coeff, b.rest)
                    } else if let Some(k) = b.constant {
                        (k, a.coeff, a.rest)
                    } else {
                        return Err(LiaPhillyRqcError::NonLinearExZTarget);
                    };
                    (
                        constant.mul(&other_coeff),
                        op.apply(IntPoly::Const(constant), other_rest),
                    )
                }
            };
            Ok(SplitPoly {
                coeff,
                rest,
                has_target,
                constant,
            })
        },
    )
}

fn split_target_atom(
    atom: &IntArithAtom,
    target: usize,
) -> Result<(ExactInt, IntPoly), LiaPhillyRqcError> {
    match atom {
        IntArithAtom::Cmp { lhs, rhs, .. } => {
            let lhs = split_target_poly(lhs, target)?;
            let rhs = split_target_poly(rhs, target)?;
            Ok((
                lhs.coeff.sub(&rhs.coeff),
                PolyOp::Sub.apply(lhs.rest, rhs.rest),
            ))
        }
        IntArithAtom::Congr { expr, .. } => {
            let split = split_target_poly(expr, target)?;
            Ok((split.coeff, split.rest))
        }
    }
}

fn target_coeff_lcm(root: &IntFormula) -> Result<usize, LiaPhillyRqcError> {
    let mut lcm = 1;
    fold_formula(root, |node, target, _| {
        if let IntFormula::Atom(atom) = node {
            let (coeff, _) = split_target_atom(atom, target)?;
            if !coeff.is_zero() {
                lcm = extend_period(lcm, coefficient_abs(&coeff)? as u128)?;
            }
        }
        Ok(())
    })?;
    Ok(lcm)
}

/// Scale each target atom and accumulate the joint period during the same walk.
fn scale_formula(root: &IntFormula, lcm: usize) -> Result<(IntFormula, usize), LiaPhillyRqcError> {
    let mut period = lcm;
    let scaled = fold_formula(root, |node, target, children| {
        let IntFormula::Atom(atom) = node else {
            return Ok(rebuild_formula(node, children));
        };
        let (coeff, rest) = split_target_atom(atom, target)?;
        let negative = coeff.is_negative();
        let q = if coeff.is_zero() {
            1
        } else {
            lcm / coefficient_abs(&coeff)?
        };
        let factor = ExactInt::from_i128(if negative { -(q as i128) } else { q as i128 });
        let expr = if coeff.is_zero() {
            rest
        } else {
            let scaled_rest = PolyOp::Mul.apply(IntPoly::Const(factor.clone()), rest);
            PolyOp::Add.apply(IntPoly::Var(target), scaled_rest)
        };
        Ok(match atom {
            IntArithAtom::Cmp { op, .. } => {
                int_cmp(scaled_cmp_op(negative, *op), expr, int_const(0))
            }
            IntArithAtom::Congr { modulus, rem, .. } if coeff.is_zero() => {
                int_congr(expr, *modulus, rem.clone())
            }
            IntArithAtom::Congr { modulus, rem, .. } => {
                let scaled_modulus = (*modulus as u128)
                    .checked_mul(q as u128)
                    .ok_or(LiaPhillyRqcError::PeriodOverflow)?;
                period = extend_period(period, scaled_modulus)?;
                // The checked joint period is a multiple of the scaled modulus.
                let scaled_modulus = usize::try_from(scaled_modulus)
                    .map_err(|_| LiaPhillyRqcError::PeriodOverflow)?;
                int_congr(expr, scaled_modulus, factor.mul(rem))
            }
        })
    })?;
    Ok((scaled, period))
}

struct IntTemplate {
    slots: usize,
    expr: IntPoly,
}

fn rewrite_poly(
    poly: &IntPoly,
    rename: impl FnMut(usize) -> Result<IntPoly, LiaPhillyRqcError>,
) -> Result<IntPoly, LiaPhillyRqcError> {
    fold_poly(
        poly,
        |c| IntPoly::Const(c.clone()),
        rename,
        |op, a, b| Ok(op.apply(a, b)),
    )
}

fn collect_int_templates(root: &IntFormula) -> Result<Vec<IntTemplate>, LiaPhillyRqcError> {
    let mut templates = Vec::new();
    fold_formula(root, |node, target, _| {
        if let IntFormula::Atom(IntArithAtom::Cmp {
            lhs: IntPoly::Add(var, rest),
            rhs,
            ..
        }) = node
        {
            if matches!(var.as_ref(), IntPoly::Var(v) if *v == target)
                && matches!(rhs, IntPoly::Const(c) if c.is_zero())
            {
                // Slots retain the local De Bruijn order of the source binders.
                let rest = rewrite_poly(rest, |v| Ok(IntPoly::Var(project_index(v, target, 0)?)))?;
                templates.push(IntTemplate {
                    slots: target,
                    expr: PolyOp::Sub.apply(int_const(0), rest),
                });
            }
        }
        Ok(())
    })?;
    Ok(templates)
}

fn substitute_candidate(
    root: &IntFormula,
    candidate: &IntPoly,
    slots: usize,
) -> Result<IntFormula, LiaPhillyRqcError> {
    fold_formula(root, |node, target, children| {
        let substitute_poly = |p| {
            rewrite_poly(p, |v| {
                if v == target {
                    rewrite_poly(candidate, |free| Ok(IntPoly::Var(add_index(free, target)?)))
                } else {
                    Ok(IntPoly::Var(project_index(v, target, slots)?))
                }
            })
        };
        Ok(match node {
            IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }) => {
                int_cmp(*op, substitute_poly(lhs)?, substitute_poly(rhs)?)
            }
            IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem }) => {
                int_congr(substitute_poly(expr)?, *modulus, rem.clone())
            }
            IntFormula::Rel { rel, args } => {
                let args = args
                    .iter()
                    .map(|&v| project_index(v, target, slots))
                    .collect::<Result<Vec<_>, _>>()?;
                IntFormula::Rel {
                    rel: rel.clone(),
                    args,
                }
            }
            IntFormula::Tp(v) => IntFormula::Tp(project_index(*v, target, slots)?),
            _ => rebuild_formula(node, children),
        })
    })
}

fn disjoin_int(mut formulas: Vec<IntFormula>) -> IntFormula {
    while formulas.len() > 1 {
        let mut next = Vec::with_capacity(formulas.len().div_ceil(2));
        let mut round = formulas.into_iter();
        while let Some(left) = round.next() {
            next.push(match round.next() {
                Some(right) => IntFormula::Disj(Box::new(left), Box::new(right)),
                None => left,
            });
        }
        formulas = next;
    }
    formulas
        .pop()
        .unwrap_or_else(|| int_cmp(CmpOp::Eq, int_const(0), int_const(1)))
}

fn eliminate_ex_z(sep_tp: bool, root: &IntFormula) -> Result<IntFormula, LiaPhillyRqcError> {
    let separated = separate_db(sep_tp, root)?;
    let lcm = target_coeff_lcm(&separated)?;
    let (scaled, period) = scale_formula(&separated, lcm)?;
    let templates = collect_int_templates(&scaled)?;
    let div_cond = int_congr(IntPoly::Var(0), lcm, ExactInt::zero());
    let full = IntFormula::Conj(Box::new(div_cond), Box::new(scaled));

    let mut candidates = Vec::new();
    for residue in 0..period {
        candidates.push(substitute_candidate(&full, &int_const(residue as i128), 0)?);
    }
    let period = period as i128;
    for IntTemplate { slots, expr } in templates {
        let mut offsets = Vec::new();
        for delta in -period..=period {
            let candidate = PolyOp::Add.apply(expr.clone(), int_const(delta));
            offsets.push(substitute_candidate(&full, &candidate, slots)?);
        }
        let mut branch = disjoin_int(offsets);
        for _ in 0..slots {
            branch = IntFormula::ExAdom(Box::new(branch));
        }
        candidates.push(branch);
    }
    Ok(disjoin_int(candidates))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interval::Interval;
    use crate::lia_compiler::{IntSnapshot, compile_lia, eval_lia_plan};

    fn ex_z(body: IntFormula) -> IntFormula {
        IntFormula::ExZ(Box::new(body))
    }

    fn adom(body: IntFormula) -> IntFormula {
        IntFormula::ExAdom(Box::new(body))
    }

    fn and(p: IntFormula, q: IntFormula) -> IntFormula {
        IntFormula::Conj(Box::new(p), Box::new(q))
    }

    fn rel(name: &str, args: &[usize]) -> IntFormula {
        IntFormula::Rel {
            rel: name.into(),
            args: args.to_vec(),
        }
    }

    fn trace(base_idx: usize, rows: &[&[(&str, &[i128])]]) -> IntIndexedTrace {
        let snapshots = rows
            .iter()
            .map(|row| {
                let mut snapshot = IntSnapshot::new();
                for &(name, tuple) in *row {
                    snapshot.insert(
                        name,
                        vec![tuple.iter().copied().map(ExactInt::from_i128).collect()],
                    );
                }
                snapshot
            })
            .collect();
        let stamps = (0..rows.len())
            .map(|i| ExactRat::from_i128(i as i128))
            .collect();
        IntIndexedTrace::from_parts(stamps, snapshots, base_idx).unwrap()
    }

    fn compare_with_baseline(
        sep_tp: bool,
        f: &IntFormula,
        input: &IntIndexedTrace,
        environments: &[&[i128]],
    ) -> Vec<bool> {
        let philly = compile_lia_philly_rqc(sep_tp, f).unwrap();
        let baseline = compile_lia(f).unwrap();
        assert!(matches_no_project(philly.body()));
        assert_eq!(philly.min_env_len(), f.min_env_len());
        assert_eq!(philly.past(), baseline.past());
        assert_eq!(philly.future(), baseline.future());
        let mut results = Vec::new();
        for vals in environments {
            let env: Vec<_> = vals.iter().copied().map(ExactInt::from_i128).collect();
            for anchor in 0..input.len() {
                let actual = try_eval_lia_philly_plan(&philly, input, anchor, &env).unwrap();
                assert_eq!(actual, eval_lia_plan(&baseline, input, anchor, &env));
                results.push(actual);
            }
        }
        results
    }

    #[test]
    fn native_period_and_comparison_helpers() {
        assert_eq!(checked_lcm_philly_period(0, 7), None);
        assert_eq!(checked_lcm_philly_period(7, 0), None);
        assert_eq!(checked_lcm_philly_period(21, 6), Some(42));
        assert_eq!(checked_lcm_philly_period(6, 21), Some(42));
        assert_eq!(
            checked_lcm_philly_period(usize::MAX as u128, usize::MAX as u128),
            Some(usize::MAX)
        );
        assert_eq!(checked_lcm_philly_period(usize::MAX as u128 + 1, 1), None);
        assert_eq!(checked_lcm_philly_period(u128::MAX, u128::MAX - 1), None);
        assert_eq!(
            check_lia_philly_period_budget(0),
            Err(LiaPhillyRqcError::PeriodOverflow)
        );
        assert_eq!(check_lia_philly_period_budget(16_384), Ok(()));
        assert_eq!(
            check_lia_philly_period_budget(16_385),
            Err(LiaPhillyRqcError::PeriodOverflow)
        );
        for op in [
            CmpOp::Eq,
            CmpOp::Ne,
            CmpOp::Lt,
            CmpOp::Le,
            CmpOp::Gt,
            CmpOp::Ge,
        ] {
            assert_eq!(scaled_cmp_op(false, op), op);
            assert_eq!(scaled_cmp_op(true, op), op.rev());
        }
        assert_eq!(
            disjoin_int(Vec::new()),
            int_cmp(CmpOp::Eq, int_const(0), int_const(1))
        );
    }

    #[test]
    fn no_ex_z_checks_deep_formula_without_recursion() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                for (tail, expected) in [
                    (IntFormula::Tp(0), true),
                    (
                        IntFormula::Conj(
                            Box::new(IntFormula::Tp(0)),
                            Box::new(ex_z(IntFormula::Tp(1))),
                        ),
                        false,
                    ),
                ] {
                    let mut node = tail;
                    for _ in 0..16_384 {
                        let conj = IntFormula::Conj(Box::new(node), Box::new(IntFormula::Tp(0)));
                        node = IntFormula::ExAdom(Box::new(conj));
                    }

                    let actual = is_no_ex_z(&node);
                    drop(node); // IntFormula's destructor also uses an explicit stack.
                    assert_eq!(actual, expected);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn bound_ex_z_tp_restores_sibling_scope() {
        let left = ex_z(adom(IntFormula::Tp(0)));
        let right = adom(IntFormula::Tp(1));
        let f = IntFormula::Conj(Box::new(left), Box::new(right));
        assert!(has_no_bound_ex_z_tp(&f));
    }

    #[test]
    fn bound_ex_z_tp_checks_deep_scope_without_recursion() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                const DEPTH: usize = 16_384;
                for (index, expected) in [(DEPTH, false), (DEPTH + 1, true)] {
                    let mut body = IntFormula::Tp(index);
                    for _ in 0..DEPTH {
                        body = adom(body);
                    }
                    assert_eq!(has_no_bound_ex_z_tp(&ex_z(body)), expected);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn binder_and_linearity_checks_distinguish_scopes() {
        let product = |a, b| IntPoly::Var(a).mul(IntPoly::Var(b));
        let free_product = int_cmp(CmpOp::Eq, product(0, 1), int_const(0));
        assert!(is_no_ex_z(&free_product));
        assert!(is_linear_in_ex_z(&free_product));
        assert!(has_no_bound_ex_z_tp(&free_product));
        assert!(!is_linear_in_ex_z(&ex_z(free_product.clone())));
        assert!(is_linear_in_ex_z(&ex_z(adom(int_cmp(
            CmpOp::Eq,
            product(0, 2),
            int_const(0)
        )))));
        assert!(!is_linear_in_ex_z(&ex_z(adom(int_cmp(
            CmpOp::Eq,
            product(0, 1),
            int_const(0)
        )))));
        assert!(is_linear_in_ex_z(&ex_z(int_cmp(
            CmpOp::Eq,
            int_const(8).sub(int_const(2)).mul(IntPoly::Var(0)),
            int_const(0),
        ))));
        assert!(!is_no_ex_z(&ex_z(IntFormula::Tp(1))));
        assert!(has_no_bound_ex_z_tp(&ex_z(adom(IntFormula::Tp(0)))));
        assert!(!has_no_bound_ex_z_tp(&ex_z(adom(IntFormula::Tp(1)))));
        assert!(has_no_bound_ex_z_tp(&ex_z(adom(IntFormula::Tp(2)))));
        assert_eq!(
            compile_lia_philly_rqc(false, &free_product),
            Err(LiaPhillyRqcError::Compile(
                LiaCompileError::NonAffineProduct
            )),
        );
    }

    #[test]
    fn validation_order_for_collapse_and_compile() {
        use LiaCompileError::{InvalidModulus, MalformedInterval, UnboundedHorizon, UnguardedAdom};
        use LiaPhillyRqcError::{BoundIntTpRequiresTimesInDomain, Compile, NonLinearExZTarget};

        let nonlinear = int_cmp(
            CmpOp::Eq,
            IntPoly::Var(0).mul(IntPoly::Var(0)),
            int_const(0),
        );
        let clash = ex_z(and(IntFormula::Tp(0), nonlinear.clone()));
        let invalid = and(
            clash.clone(),
            int_congr(IntPoly::Var(0), 0, ExactInt::zero()),
        );
        assert_eq!(
            rqc_collapse_lia_philly(false, &invalid),
            Err(Compile(InvalidModulus))
        );
        assert_eq!(
            compile_lia_philly_rqc(false, &invalid),
            Err(Compile(InvalidModulus))
        );
        assert_eq!(
            rqc_collapse_lia_philly(false, &clash),
            Err(NonLinearExZTarget)
        );
        assert_eq!(
            compile_lia_philly_rqc(false, &clash),
            Err(BoundIntTpRequiresTimesInDomain)
        );
        assert_eq!(
            rqc_collapse_lia_philly(false, &ex_z(IntFormula::Tp(0))),
            Err(BoundIntTpRequiresTimesInDomain)
        );
        assert_eq!(
            compile_lia_philly_rqc(true, &ex_z(nonlinear)),
            Err(NonLinearExZTarget)
        );

        let negative = Interval::closed(ExactRat::from_i128(-2), ExactRat::from_i128(-1));
        let malformed = IntFormula::Prev(negative, Box::new(invalid));
        assert_eq!(
            compile_lia_philly_rqc(false, &malformed),
            Err(Compile(MalformedInterval))
        );
        let unguarded = adom(clash);
        assert_eq!(
            compile_lia_philly_rqc(false, &unguarded),
            Err(Compile(UnguardedAdom))
        );
        let unbounded = IntFormula::Eventually(
            Interval::unbounded(ExactRat::zero(), false),
            Box::new(unguarded),
        );
        assert_eq!(
            compile_lia_philly_rqc(false, &unbounded),
            Err(Compile(UnboundedHorizon))
        );
    }

    #[test]
    fn rejects_coefficient_and_joint_period_overflow() {
        use LiaPhillyRqcError::PeriodOverflow;
        let cmp = |n| int_cmp(CmpOp::Eq, int_const(n).mul(IntPoly::Var(0)), int_const(0));
        let congr = |n, m| int_congr(int_const(n).mul(IntPoly::Var(0)), m, ExactInt::zero());
        for body in [
            cmp(16_385),
            cmp(i128::MIN),
            and(cmp(127), cmp(131)),
            and(cmp(2), congr(1, 8_193)),
            and(congr(1, 127), congr(1, 131)),
        ] {
            let formula = ex_z(body);
            assert_eq!(
                rqc_collapse_lia_philly(false, &formula),
                Err(PeriodOverflow)
            );
            assert_eq!(compile_lia_philly_rqc(false, &formula), Err(PeriodOverflow));
        }
        // A congruence on a non-target variable (`coeff == 0`) does not enter `M` (`RqcLIA.lean`).
        let free_congr = ex_z(and(
            int_cmp(CmpOp::Eq, IntPoly::Var(0), int_const(0)),
            int_congr(IntPoly::Var(1), 20_000, ExactInt::zero()),
        ));
        let input = trace(0, &[&[]]);
        assert_eq!(
            compare_with_baseline(false, &free_congr, &input, &[&[0], &[20_000], &[1]]),
            [true, true, false]
        );
    }

    #[test]
    fn separation_shifts_free_variables_and_binds_each_target_occurrence() {
        let rel_body = rel("R", &[0, 1, 0]);
        let isolated = separate_db(false, &rel_body).unwrap();
        assert_eq!(
            isolated,
            adom_equality(1, adom_equality(2, rel("R", &[0, 3, 1])))
        );
        assert_eq!(
            separate_db(true, &adom(IntFormula::Tp(1))).unwrap(),
            adom(adom_equality(2, IntFormula::Tp(0))),
        );
        assert_eq!(
            separate_db(false, &rel("R", &[0, usize::MAX])),
            Err(LiaPhillyRqcError::BinderIndexOverflow),
        );
        let input = trace(0, &[&[("R", &[31, 5, 31])], &[("R", &[31, 5, 32])]]);
        assert_eq!(
            compare_with_baseline(false, &ex_z(rel_body), &input, &[&[5], &[8]]),
            [true, false, false, false],
        );
    }

    #[test]
    fn nested_active_domain_slots_and_temporal_cuts_match_baseline() {
        // At the cut both original active-domain binders are in scope. The
        // witness exceeds the base period, and reversing the two slots changes it.
        let sum = IntPoly::Var(1).sub(IntPoly::Var(0)).add(IntPoly::Var(3));
        let cut = int_cmp(CmpOp::Eq, IntPoly::Var(2), sum);
        let nested = adom(and(rel("Outer", &[0]), adom(and(rel("Inner", &[0]), cut))));
        let next = IntFormula::Next(
            Interval::closed_point(ExactRat::from_i128(1)),
            Box::new(nested),
        );
        let formula = ex_z(and(
            next,
            int_cmp(CmpOp::Ge, IntPoly::Var(0), int_const(90)),
        ));
        let input = trace(0, &[&[], &[("Outer", &[150]), ("Inner", &[30])], &[]]);
        assert_eq!(
            compare_with_baseline(false, &formula, &input, &[&[1], &[-100]]),
            [true, false, false, false, false, false],
        );
    }

    #[test]
    fn signed_scaling_congruence_and_nested_integer_binders_match_baseline() {
        let lower = int_cmp(CmpOp::Lt, int_const(-2).mul(IntPoly::Var(0)), int_const(-6));
        let upper = int_cmp(
            CmpOp::Le,
            int_const(3).mul(IntPoly::Var(0)),
            IntPoly::Var(1),
        );
        let residue = int_congr(
            int_const(-2).mul(IntPoly::Var(0)),
            3,
            ExactInt::from_i128(-2),
        );
        let formula = ex_z(and(lower, and(upper, residue)));
        let input = trace(0, &[&[]]);
        assert_eq!(
            compare_with_baseline(false, &formula, &input, &[&[11], &[12], &[15]]),
            [false, true, true]
        );

        let inner = ex_z(int_cmp(
            CmpOp::Eq,
            IntPoly::Var(0),
            IntPoly::Var(1).add(int_const(100)),
        ));
        let outer = ex_z(and(
            inner,
            int_cmp(CmpOp::Eq, IntPoly::Var(0), int_const(i128::MIN)),
        ));
        assert_eq!(compare_with_baseline(false, &outer, &input, &[&[]]), [true]);
    }

    #[test]
    fn canceled_free_variables_preserve_input_minimum_environment() {
        let canceled = |index| {
            int_cmp(
                CmpOp::Eq,
                IntPoly::Var(index).sub(IntPoly::Var(index)),
                int_const(0),
            )
        };
        let input = trace(0, &[&[]]);
        for f in [canceled(4), ex_z(canceled(5))] {
            let plan = compile_lia_philly_rqc(false, &f).unwrap();
            assert_eq!(plan.min_env_len(), 5);
            assert_eq!(plan.body().min_env_len(), 0);
            assert_eq!(
                try_eval_lia_philly_plan(&plan, &input, 0, &[]),
                Err(LiaPhillyRqcError::MalformedEnv)
            );
            assert_eq!(
                compare_with_baseline(false, &f, &input, &[&[0, 0, 0, 0, 0]]),
                [true]
            );
        }
    }

    #[test]
    fn time_separation_validates_each_snapshot_and_handles_large_base_indices() {
        use LiaPhillyRqcError::{InvalidPlan, MalformedEnv, MalformedTrace, TimesNotInDataDomain};

        let base = usize::MAX - 2;
        let a = base as i128;
        let b = a + 1;
        let good = trace(base, &[&[("D", &[a])], &[("D", &[b])]]);
        let swapped = trace(base, &[&[("D", &[b])], &[("D", &[a])]]);
        let formula = ex_z(and(
            IntFormula::Tp(0),
            int_cmp(CmpOp::Eq, IntPoly::Var(0), IntPoly::Var(1)),
        ));
        assert_eq!(
            compare_with_baseline(true, &formula, &good, &[&[a], &[b]]),
            [true, false, false, true],
        );
        let plan = compile_lia_philly_rqc(true, &formula).unwrap();
        assert_eq!(
            try_eval_lia_philly_plan(&plan, &swapped, 0, &[]),
            Err(TimesNotInDataDomain)
        );
        assert_eq!(
            try_eval_lia_philly_plan(&plan, &good, 0, &[]),
            Err(MalformedEnv)
        );

        let mut invalid = plan.clone();
        invalid.requires_times_in_data_domain = false;
        assert_eq!(
            try_eval_lia_philly_plan(&invalid, &swapped, 0, &[]),
            Err(InvalidPlan)
        );
        assert_eq!(
            try_eval_lia_philly_plan(&invalid, &swapped, 2, &[]),
            Err(MalformedTrace)
        );
    }

    #[test]
    fn deep_formula_and_multiplication_use_heap_stacks() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut poly = IntPoly::Var(0);
                for _ in 0..8_192 {
                    poly = int_const(1).mul(poly);
                }
                let mut body = int_cmp(CmpOp::Eq, poly, int_const(3));
                for _ in 0..8_192 {
                    body = IntFormula::Neg(Box::new(body));
                }
                let f = ex_z(body);
                assert!(is_linear_in_ex_z(&f));
                assert!(has_no_bound_ex_z_tp(&f));
                let collapsed = rqc_collapse_lia_philly(false, &f).unwrap();
                assert!(is_no_ex_z(&collapsed));
                let plan = compile_lia_philly_rqc(false, &f).unwrap();
                let input = trace(0, &[&[]]);
                assert_eq!(try_eval_lia_philly_plan(&plan, &input, 0, &[]), Ok(true));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
