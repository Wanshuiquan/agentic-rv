//! Active-domain Restricted Quantifier Collapse (RQC) and bounded-horizon
//! compilation for two-sided LIA/Presburger Extended MFOLTL (`CrvBlock5/RqcLIA.lean`).
//!
//! The executable pass follows the Lean separation, scaling, and cut construction.

use std::fmt;
use vstd::prelude::*;

use crate::int_num::ExactInt;
use crate::lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot,
    build_lia_ctra, LiaCTRAPlan, LiaCompileError, LiaEvalError, LiaExecutableQuery, LiaQueryPlan,
};
#[cfg(verus_keep_ghost)]
use crate::lia_compiler::{
    eval_lia_plan_spec, eval_lia_spec, int_formula_min_env_spec, int_trace_len_spec,
    int_trace_wf_spec, lia_query_min_env_spec, presburger_affine_env_len, presburger_env_max,
    presburger_env_at, presburger_eval_affine, presburger_eval_poly, presburger_eval_affine_query,
    lemma_lia_affine_query_rebase, lemma_int_trace_slice,
    lemma_int_formula_rebase, presburger_eval_executable_query, presburger_value_in_window, presburger_eval_formula, presburger_int_range, presburger_eval_const_atom, presburger_eval_atom, presburger_formula_rel_holds, presburger_query_rel_holds, presburger_rows_for, presburger_formula_env_len, presburger_atom_env_len, presburger_poly_env_len, presburger_query_env_len, presburger_var_req,
};
#[cfg(verus_keep_ghost)]
use crate::lia_rqc::cmp_eval_int_spec;
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_eq, rat_le, rat_sub, rat_wf, rat_zero};
use crate::interval::{Interval, RightBound};
use crate::rqc::CmpOp;
use crate::trace::exact_rat_is_wf;
#[cfg(verus_keep_ghost)]
use crate::trace::window_bounds;
#[cfg(verus_keep_ghost)]
use crate::locality::{lemma_int_formula_window_local, lemma_window_exists};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_mod, lemma_mod_equivalence,
    lemma_mod_mod, lemma_mod_self_0,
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

spec fn lia_nearest_cut(cuts: Seq<int>, x: int) -> int
    recommends cuts.len() > 0,
    decreases cuts.len(),
{
    if cuts.len() <= 1 { cuts[0] } else {
        let c = cuts.last();
        let b = lia_nearest_cut(cuts.drop_last(),x);
        if (c <= x && (x < b || b < c)) || (x < c && c < b) { c } else { b }
    }
}

proof fn lemma_lia_nearest_cut(cuts: Seq<int>, x: int)
    requires cuts.len() > 0,
    ensures
        cuts.contains(lia_nearest_cut(cuts,x)),
        forall|j:int| 0 <= j < cuts.len() ==> #[trigger] cuts[j] <= x ==> cuts[j] <= lia_nearest_cut(cuts,x) <= x,
        x < lia_nearest_cut(cuts,x) ==> forall|j:int| 0 <= j < cuts.len() ==> lia_nearest_cut(cuts,x) <= #[trigger] cuts[j],
    decreases cuts.len(),
{
    let b = lia_nearest_cut(cuts,x);
    if cuts.len() == 1 {
        assert(b == cuts[0]);
        assert(cuts.contains(b));
    } else {
        let pre = cuts.drop_last();
        let a = lia_nearest_cut(pre,x);
        let c = cuts.last();
        lemma_lia_nearest_cut(pre,x);
        if b == c { assert(cuts[cuts.len() as int-1] == b); }
        else {
            assert(b == a);
            let j = choose|j:int| 0 <= j < pre.len() && #[trigger] pre[j] == a;
            assert(cuts[j] == a);
        }
        assert(cuts.contains(b));
        assert forall|j:int| 0 <= j < cuts.len() && #[trigger] cuts[j] <= x implies cuts[j] <= b <= x by {
            if j < pre.len() {
                assert(cuts[j] == pre[j]);
                assert(pre[j] <= a <= x);
            } else {
                assert(cuts[j] == c);
            }
        }
        if x < b {
            assert forall|j:int| 0 <= j < cuts.len() implies b <= #[trigger] cuts[j] by {
                if j < pre.len() {
                    assert(cuts[j] == pre[j]);
                    assert(x < a);
                    assert(a <= pre[j]);
                } else {
                    assert(cuts[j] == c);
                }
            }
        }
    }
}

spec fn lia_enumerates_sample(cuts: Seq<int>, modulus: int, y: int) -> bool {
    0 <= y < modulus || exists|j:int| 0 <= j < cuts.len() && -modulus <= y-#[trigger] cuts[j] <= modulus
}

spec fn lia_agrees_on_cuts(cuts: Seq<int>, x: int, y: int) -> bool {
    forall|j:int| 0 <= j < cuts.len() ==> ((x < #[trigger] cuts[j]) == (y < cuts[j])
        && (x == cuts[j]) == (y == cuts[j]))
}

/// Coverage for the residue and symmetric-offset candidates used by the Rust fold.
proof fn lemma_lia_candidate_cut_coverage(cuts: Seq<int>, m: int, x: int) -> (y: int)
    requires m > 0,
    ensures lia_enumerates_sample(cuts,m,y), lia_agrees_on_cuts(cuts,x,y), x % m == y % m,
{
    if cuts.len() == 0 {
        let y = x % m;
        lemma_mod_mod(x,m,1);
        assert(x % m == y % m);
        vstd::arithmetic::div_mod::lemma_mod_bound(x,m);
        y
    } else {
        lemma_lia_nearest_cut(cuts,x);
        let b = lia_nearest_cut(cuts,x);
        assert(cuts.contains(b));
        let k = choose|j:int| 0 <= j < cuts.len() && #[trigger] cuts[j] == b;
        assert(0 <= k < cuts.len() && cuts[k] == b);
        if x == b {
            assert(-m <= x-cuts[k] <= m);
            x
        } else if b < x {
            let d = x-b-1;
            lemma_fundamental_div_mod(d,m);
            let r = d % m;
            vstd::arithmetic::div_mod::lemma_mod_bound(d,m);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(d,m);
            assert(r <= d) by (nonlinear_arith)
                requires r + m * (d / m) == d, m > 0, d / m >= 0;
            let y = b+1+r;
            assert(b < y <= x);
            assert(-m <= y-cuts[k] <= m);
            assert(x-y == (d/m) * m) by (nonlinear_arith)
                requires x-y == m * (d/m);
            lemma_fundamental_div_mod_converse_mod(x-y,m,d/m,0);
            lemma_mod_equivalence(x,y,m);
            assert forall|j:int| 0 <= j < cuts.len() implies ((x < #[trigger] cuts[j]) == (y < cuts[j])
                && (x == cuts[j]) == (y == cuts[j])) by {
                if cuts[j] <= x { assert(cuts[j] <= b); }
            }
            y
        } else {
            let d = b-1-x;
            lemma_fundamental_div_mod(d,m);
            let r = d % m;
            vstd::arithmetic::div_mod::lemma_mod_bound(d,m);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(d,m);
            assert(r <= d) by (nonlinear_arith)
                requires r + m * (d / m) == d, m > 0, d / m >= 0;
            let y = b-1-r;
            assert(x <= y < b);
            assert(-m <= y-cuts[k] <= m);
            assert(x-y == (-(d/m)) * m) by (nonlinear_arith)
                requires d == b-1-x, y == b-1-r, r + m * (d/m) == d;
            lemma_fundamental_div_mod_converse_mod(x-y,m,-(d/m),0);
            lemma_mod_equivalence(x,y,m);
            assert forall|j:int| 0 <= j < cuts.len() implies ((x < #[trigger] cuts[j]) == (y < cuts[j])
                && (x == cuts[j]) == (y == cuts[j])) by {
                assert(b <= cuts[j]);
            }
            y
        }
    }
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

enum LiaGuardStep<'a> {
    Visit(&'a IntFormula, u128),
    Join(bool),
}

spec fn lia_guard_join(any: bool, a: bool, b: bool) -> bool {
    if any { a || b } else { a && b }
}

spec fn lia_guard_finish(work: Seq<LiaGuardStep>, values: Seq<bool>) -> Option<Seq<bool>>
    decreases work.len(),
{
    if work.len() == 0 { Some(values) }
    else {
        let rest = work.drop_last();
        match work.last() {
            LiaGuardStep::Visit(f, d) =>
                lia_guard_finish(rest, values.push(presburger_int_binds_at(d as nat, *f))),
            LiaGuardStep::Join(any) =>
                if values.len() < 2 { None } else {
                    let prefix = values.drop_last().drop_last();
                    let a = values[values.len() as int - 2];
                    let b = values.last();
                    lia_guard_finish(rest, prefix.push(lia_guard_join(any, a, b)))
                },
        }
    }
}

spec fn lia_guard_cost(work: Seq<LiaGuardStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lia_guard_cost(work.drop_last()) + match work.last() {
            LiaGuardStep::Visit(f, _) => 2 * lia_no_ex_z_formula_size(*f),
            LiaGuardStep::Join(_) => 1,
        }
    }
}

proof fn lemma_lia_guard_push(work: Seq<LiaGuardStep>, values: Seq<bool>, step: LiaGuardStep)
    ensures
        lia_guard_cost(work.push(step)) == lia_guard_cost(work) + match step {
            LiaGuardStep::Visit(f, _) => 2 * lia_no_ex_z_formula_size(*f),
            LiaGuardStep::Join(_) => 1,
        },
        match step {
            LiaGuardStep::Visit(f, d) => lia_guard_finish(work.push(step), values)
                == lia_guard_finish(work, values.push(presburger_int_binds_at(d as nat, *f))),
            LiaGuardStep::Join(any) => values.len() >= 2 ==> lia_guard_finish(work.push(step), values)
                == lia_guard_finish(work, values.drop_last().drop_last().push(
                    lia_guard_join(any, values[values.len() as int - 2], values.last()))),
        },
{
    assert(work.push(step).drop_last() =~= work);
}

proof fn lemma_lia_binding_depth_out_of_range(f: IntFormula, depth: nat)
    requires depth > usize::MAX,
    ensures !presburger_int_binds_at(depth, f),
    decreases f,
{
    match f {
        IntFormula::Atom(_) | IntFormula::Tp(_) | IntFormula::Neg(_) => {},
        IntFormula::Rel { args, .. } => {
            assert forall|i: int| 0 <= i < args@.len() implies
                (#[trigger] args@[i]) as nat != depth by {};
        },
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
            lemma_lia_binding_depth_out_of_range(*p, depth);
            lemma_lia_binding_depth_out_of_range(*q, depth);
        },
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
            lemma_lia_binding_depth_out_of_range(*p, depth + 1);
        },
        IntFormula::Prev(_, p) | IntFormula::Once(_, p)
        | IntFormula::Next(_, p) | IntFormula::Eventually(_, p)
        | IntFormula::Since(_, _, p) | IntFormula::Until(_, _, p) => {
            lemma_lia_binding_depth_out_of_range(*p, depth);
        },
    }
}

fn lia_relation_binds_at(args: &[usize], depth: usize) -> (found: bool)
    ensures found == (exists|k: int| 0 <= k < args@.len() && (#[trigger] args@[k]) == depth),
{
    let mut i = 0;
    while i < args.len()
        invariant
            0 <= i <= args@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] args@[k]) != depth,
        decreases args@.len() - i,
    {
        if args[i] == depth {
            assert(args@[i as int] == depth);
            return true;
        }
        i += 1;
    }
    false
}

fn lia_binds_root(f: &IntFormula) -> (bound: bool)
    ensures bound == presburger_int_binds_at(0, *f),
{
    let mut work: Vec<LiaGuardStep> = Vec::new();
    let mut values: Vec<bool> = Vec::new();
    proof {
        lemma_lia_guard_push(work@, values@, LiaGuardStep::Visit(f, 0));
        assert(values@.push(presburger_int_binds_at(0, *f))
            =~= seq![presburger_int_binds_at(0, *f)]);
    }
    work.push(LiaGuardStep::Visit(f, 0));
    while work.len() > 0
        invariant lia_guard_finish(work@, values@) == Some(seq![presburger_int_binds_at(0, *f)]),
        decreases lia_guard_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_values = values@;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_guard_push(rest, values@, step);
        }
        match step {
            LiaGuardStep::Join(any) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                values.push(if any { a || b } else { a && b });
            },
            LiaGuardStep::Visit(_node, depth) if depth > usize::MAX as u128 => {
                proof { lemma_lia_binding_depth_out_of_range(*_node, depth as nat); }
                values.push(false);
            },
            LiaGuardStep::Visit(node, depth) => {
                assert(depth <= usize::MAX);
                match node {
                    IntFormula::Atom(_) | IntFormula::Tp(_) | IntFormula::Neg(_) => values.push(false),
                    IntFormula::Rel { args, .. } => values.push(lia_relation_binds_at(args.as_slice(), depth as usize)),
                    IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
                        let next = LiaGuardStep::Visit(&**p, depth + 1);
                        proof { lemma_lia_guard_push(rest, prior_values, next); }
                        work.push(next);
                    },
                    IntFormula::Prev(_, p) | IntFormula::Once(_, p)
                    | IntFormula::Next(_, p) | IntFormula::Eventually(_, p)
                    | IntFormula::Since(_, _, p) | IntFormula::Until(_, _, p) => {
                        let next = LiaGuardStep::Visit(&**p, depth);
                        proof { lemma_lia_guard_push(rest, prior_values, next); }
                        work.push(next);
                    },
                    IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                        let any = matches!(node, IntFormula::Conj(_, _));
                        let join = LiaGuardStep::Join(any);
                        let left = LiaGuardStep::Visit(&**p, depth);
                        let right = LiaGuardStep::Visit(&**q, depth);
                        proof {
                            let a = presburger_int_binds_at(depth as nat, **p);
                            let b = presburger_int_binds_at(depth as nat, **q);
                            let j = rest.push(join);
                            let r = j.push(right);
                            lemma_lia_guard_push(rest, prior_values.push(a).push(b), join);
                            lemma_lia_guard_push(j, prior_values.push(a), right);
                            lemma_lia_guard_push(r, prior_values, left);
                            assert(prior_values.push(a).push(b).drop_last() =~= prior_values.push(a));
                            assert(prior_values.push(a).drop_last() =~= prior_values);
                            assert(prior_values.push(a).push(b)[prior_values.len() as int] == a);
                        }
                        work.push(join);
                        work.push(right);
                        work.push(left);
                    },
                }
            },
        }
    }
    values.pop().unwrap()
}

#[derive(Copy, Clone)]
enum LiaInputCheck {
    Intervals,
    Moduli,
    GuardedActiveDomain,
}

spec fn lia_input_valid(f: IntFormula, check: LiaInputCheck) -> bool {
    match check {
        LiaInputCheck::Intervals => int_formula_intervals_wf_spec(f),
        LiaInputCheck::Moduli => int_formula_moduli_valid_spec(f),
        LiaInputCheck::GuardedActiveDomain => int_formula_guarded_adom_spec(f),
    }
}

spec fn lia_input_pending(work: Seq<&IntFormula>, check: LiaInputCheck) -> bool {
    forall|i: int| 0 <= i < work.len() ==> #[trigger] lia_input_valid(*work[i], check)
}

proof fn lemma_lia_input_push(work: Seq<&IntFormula>, node: &IntFormula, check: LiaInputCheck)
    ensures
        lia_input_pending(work.push(node), check)
            == (lia_input_pending(work, check) && lia_input_valid(*node, check)),
        lia_no_ex_z_work_size(work.push(node))
            == lia_no_ex_z_work_size(work) + lia_no_ex_z_formula_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    if lia_input_pending(work.push(node), check) {
        assert(lia_input_valid(*work.push(node)[work.len() as int], check));
        assert forall|i: int| 0 <= i < work.len()
            implies #[trigger] lia_input_valid(*work[i], check) by {
            assert(work[i] == work.push(node)[i]);
            assert(lia_input_valid(*work.push(node)[i], check));
        }
    }
}

fn check_lia_input(f: &IntFormula, check: LiaInputCheck) -> (valid: bool)
    ensures valid == lia_input_valid(*f, check),
{
    let mut work: Vec<&IntFormula> = Vec::new();
    proof { lemma_lia_input_push(Seq::empty(), f, check); }
    work.push(f);
    while work.len() > 0
        invariant lia_input_pending(work@, check) == lia_input_valid(*f, check),
        decreases lia_no_ex_z_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_lia_input_push(remaining, node, check);
        }
        match node {
            IntFormula::Atom(IntArithAtom::Congr { modulus, .. }) => {
                if matches!(check, LiaInputCheck::Moduli) && *modulus == 0 {
                    return false;
                }
            },
            IntFormula::Atom(_) | IntFormula::Tp(_) | IntFormula::Rel { .. } => {},
            IntFormula::ExAdom(p) => {
                if matches!(check, LiaInputCheck::GuardedActiveDomain) && !lia_binds_root(p) {
                    return false;
                }
                proof { lemma_lia_input_push(remaining, &**p, check); }
                work.push(&**p);
            },
            IntFormula::Neg(p) | IntFormula::ExZ(p) => {
                proof { lemma_lia_input_push(remaining, &**p, check); }
                work.push(&**p);
            },
            IntFormula::Prev(iv, p) | IntFormula::Once(iv, p)
            | IntFormula::Next(iv, p) | IntFormula::Eventually(iv, p) => {
                if matches!(check, LiaInputCheck::Intervals) && !iv.is_well_formed() {
                    return false;
                }
                proof { lemma_lia_input_push(remaining, &**p, check); }
                work.push(&**p);
            },
            IntFormula::Conj(p, q) | IntFormula::Disj(p, q) => {
                proof {
                    lemma_lia_input_push(remaining, &**q, check);
                    lemma_lia_input_push(remaining.push(&**q), &**p, check);
                }
                work.push(&**q);
                work.push(&**p);
            },
            IntFormula::Since(iv, p, q) | IntFormula::Until(iv, p, q) => {
                if matches!(check, LiaInputCheck::Intervals) && !iv.is_well_formed() {
                    return false;
                }
                proof {
                    lemma_lia_input_push(remaining, &**q, check);
                    lemma_lia_input_push(remaining.push(&**q), &**p, check);
                }
                work.push(&**q);
                work.push(&**p);
            },
        }
    }
    true
}

// The two entry points report binder errors in different orders.
spec fn lia_binder_error(sep_tp: bool, f: IntFormula, timepoint_first: bool)
    -> Option<LiaPhillyRqcError>
{
    let bad_timepoint = !sep_tp && !has_no_bound_ex_z_tp_spec(f);
    let nonlinear = !is_linear_in_ex_z_spec(f);
    if bad_timepoint && (timepoint_first || !nonlinear) {
        Some(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain)
    } else if nonlinear {
        Some(LiaPhillyRqcError::NonLinearExZTarget)
    } else {
        None
    }
}

fn check_lia_collapse_input(sep_tp: bool, f: &IntFormula) -> (error: Option<LiaPhillyRqcError>)
    ensures
        error == if !int_formula_moduli_valid_spec(*f) {
            Some(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))
        } else {
            lia_binder_error(sep_tp, *f, false)
        },
{
    if !check_lia_input(f, LiaInputCheck::Moduli) {
        Some(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))
    } else if !is_linear_in_ex_z(f) {
        Some(LiaPhillyRqcError::NonLinearExZTarget)
    } else if !sep_tp && !has_no_bound_ex_z_tp(f) {
        Some(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain)
    } else {
        None
    }
}

fn check_lia_compile_scope(sep_tp: bool, f: &IntFormula) -> (error: Option<LiaPhillyRqcError>)
    ensures
        error == if !int_formula_guarded_adom_spec(*f) {
            Some(LiaPhillyRqcError::Compile(LiaCompileError::UnguardedAdom))
        } else {
            lia_binder_error(sep_tp, *f, true)
        },
{
    if !check_lia_input(f, LiaInputCheck::GuardedActiveDomain) {
        Some(LiaPhillyRqcError::Compile(LiaCompileError::UnguardedAdom))
    } else if !sep_tp && !has_no_bound_ex_z_tp(f) {
        Some(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain)
    } else if !is_linear_in_ex_z(f) {
        Some(LiaPhillyRqcError::NonLinearExZTarget)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
type LiaHorizonModel = (Option<(int, int)>, Option<(int, int)>);

spec fn lia_horizon_component(have: Option<ExactRat>, want: Option<(int, int)>) -> bool {
    match (have, want) {
        (None, None) => true,
        (Some(h), Some(w)) => h.wf() && rat_wf(w) && rat_eq(h.view_rat(), w),
        _ => false,
    }
}

spec fn lia_horizon_represents(have: crate::formula::HorizonPair, want: LiaHorizonModel) -> bool {
    lia_horizon_component(have.past, want.0) && lia_horizon_component(have.future, want.1)
}

fn lia_checked_span(i: &Interval) -> (out: Option<ExactRat>)
    requires i.wf(),
    ensures lia_horizon_component(out, presburger_upper_span(*i)),
{
    crate::formula::interval_upper_span(i)
}

fn lia_checked_horizon_add(
    a: &Option<ExactRat>, b: &Option<ExactRat>,
    Ghost(x): Ghost<Option<(int, int)>>, Ghost(y): Ghost<Option<(int, int)>>,
) -> (out: Option<ExactRat>)
    requires lia_horizon_component(*a, x), lia_horizon_component(*b, y),
    ensures lia_horizon_component(out, presburger_horizon_add(x, y)),
{
    let out = crate::formula::horizon_add(a, b);
    proof {
        if let (Some(a1), Some(b1), Some(x1), Some(y1), Some(r)) = (a,b,x,y,&out) {
            let aa = a1.view_rat();
            let bb = b1.view_rat();
            assert(rat_wf(rat_add(aa, bb))) by (nonlinear_arith)
                requires aa.1 > 0, bb.1 > 0;
            assert(rat_wf(rat_add(x1, y1))) by (nonlinear_arith)
                requires x1.1 > 0, y1.1 > 0;
            ExactRat::lemma_rat_add_congr(aa, x1, bb, y1);
            ExactRat::lemma_rat_eq_trans(r.view_rat(), rat_add(aa, bb), rat_add(x1, y1));
        }
    }
    out
}

fn lia_checked_horizon_max(
    a: &Option<ExactRat>, b: &Option<ExactRat>,
    Ghost(x): Ghost<Option<(int, int)>>, Ghost(y): Ghost<Option<(int, int)>>,
) -> (out: Option<ExactRat>)
    requires lia_horizon_component(*a, x), lia_horizon_component(*b, y),
    ensures lia_horizon_component(out, presburger_horizon_max(x, y)),
{
    let out = crate::formula::horizon_max(a,b);
    proof {
        if let (Some(a1), Some(b1), Some(x1), Some(y1), Some(r)) = (a,b,x,y,&out) {
            let aa = a1.view_rat();
            let bb = b1.view_rat();
            if rat_le(aa, bb) {
                ExactRat::lemma_rat_le_trans(x1, aa, bb);
                ExactRat::lemma_rat_le_trans(x1, bb, y1);
                ExactRat::lemma_rat_eq_trans(r.view_rat(), bb, y1);
            } else {
                if rat_le(x1, y1) {
                    ExactRat::lemma_rat_le_trans(aa, x1, y1);
                    ExactRat::lemma_rat_le_trans(aa, y1, bb);
                    assert(false);
                }
                ExactRat::lemma_rat_eq_trans(r.view_rat(), aa, x1);
            }
        }
    }
    out
}

enum LiaHorizonStep<'a> {
    Visit(&'a IntFormula),
    Merge,
    Shift(&'a Interval, bool),
}

spec fn lia_horizon_merge(a: LiaHorizonModel, b: LiaHorizonModel) -> LiaHorizonModel {
    (presburger_horizon_max(a.0, b.0), presburger_horizon_max(a.1, b.1))
}

spec fn lia_horizon_shift(a: LiaHorizonModel, i: Interval, past: bool) -> LiaHorizonModel {
    let span = presburger_upper_span(i);
    if past { (presburger_horizon_add(span, a.0), a.1) }
    else { (a.0, presburger_horizon_add(span, a.1)) }
}

spec fn lia_horizon_finish(work: Seq<LiaHorizonStep>, models: Seq<LiaHorizonModel>)
    -> Option<Seq<LiaHorizonModel>>
    decreases work.len(),
{
    if work.len() == 0 { Some(models) }
    else {
        let rest = work.drop_last();
        match work.last() {
            LiaHorizonStep::Visit(f) => lia_horizon_finish(rest, models.push(presburger_horizon(*f))),
            LiaHorizonStep::Merge =>
                if models.len() < 2 { None } else {
                    let prefix = models.drop_last().drop_last();
                    let a = models[models.len() as int - 2];
                    let b = models.last();
                    lia_horizon_finish(rest, prefix.push(lia_horizon_merge(a,b)))
                },
            LiaHorizonStep::Shift(i, past) =>
                if models.len() == 0 { None } else {
                    lia_horizon_finish(rest, models.drop_last().push(lia_horizon_shift(models.last(), *i, past)))
                },
        }
    }
}

spec fn lia_horizon_covers(values: Seq<crate::formula::HorizonPair>, models: Seq<LiaHorizonModel>) -> bool {
    &&& values.len() == models.len()
    &&& forall|k: int| 0 <= k < values.len()
        ==> lia_horizon_represents(#[trigger] values[k], #[trigger] models[k])
}

spec fn lia_horizon_safe_step(step: LiaHorizonStep) -> bool {
    match step {
        LiaHorizonStep::Visit(f) => int_formula_intervals_wf_spec(*f),
        LiaHorizonStep::Merge => true,
        LiaHorizonStep::Shift(i, _) => i.wf(),
    }
}

spec fn lia_horizon_steps_safe(steps: Seq<LiaHorizonStep>) -> bool {
    forall|k: int| 0 <= k < steps.len() ==> #[trigger] lia_horizon_safe_step(steps[k])
}

spec fn lia_horizon_cost(work: Seq<LiaHorizonStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lia_horizon_cost(work.drop_last()) + match work.last() {
            LiaHorizonStep::Visit(f) => 3 * lia_no_ex_z_formula_size(*f),
            _ => 1,
        }
    }
}

proof fn lemma_lia_horizon_push(work: Seq<LiaHorizonStep>, values: Seq<LiaHorizonModel>, step: LiaHorizonStep)
    ensures
        lia_horizon_cost(work.push(step)) == lia_horizon_cost(work) + match step {
            LiaHorizonStep::Visit(f) => 3 * lia_no_ex_z_formula_size(*f),
            _ => 1,
        },
        lia_horizon_steps_safe(work.push(step)) == (lia_horizon_steps_safe(work) && lia_horizon_safe_step(step)),
        match step {
            LiaHorizonStep::Visit(f) => lia_horizon_finish(work.push(step), values)
                == lia_horizon_finish(work, values.push(presburger_horizon(*f))),
            LiaHorizonStep::Merge => values.len() >= 2 ==> lia_horizon_finish(work.push(step), values)
                == lia_horizon_finish(work, values.drop_last().drop_last().push(
                    lia_horizon_merge(values[values.len() as int - 2], values.last()))),
            LiaHorizonStep::Shift(i, past) => values.len() > 0 ==> lia_horizon_finish(work.push(step), values)
                == lia_horizon_finish(work, values.drop_last().push(lia_horizon_shift(values.last(), *i, past))),
        },
{
    assert(work.push(step).drop_last() =~= work);
    if lia_horizon_steps_safe(work.push(step)) {
        assert(lia_horizon_safe_step(work.push(step)[work.len() as int]));
        assert forall|k: int| 0 <= k < work.len() implies #[trigger] lia_horizon_safe_step(work[k]) by {
            assert(work[k] == work.push(step)[k]);
            assert(lia_horizon_safe_step(work.push(step)[k]));
        }
    }
}

proof fn lemma_lia_horizon_covers_push(values: Seq<crate::formula::HorizonPair>,
    models: Seq<LiaHorizonModel>, a: crate::formula::HorizonPair, b: LiaHorizonModel)
    ensures lia_horizon_covers(values.push(a), models.push(b))
        == (lia_horizon_covers(values, models) && lia_horizon_represents(a,b)),
{
    if lia_horizon_covers(values.push(a), models.push(b)) {
        assert(lia_horizon_represents(values.push(a)[values.len() as int], models.push(b)[models.len() as int]));
        assert forall|k: int| 0 <= k < values.len() implies
            lia_horizon_represents(#[trigger] values[k], #[trigger] models[k]) by {
            assert(lia_horizon_represents(values.push(a)[k], models.push(b)[k]));
        }
    }
}

fn lia_checked_horizon(f: &IntFormula) -> (out: crate::formula::HorizonPair)
    requires int_formula_intervals_wf_spec(*f),
    ensures lia_horizon_represents(out, presburger_horizon(*f)),
{
    use crate::formula::HorizonPair;
    let mut work: Vec<LiaHorizonStep> = Vec::new();
    let mut values: Vec<HorizonPair> = Vec::new();
    let ghost mut models: Seq<LiaHorizonModel> = Seq::empty();
    proof {
        lemma_lia_horizon_push(work@, models, LiaHorizonStep::Visit(f));
        assert(models.push(presburger_horizon(*f)) =~= seq![presburger_horizon(*f)]);
    }
    work.push(LiaHorizonStep::Visit(f));
    while work.len() > 0
        invariant
            lia_horizon_finish(work@, models) == Some(seq![presburger_horizon(*f)]),
            lia_horizon_covers(values@, models),
            lia_horizon_steps_safe(work@),
        decreases lia_horizon_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_values = values@;
        let ghost prior_models = models;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_horizon_push(rest, models, step);
        }
        match step {
            LiaHorizonStep::Merge => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                let ghost x = models[models.len() as int - 2];
                let ghost y = models.last();
                assert(lia_horizon_represents(a,x) && lia_horizon_represents(b,y));
                let merged = HorizonPair {
                    past: lia_checked_horizon_max(&a.past, &b.past, Ghost(x.0), Ghost(y.0)),
                    future: lia_checked_horizon_max(&a.future, &b.future, Ghost(x.1), Ghost(y.1)),
                };
                proof {
                    models = prior_models.drop_last().drop_last();
                    assert forall|k: int| 0 <= k < values@.len() implies
                        lia_horizon_represents(#[trigger] values@[k], #[trigger] models[k]) by {
                        assert(values@[k] == prior_values[k] && models[k] == prior_models[k]);
                    }
                    lemma_lia_horizon_covers_push(values@, models, merged, lia_horizon_merge(x,y));
                    models = models.push(lia_horizon_merge(x,y));
                }
                values.push(merged);
            },
            LiaHorizonStep::Shift(iv, past) => {
                let a = values.pop().unwrap();
                let ghost x = models.last();
                assert(lia_horizon_represents(a,x));
                let span = lia_checked_span(iv);
                let ghost m = presburger_upper_span(*iv);
                let shifted = if past {
                    HorizonPair { past: lia_checked_horizon_add(&span,&a.past,Ghost(m),Ghost(x.0)), future: a.future }
                } else {
                    HorizonPair { past: a.past, future: lia_checked_horizon_add(&span,&a.future,Ghost(m),Ghost(x.1)) }
                };
                proof {
                    models = prior_models.drop_last();
                    assert forall|k: int| 0 <= k < values@.len() implies
                        lia_horizon_represents(#[trigger] values@[k], #[trigger] models[k]) by {
                        assert(values@[k] == prior_values[k] && models[k] == prior_models[k]);
                    }
                    lemma_lia_horizon_covers_push(values@, models, shifted, lia_horizon_shift(x,*iv,past));
                    models = models.push(lia_horizon_shift(x,*iv,past));
                }
                values.push(shifted);
            },
            LiaHorizonStep::Visit(node) => {
                match node {
                    IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        let both = HorizonPair { past: Some(ExactRat::zero()), future: Some(ExactRat::zero()) };
                        proof {
                            lemma_lia_horizon_covers_push(values@, models, both, presburger_horizon(*node));
                            models = models.push(presburger_horizon(*node));
                        }
                        values.push(both);
                    },
                    IntFormula::Neg(p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                        let visit = LiaHorizonStep::Visit(&**p);
                        proof { lemma_lia_horizon_push(rest, models, visit); }
                        work.push(visit);
                    },
                    IntFormula::Prev(iv,p) | IntFormula::Once(iv,p)
                    | IntFormula::Next(iv,p) | IntFormula::Eventually(iv,p) => {
                        let past = matches!(node, IntFormula::Prev(_,_) | IntFormula::Once(_,_));
                        let shift = LiaHorizonStep::Shift(iv,past);
                        let visit = LiaHorizonStep::Visit(&**p);
                        proof {
                            let child = presburger_horizon(**p);
                            lemma_lia_horizon_push(rest, models.push(child), shift);
                            lemma_lia_horizon_push(rest.push(shift), models, visit);
                            assert(presburger_horizon(*node) == lia_horizon_shift(child,*iv,past));
                            assert(models.push(child).drop_last() =~= models);
                        }
                        work.push(shift);
                        work.push(visit);
                    },
                    IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                    | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                        let merge = LiaHorizonStep::Merge;
                        let left = LiaHorizonStep::Visit(&**p);
                        let right = LiaHorizonStep::Visit(&**q);
                        let ghost x = presburger_horizon(**p);
                        let ghost y = presburger_horizon(**q);
                        let ghost joined = lia_horizon_merge(x,y);
                        let ghost mut prefix = rest;
                        if let IntFormula::Since(iv,_,_) | IntFormula::Until(iv,_,_) = node {
                            let shift = LiaHorizonStep::Shift(iv,matches!(node,IntFormula::Since(_,_,_)));
                            proof {
                                lemma_lia_horizon_push(rest, models.push(joined),shift);
                                assert(models.push(joined).drop_last() =~= models);
                                prefix = rest.push(shift);
                            }
                            work.push(shift);
                        }
                        proof {
                            let m = prefix.push(merge);
                            lemma_lia_horizon_push(prefix, models.push(x).push(y), merge);
                            lemma_lia_horizon_push(m, models.push(x), right);
                            lemma_lia_horizon_push(m.push(right), models, left);
                            assert(models.push(x).push(y).drop_last() =~= models.push(x));
                            assert(models.push(x).drop_last() =~= models);
                            assert(models.push(x).push(y)[models.len() as int] == x);
                            assert(lia_horizon_finish(prefix, models.push(joined)) ==
                                lia_horizon_finish(rest, models.push(presburger_horizon(*node))));
                        }
                        work.push(merge);
                        work.push(right);
                        work.push(left);
                    },
                }
            },
        }
    }
    assert(values@.len() == 1 && lia_horizon_represents(values@[0], presburger_horizon(*f)));
    values.pop().unwrap()
}

/// Bottom-up Philly active-domain RQC collapse for LIA.
#[verifier::spinoff_prover] /* Lean: CRV::rqcCollapseLiaPhillyWith,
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
    if let Some(error) = check_lia_collapse_input(sep_tp, f) {
        return Err(error);
    }
    assert(lia_collapse_source_valid(sep_tp, *f, Seq::empty()));
    let out = lia_collapse_postorder(sep_tp, f)?;
    proof {
        assert(presburger_formula_env_len(0, out) <= presburger_formula_env_len(0, *f));
        assert forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
            int_trace_wf_spec(t)
                && (i as nat) < int_trace_len_spec(t)
                && env.len() >= int_formula_min_env_spec(*f)
                && (sep_tp ==> int_times_in_data_domain_spec(t))
            implies #[trigger] eval_lia_spec(out, t, i, env) == eval_lia_spec(*f, t, i, env) by {
            let e = env.map_values(|x: ExactInt| x.view_int());
            let h = t.ts_spec().len() as int;
            assert(presburger_eval_formula(out, t, i as int, 0, h, e)
                == presburger_eval_formula(*f, t, i as int, 0, h, e));
        }
    }
    Ok(out)
}

// Check preserving the compiler's error precedence before any rewriting.
fn check_lia_compile_input(sep_tp: bool, f: &IntFormula)
    -> (res: Result<(ExactRat, ExactRat), LiaPhillyRqcError>)
    ensures
        if !int_formula_intervals_wf_spec(*f) {
            res == Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval))
        } else if !int_formula_moduli_valid_spec(*f) {
            res == Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))
        } else {
            match int_formula_horizon_spec(*f) {
                (Some(past), Some(future)) =>
                    !(rat_wf(past) && rat_wf(future)
                        && rat_le(rat_zero(), past) && rat_le(rat_zero(), future))
                    ==> res == Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval)),
                _ => res == Err(LiaPhillyRqcError::Compile(LiaCompileError::UnboundedHorizon)),
            }
        },
        match res {
            Ok((past, future)) => {
                &&& lia_horizon_component(Some(past), int_formula_horizon_spec(*f).0)
                &&& lia_horizon_component(Some(future), int_formula_horizon_spec(*f).1)
                &&& rat_le(rat_zero(), past.view_rat())
                &&& rat_le(rat_zero(), future.view_rat())
                &&& int_formula_intervals_wf_spec(*f)
                &&& int_formula_moduli_valid_spec(*f)
                &&& int_formula_guarded_adom_spec(*f)
                &&& is_linear_in_ex_z_spec(*f)
                &&& !sep_tp ==> has_no_bound_ex_z_tp_spec(*f)
            },
            Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain) =>
                !sep_tp && !has_no_bound_ex_z_tp_spec(*f),
            Err(LiaPhillyRqcError::NonLinearExZTarget) => !is_linear_in_ex_z_spec(*f),
            Err(_) => true,
        },
{
    if !check_lia_input(f, LiaInputCheck::Intervals) {
        return Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval));
    }
    if !check_lia_input(f, LiaInputCheck::Moduli) {
        return Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus));
    }
    let crate::formula::HorizonPair {
        past: Some(past), future: Some(future),
    } = lia_checked_horizon(f) else {
        return Err(LiaPhillyRqcError::Compile(LiaCompileError::UnboundedHorizon));
    };
    let zero = ExactRat::zero();
    if !exact_rat_is_wf(&past)
        || !exact_rat_is_wf(&future)
        || past.lt_rat(&zero)
        || future.lt_rat(&zero)
    {
        return Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval));
    }
    proof {
        let x = past.view_rat();
        let y = future.view_rat();
        let model = int_formula_horizon_spec(*f);
        let x_model = model.0.unwrap();
        let y_model = model.1.unwrap();
        assert(rat_le(rat_zero(),x));
        assert(rat_le(rat_zero(),y));
        ExactRat::lemma_rat_le_trans(rat_zero(),x,x_model);
        ExactRat::lemma_rat_le_trans(rat_zero(),y,y_model);
    }
    if let Some(error) = check_lia_compile_scope(sep_tp, f) {
        return Err(error);
    }

    Ok((past, future))
}

enum LiaSourceEnvStep<'a> {
    Formula(&'a IntFormula, u128),
    Poly(&'a IntPoly, u128),
}

spec fn lia_source_env_need(step: LiaSourceEnvStep) -> nat {
    match step {
        LiaSourceEnvStep::Formula(f, depth) => presburger_formula_env_len(depth as nat, *f),
        LiaSourceEnvStep::Poly(p, depth) => presburger_poly_env_len(depth as nat, *p),
    }
}

spec fn lia_source_env_pending(work: Seq<LiaSourceEnvStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { presburger_env_max(lia_source_env_pending(work.drop_last()), lia_source_env_need(work.last())) }
}

spec fn lia_source_poly_size(p: IntPoly) -> nat
    decreases p,
{
    match p {
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) =>
            1 + lia_source_poly_size(*l) + lia_source_poly_size(*r),
        _ => 1,
    }
}

spec fn lia_source_formula_size(f: IntFormula) -> nat
    decreases f,
{
    match f {
        IntFormula::Atom(IntArithAtom::Cmp { lhs, rhs, .. }) =>
            1 + lia_source_poly_size(lhs) + lia_source_poly_size(rhs),
        IntFormula::Atom(IntArithAtom::Congr { expr, .. }) => 1 + lia_source_poly_size(expr),
        IntFormula::Neg(p) | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
        | IntFormula::Once(_, p) | IntFormula::Eventually(_, p)
        | IntFormula::ExZ(p) | IntFormula::ExAdom(p) => 1 + lia_source_formula_size(*p),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
        | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            1 + lia_source_formula_size(*p) + lia_source_formula_size(*q),
        _ => 1,
    }
}

spec fn lia_source_env_size(step: LiaSourceEnvStep) -> nat {
    match step {
        LiaSourceEnvStep::Formula(f, _) => lia_source_formula_size(*f),
        LiaSourceEnvStep::Poly(p, _) => lia_source_poly_size(*p),
    }
}

spec fn lia_source_env_cost(work: Seq<LiaSourceEnvStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_source_env_cost(work.drop_last()) + lia_source_env_size(work.last()) }
}

fn lia_source_env_push<'a>(work: &mut Vec<LiaSourceEnvStep<'a>>, step: LiaSourceEnvStep<'a>)
    ensures
        final(work)@ == old(work)@.push(step),
        lia_source_env_pending(final(work)@) ==
            presburger_env_max(lia_source_env_pending(old(work)@), lia_source_env_need(step)),
        lia_source_env_cost(final(work)@) ==
            lia_source_env_cost(old(work)@) + lia_source_env_size(step),
{
    work.push(step);
    assert(final(work)@.drop_last() =~= old(work)@);
}

proof fn lemma_source_poly_closed(p: IntPoly, depth: nat)
    requires depth > usize::MAX,
    ensures presburger_poly_env_len(depth, p) == 0,
    decreases p,
{
    match p {
        IntPoly::Add(p,q) | IntPoly::Sub(p,q) | IntPoly::Mul(p,q) => {
            lemma_source_poly_closed(*p, depth);
            lemma_source_poly_closed(*q, depth);
        },
        _ => {},
    }
}

proof fn lemma_source_args_closed(args: Seq<usize>, depth: nat)
    requires depth > usize::MAX,
    ensures args.fold_left(0nat,
        |acc:nat, v:usize| presburger_env_max(acc, presburger_var_req(depth, v as nat))) == 0,
    decreases args.len(),
{
    if args.len() > 0 {
        lemma_source_args_closed(args.drop_last(), depth);
        assert(args.drop_last().push(args.last()) =~= args);
    }
}

proof fn lemma_source_formula_closed(f: IntFormula, depth: nat)
    requires depth > usize::MAX,
    ensures presburger_formula_env_len(depth, f) == 0,
    decreases f,
{
    match f {
        IntFormula::Atom(IntArithAtom::Cmp { lhs,rhs,.. }) => {
            lemma_source_poly_closed(lhs,depth);
            lemma_source_poly_closed(rhs,depth);
        },
        IntFormula::Atom(IntArithAtom::Congr { expr,.. }) => {
            lemma_source_poly_closed(expr,depth);
        },
        IntFormula::Rel { args,.. } => lemma_source_args_closed(args@,depth),
        IntFormula::Tp(_) => {},
        IntFormula::Neg(p) | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
        | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) => {
            lemma_source_formula_closed(*p,depth);
        },
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
            lemma_source_formula_closed(*p,depth+1);
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
        | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_source_formula_closed(*p,depth);
            lemma_source_formula_closed(*q,depth);
        },
    }
}

fn lia_source_var_requirement(var: usize, depth: u128) -> (need: usize)
    ensures need == presburger_var_req(depth as nat, var as nat),
{
    crate::formula::var_req_at_depth(var, depth)
}

fn lia_source_args_requirement(args: &[usize], depth: u128) -> (need: usize)
    ensures need == args@.fold_left(0nat,
        |acc:nat, v:usize| presburger_env_max(acc, presburger_var_req(depth as nat, v as nat))),
{
    let ghost f = |acc:nat, v:usize| presburger_env_max(acc, presburger_var_req(depth as nat, v as nat));
    let mut need = 0;
    let mut i = 0;
    while i < args.len()
        invariant i <= args@.len(), need == args@.take(i as int).fold_left(0nat,f),
            f == (|acc:nat, v:usize| presburger_env_max(acc, presburger_var_req(depth as nat, v as nat))),
        decreases args.len()-i,
    {
        let ghost prior = need as nat;
        let here = lia_source_var_requirement(args[i], depth);
        need = need.max(here);
        proof {
            reveal_with_fuel(Seq::fold_left, 2);
            let prefix = args@.take(i as int + 1);
            let shorter = args@.take(i as int);
            assert(prefix.drop_last() =~= shorter);
            assert(prefix.last() == args@[i as int]);
            assert(prefix.fold_left(0nat, f) == f(shorter.fold_left(0nat, f), args@[i as int]));
            assert(here == presburger_var_req(depth as nat, args@[i as int] as nat));
            assert(need as nat == presburger_env_max(prior, here as nat));
            assert(prior == shorter.fold_left(0nat,f));
            assert(f(prior, args@[i as int]) == need);
            assert(need == args@.take((i + 1) as int).fold_left(0nat,f));
        }
        i += 1;
    }
    assert(args@.take(i as int) =~= args@);
    need
}

fn lia_source_env_requirement(f: &IntFormula) -> (need: usize)
    ensures need == int_formula_min_env_spec(*f),
{
    use LiaSourceEnvStep::{Formula, Poly};
    let mut work = Vec::new();
    let mut need = 0usize;
    lia_source_env_push(&mut work, Formula(f,0));
    while work.len() > 0
        invariant presburger_env_max(need as nat, lia_source_env_pending(work@)) == int_formula_min_env_spec(*f),
        decreases lia_source_env_cost(work@),
    {
        let ghost prior = work@;
        let step = work.pop().unwrap();
        assert(prior.drop_last() =~= work@);
        match step {
            Formula(_node,depth) if depth > usize::MAX as u128 =>
                proof { lemma_source_formula_closed(*_node,depth as nat); },
            Formula(node,depth) => match node {
                IntFormula::Atom(IntArithAtom::Cmp { lhs,rhs,.. }) => {
                    lia_source_env_push(&mut work, Poly(rhs,depth));
                    lia_source_env_push(&mut work, Poly(lhs,depth));
                },
                IntFormula::Atom(IntArithAtom::Congr { expr,.. }) =>
                    lia_source_env_push(&mut work, Poly(expr,depth)),
                IntFormula::Rel { args,.. } =>
                    need = need.max(lia_source_args_requirement(args.as_slice(),depth)),
                IntFormula::Tp(v) => need = need.max(lia_source_var_requirement(*v,depth)),
                IntFormula::Neg(p) | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
                | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) =>
                    lia_source_env_push(&mut work, Formula(&**p,depth)),
                IntFormula::ExZ(p) | IntFormula::ExAdom(p) =>
                    lia_source_env_push(&mut work, Formula(&**p,depth+1)),
                IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                    lia_source_env_push(&mut work, Formula(&**q,depth));
                    lia_source_env_push(&mut work, Formula(&**p,depth));
                },
            },
            Poly(node,depth) => match node {
                IntPoly::Const(_) => {},
                IntPoly::Var(v) => need = need.max(lia_source_var_requirement(*v,depth)),
                IntPoly::Add(p,q) | IntPoly::Sub(p,q) | IntPoly::Mul(p,q) => {
                    lia_source_env_push(&mut work, Poly(&**q,depth));
                    lia_source_env_push(&mut work, Poly(&**p,depth));
                },
            },
        }
    }
    need
}

fn finish_lia_philly_plan(
    sep_tp: bool,
    source: &IntFormula,
    body: LiaQueryPlan,
    past: ExactRat,
    future: ExactRat,
) -> (res: Result<LiaPhillyCollapsedPlan, LiaPhillyRqcError>)
    ensures
        match res {
            Ok(plan) => plan.wf()
                && plan.body_spec() == LiaExecutableQuery::Affine(body)
                && plan.past_spec() == past
                && plan.future_spec() == future
                && plan.sep_tp_spec() == sep_tp
                && plan.requires_times_in_data_domain_spec() == sep_tp
                && plan.min_env_len_spec() as nat == int_formula_min_env_spec(*source),
            Err(error) => error == LiaPhillyRqcError::InvalidPlan,
        },
{
    let body = LiaExecutableQuery::Affine(body);
    if !matches_no_project(&body) {
        return Err(LiaPhillyRqcError::InvalidPlan);
    }
    let out = LiaPhillyCollapsedPlan {
        plan: build_lia_ctra(body, past, future),
        sep_tp,
        requires_times_in_data_domain: sep_tp,
        min_env_len: lia_source_env_requirement(source),
    };
    if !lia_philly_plan_is_wf(&out) {
        return Err(LiaPhillyRqcError::InvalidPlan);
    }
    Ok(out)
}

/// Trace-independent Presburger Philly RQC and CTRA compilation.
///
/// With `sep_tp` enabled, `CRV::LiaEventTimesInSnapshot` preserves timepoint membership
/// in the anchor window.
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
    let (past, future) = match check_lia_compile_input(sep_tp, f) {
        Ok(bounds) => bounds,
        Err(error) => return Err(error),
    };
    let collapsed = match rqc_collapse_lia_philly(sep_tp, f) {
        Ok(formula) => formula,
        Err(error) => return Err(error),
    };
    let body = match lia_compile_body(&collapsed) {
        Ok(query) => query,
        Err(error) => return Err(error),
    };
    let plan = match finish_lia_philly_plan(sep_tp, f, body, past, future) {
        Ok(plan) => plan,
        Err(error) => return Err(error),
    };
    proof {
        lemma_lia_philly_plan_sound(*f, collapsed, sep_tp, body, plan);
    }
    Ok(plan)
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

spec fn lia_no_project_pending(work: Seq<&LiaQueryPlan>) -> bool {
    forall|i: int| 0 <= i < work.len() ==>
        #[trigger] lia_query_project_free(presburger_query_project_view(*work[i]))
}

spec fn lia_no_project_cost(work: Seq<&LiaQueryPlan>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_no_project_cost(work.drop_last()) + lia_philly_query_cost(*work.last()) }
}

proof fn lemma_lia_no_project_push(work: Seq<&LiaQueryPlan>, p: &LiaQueryPlan)
    ensures
        lia_no_project_cost(work.push(p)) == lia_no_project_cost(work) + lia_philly_query_cost(*p),
        lia_no_project_pending(work.push(p)) ==
            (lia_no_project_pending(work) && lia_query_project_free(presburger_query_project_view(*p))),
{
    let next = work.push(p);
    assert(next.drop_last() =~= work);
    if lia_no_project_pending(next) {
        assert(lia_query_project_free(presburger_query_project_view(*next[work.len() as int])));
        assert forall|i: int| 0 <= i < work.len() implies
            #[trigger] lia_query_project_free(presburger_query_project_view(*work[i])) by {
            assert(work[i] == next[i]);
            assert(lia_query_project_free(presburger_query_project_view(*next[i])));
        }
    }
}

fn matches_no_project(query: &LiaExecutableQuery) -> (matches: bool)
    ensures matches == lia_query_no_project_spec(*query),
{
    let LiaExecutableQuery::Affine(root) = query else {
        return false;
    };
    let mut pending: Vec<&LiaQueryPlan> = Vec::new();
    proof { lemma_lia_no_project_push(pending@, root); }
    pending.push(root);
    while pending.len() > 0
        invariant lia_no_project_pending(pending@) == lia_query_no_project_spec(*query),
        decreases lia_no_project_cost(pending@),
    {
        let ghost prior = pending@;
        let node = pending.pop().unwrap();
        let ghost rest = pending@;
        proof {
            assert(prior =~= rest.push(node));
            lemma_lia_no_project_push(rest, node);
        }
        match node {
            LiaQueryPlan::Project(_) => return false,
            LiaQueryPlan::Atom(_) | LiaQueryPlan::Rel { .. } | LiaQueryPlan::Tp(_) => {}
            LiaQueryPlan::Neg(p)
            | LiaQueryPlan::Adom(p)
            | LiaQueryPlan::Prev(_, p)
            | LiaQueryPlan::Once(_, p)
            | LiaQueryPlan::Next(_, p)
            | LiaQueryPlan::Eventually(_, p) => {
                proof { lemma_lia_no_project_push(rest, &**p); }
                pending.push(&**p);
            },
            LiaQueryPlan::Conj(p, q)
            | LiaQueryPlan::Disj(p, q)
            | LiaQueryPlan::Since(_, p, q)
            | LiaQueryPlan::Until(_, p, q) => {
                proof {
                    lemma_lia_no_project_push(rest, &**q);
                    lemma_lia_no_project_push(rest.push(&**q), &**p);
                }
                pending.push(&**q);
                pending.push(&**p);
            }
        }
    }
    true
}

enum Children<T> {
    Leaf,
    Unary(T),
    Binary(T, T),
}

fn lia_clone_interval(source: &Interval) -> (out: Interval)
    ensures out == *source,
{
    let right = match &source.right {
        RightBound::Infinite => RightBound::Infinite,
        RightBound::Finite(u) => RightBound::Finite(u.clone_rat()),
    };
    Interval {
        left: source.left.clone_rat(),
        right,
        left_open: source.left_open,
        right_open: source.right_open,
    }
}

fn lia_compile_relation_args(args: &[usize]) -> (out: Vec<ConstIntAffineExpr>)
    ensures out@ == args@.map_values(|v: usize| ConstIntAffineExpr::Var(v)),
{
    let mut out = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len()
        invariant
            i <= args@.len(),
            out@ == args@.take(i as int).map_values(|v: usize| ConstIntAffineExpr::Var(v)),
        decreases args.len() - i,
    {
        out.push(ConstIntAffineExpr::Var(args[i]));
        assert(out@ =~= args@.take(i as int + 1).map_values(|v: usize| ConstIntAffineExpr::Var(v)));
        i += 1;
    }
    assert(args@.take(i as int) =~= args@);
    out
}

spec fn lia_compile_nonarithmetic_node_spec(node: IntFormula, children: Children<LiaQueryPlan>,
    res: Result<LiaQueryPlan, LiaPhillyRqcError>) -> bool
{
    use Children::*;
    use LiaQueryPlan as Plan;
    match (node, children) {
        (IntFormula::Rel { rel, args }, Leaf) => match res {
            Ok(Plan::Rel { rel: other, args: terms }) =>
                rel == other && terms@ == args@.map_values(|v: usize| ConstIntAffineExpr::Var(v)),
            _ => false,
        },
        (IntFormula::Tp(v), Leaf) => res == Ok(Plan::Tp(v)),
        (IntFormula::Neg(_), Unary(p)) => res == Ok(Plan::Neg(Box::new(p))),
        (IntFormula::ExAdom(_), Unary(p)) => res == Ok(Plan::Adom(Box::new(p))),
        (IntFormula::ExZ(_), Unary(_)) => res == Err(LiaPhillyRqcError::InvalidPlan),
        (IntFormula::Prev(i, _), Unary(p)) => res == Ok(Plan::Prev(i, Box::new(p))),
        (IntFormula::Once(i, _), Unary(p)) => res == Ok(Plan::Once(i, Box::new(p))),
        (IntFormula::Next(i, _), Unary(p)) => res == Ok(Plan::Next(i, Box::new(p))),
        (IntFormula::Eventually(i, _), Unary(p)) => res == Ok(Plan::Eventually(i, Box::new(p))),
        (IntFormula::Conj(_, _), Binary(p, q)) => res == Ok(Plan::Conj(Box::new(p), Box::new(q))),
        (IntFormula::Disj(_, _), Binary(p, q)) => res == Ok(Plan::Disj(Box::new(p), Box::new(q))),
        (IntFormula::Since(i, _, _), Binary(p, q)) => {
            res == Ok(Plan::Since(i, Box::new(p), Box::new(q)))
        }
        (IntFormula::Until(i, _, _), Binary(p, q)) => {
            res == Ok(Plan::Until(i, Box::new(p), Box::new(q)))
        }
        _ => res == Err(LiaPhillyRqcError::InvalidPlan),
    }
}

fn compile_nonarithmetic_node(
    node: &IntFormula,
    children: Children<LiaQueryPlan>,
) -> (res: Result<LiaQueryPlan, LiaPhillyRqcError>)
    ensures lia_compile_nonarithmetic_node_spec(*node, children, res),
{
    use Children::*;
    use LiaQueryPlan as Plan;
    Ok(match (node, children) {
        (IntFormula::Rel { rel, args }, Leaf) => Plan::Rel {
            rel: rel.clone(),
            args: lia_compile_relation_args(args.as_slice()),
        },
        (IntFormula::Tp(v), Leaf) => Plan::Tp(*v),
        (IntFormula::Neg(_), Unary(p)) => Plan::Neg(Box::new(p)),
        (IntFormula::ExAdom(_), Unary(p)) => Plan::Adom(Box::new(p)),
        (IntFormula::ExZ(_), Unary(_)) => return Err(LiaPhillyRqcError::InvalidPlan),
        (IntFormula::Prev(i, _), Unary(p)) => Plan::Prev(lia_clone_interval(i), Box::new(p)),
        (IntFormula::Once(i, _), Unary(p)) => Plan::Once(lia_clone_interval(i), Box::new(p)),
        (IntFormula::Next(i, _), Unary(p)) => Plan::Next(lia_clone_interval(i), Box::new(p)),
        (IntFormula::Eventually(i, _), Unary(p)) => Plan::Eventually(lia_clone_interval(i), Box::new(p)),
        (IntFormula::Conj(_, _), Binary(p, q)) => Plan::Conj(Box::new(p), Box::new(q)),
        (IntFormula::Disj(_, _), Binary(p, q)) => Plan::Disj(Box::new(p), Box::new(q)),
        (IntFormula::Since(i, _, _), Binary(p, q)) => {
            Plan::Since(lia_clone_interval(i), Box::new(p), Box::new(q))
        }
        (IntFormula::Until(i, _, _), Binary(p, q)) => {
            Plan::Until(lia_clone_interval(i), Box::new(p), Box::new(q))
        }
        _ => return Err(LiaPhillyRqcError::InvalidPlan),
    })
}

#[derive(Clone, Copy)]
enum PolyOp {
    Add,
    Sub,
    Mul,
}

impl PolyOp {
    spec fn poly_op_spec(self, a: IntPoly, b: IntPoly) -> IntPoly {
        let l = Box::new(a);
        let r = Box::new(b);
        match self {
            Self::Add => IntPoly::Add(l,r),
            Self::Sub => IntPoly::Sub(l,r),
            Self::Mul => IntPoly::Mul(l,r),
        }
    }

    spec fn int_op_spec(self, a: int, b: int) -> int {
        match self {
            Self::Add => a + b,
            Self::Sub => a - b,
            Self::Mul => a * b,
        }
    }

    fn apply(self, a: IntPoly, b: IntPoly) -> (out: IntPoly)
        ensures out == self.poly_op_spec(a,b),
    {
        let a = Box::new(a);
        let b = Box::new(b);
        match self {
            Self::Add => IntPoly::Add(a, b),
            Self::Sub => IntPoly::Sub(a, b),
            Self::Mul => IntPoly::Mul(a, b),
        }
    }

    fn exact(self, a: &ExactInt, b: &ExactInt) -> (out: ExactInt)
        ensures out.view_int() == self.int_op_spec(a.view_int(), b.view_int()),
    {
        match self {
            Self::Add => a.add(b),
            Self::Sub => a.sub(b),
            Self::Mul => a.mul(b),
        }
    }
}

fn int_const(n: i128) -> (out: IntPoly)
    ensures match out { IntPoly::Const(c) => c.view_int() == n as int, _ => false },
{
    IntPoly::Const(ExactInt::from_i128(n))
}

fn int_cmp(op: CmpOp, lhs: IntPoly, rhs: IntPoly) -> (out: IntFormula)
    ensures out == IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }),
{
    IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs })
}

fn int_congr(expr: IntPoly, modulus: usize, rem: ExactInt) -> (out: IntFormula)
    ensures out == IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem }),
{
    IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem })
}

fn adom_equality(target: usize, body: IntFormula) -> (out: IntFormula)
    ensures out == IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq, lhs: IntPoly::Var(0), rhs: IntPoly::Var(target),
        })),
        Box::new(body),
    ))),
{
    let eq = int_cmp(CmpOp::Eq, IntPoly::Var(0), IntPoly::Var(target));
    IntFormula::ExAdom(Box::new(IntFormula::Conj(Box::new(eq), Box::new(body))))
}

struct LiaAffinePartial {
    expr: ConstIntAffineExpr,
    constant: Option<ExactInt>,
}

spec fn lia_affine_constant(partial: LiaAffinePartial) -> bool {
    match partial.constant {
        None => true,
        Some(c) => forall|env: Seq<int>| #[trigger] presburger_eval_affine(partial.expr,env) == c.view_int(),
    }
}

spec fn lia_affine_matches(p: IntPoly, partial: LiaAffinePartial) -> bool {
    forall|env: Seq<int>| #[trigger] presburger_eval_affine(partial.expr,env) == presburger_eval_poly(p,env)
}

fn lia_lift_literal(n: &ExactInt) -> (out: LiaAffinePartial)
    ensures
        lia_affine_matches(IntPoly::Const(*n), out),
        lia_affine_constant(out),
{
    let expr = ConstIntAffineExpr::Const(n.clone_int());
    let partial = LiaAffinePartial { expr, constant: Some(n.clone_int()) };
    assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(partial.expr,env) == n.view_int() by {};
    partial
}

fn lia_lift_variable(v: usize) -> (out: LiaAffinePartial)
    ensures
        lia_affine_matches(IntPoly::Var(v), out),
        lia_affine_constant(out),
{
    let expr = ConstIntAffineExpr::Var(v);
    assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(expr,env)
        == presburger_eval_poly(IntPoly::Var(v),env) by {};
    LiaAffinePartial { expr, constant: None }
}

#[verifier::spinoff_prover]
fn lia_join_affine(
    op: PolyOp,
    a: LiaAffinePartial, b: LiaAffinePartial,
    Ghost(p): Ghost<IntPoly>, Ghost(q): Ghost<IntPoly>,
) -> (out: Option<LiaAffinePartial>)
    requires
        lia_affine_matches(p,a), lia_affine_matches(q,b), lia_affine_constant(a), lia_affine_constant(b),
    ensures out.is_some() ==> lia_affine_constant(out.unwrap()) && lia_affine_matches(op.poly_op_spec(p,q),out.unwrap()),
{
    // Preserve failure on variable-by-variable multiplication, even when
    // this expression is later multiplied by zero.
    let constant = match (&a.constant,&b.constant) {
        (Some(c),Some(d)) => Some(op.exact(c,d)),
        _ => None,
    };
    let expr = match op {
        PolyOp::Add => ConstIntAffineExpr::Add(Box::new(a.expr),Box::new(b.expr)),
        PolyOp::Sub => ConstIntAffineExpr::Sub(Box::new(a.expr),Box::new(b.expr)),
        PolyOp::Mul => {
            if let Some(c) = &a.constant {
                ConstIntAffineExpr::Smul(c.clone_int(),Box::new(b.expr))
            } else if let Some(c) = &b.constant {
                ConstIntAffineExpr::Smul(c.clone_int(),Box::new(a.expr))
            } else {
                return None;
            }
        },
    };
    proof {
        assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(expr,env)
            == presburger_eval_poly(op.poly_op_spec(p,q),env) by {
            let ea = presburger_eval_affine(a.expr,env);
            let eb = presburger_eval_affine(b.expr,env);
            assert(ea == presburger_eval_poly(p,env) && eb == presburger_eval_poly(q,env));
            match op {
                PolyOp::Add => assert(presburger_eval_affine(expr,env) == ea + eb),
                PolyOp::Sub => assert(presburger_eval_affine(expr,env) == ea - eb),
                PolyOp::Mul => {
                    if let Some(c) = a.constant {
                        assert(ea == c.view_int());
                    } else if let Some(c) = b.constant {
                        assert(eb == c.view_int());
                        assert(ea*eb == eb*ea) by (nonlinear_arith);
                    }
                    assert(presburger_eval_affine(expr,env) == ea * eb);
                },
            }
        }
        if let Some(r) = &constant {
            assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(expr,env) == r.view_int() by {
                assert(presburger_eval_affine(a.expr,env) == a.constant.unwrap().view_int());
                assert(presburger_eval_affine(b.expr,env) == b.constant.unwrap().view_int());
                assert(presburger_eval_poly(op.poly_op_spec(p,q),env)
                    == op.int_op_spec(presburger_eval_poly(p,env),presburger_eval_poly(q,env)));
            }
        }
    }
    Some(LiaAffinePartial { expr, constant })
}

enum LiaAffineSource<'a> {
    Visit(&'a IntPoly),
    Join(PolyOp),
}

spec fn lia_affine_finish(work: Seq<LiaAffineSource>, sources: Seq<IntPoly>) -> Option<Seq<IntPoly>>
    decreases work.len(),
{
    if work.len() == 0 { Some(sources) }
    else {
        let rest = work.drop_last();
        match work.last() {
            LiaAffineSource::Visit(p) => lia_affine_finish(rest,sources.push(*p)),
            LiaAffineSource::Join(op) =>
                if sources.len() < 2 { None } else {
                    lia_affine_finish(rest, sources.drop_last().drop_last().push(
                        op.poly_op_spec(sources[sources.len() as int - 2],sources.last())))
                },
        }
    }
}

spec fn lia_affine_remaining(work: Seq<LiaAffineSource>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lia_affine_remaining(work.drop_last()) + match work.last() {
            LiaAffineSource::Visit(p) => 2 * lia_source_poly_size(*p),
            LiaAffineSource::Join(_) => 1,
        }
    }
}

proof fn lemma_lia_affine_push(work: Seq<LiaAffineSource>, values: Seq<IntPoly>, step: LiaAffineSource)
    ensures
        lia_affine_remaining(work.push(step)) == lia_affine_remaining(work) + match step {
            LiaAffineSource::Visit(p) => 2 * lia_source_poly_size(*p),
            LiaAffineSource::Join(_) => 1,
        },
        match step {
            LiaAffineSource::Visit(p) => lia_affine_finish(work.push(step),values) == lia_affine_finish(work,values.push(*p)),
            LiaAffineSource::Join(op) => values.len() >= 2 ==> lia_affine_finish(work.push(step),values)
                == lia_affine_finish(work, values.drop_last().drop_last().push(
                    op.poly_op_spec(values[values.len() as int - 2], values.last()))),
        },
{
    assert(work.push(step).drop_last() =~= work);
}

spec fn lia_affine_values_match(values: Seq<LiaAffinePartial>, sources: Seq<IntPoly>) -> bool {
    &&& values.len() == sources.len()
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger] lia_affine_constant(values[k])
    &&& forall|k: int| 0 <= k < values.len() ==> lia_affine_matches(#[trigger] sources[k], #[trigger] values[k])
}

proof fn lemma_lia_affine_values_push(values: Seq<LiaAffinePartial>, sources: Seq<IntPoly>,
    out: LiaAffinePartial, p: IntPoly)
    requires lia_affine_values_match(values,sources), lia_affine_constant(out), lia_affine_matches(p,out),
    ensures lia_affine_values_match(values.push(out),sources.push(p)),
{
}

#[verifier::spinoff_prover]
fn lia_affine_from_int_poly(poly: &IntPoly) -> (out: Option<ConstIntAffineExpr>)
    ensures out.is_some() ==> (forall|env: Seq<int>| #[trigger] presburger_eval_affine(out.unwrap(),env)
        == presburger_eval_poly(*poly,env)),
{
    let mut pending = Vec::new();
    let mut values: Vec<LiaAffinePartial> = Vec::new();
    let ghost mut sources: Seq<IntPoly> = Seq::empty();
    proof {
        lemma_lia_affine_push(pending@,sources,LiaAffineSource::Visit(poly));
        assert(sources.push(*poly) =~= seq![*poly]);
    }
    pending.push(LiaAffineSource::Visit(poly));
    while pending.len() > 0
        invariant
            lia_affine_values_match(values@,sources),
            lia_affine_finish(pending@,sources) == Some(seq![*poly]),
        decreases lia_affine_remaining(pending@),
    {
        let ghost prior_work = pending@;
        let ghost prior_values = values@;
        let ghost prior_source = sources;
        let step = pending.pop().unwrap();
        let ghost rest = pending@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_affine_push(rest,sources,step);
        }
        match step {
            LiaAffineSource::Visit(IntPoly::Const(c)) => {
                let out = lia_lift_literal(c);
                proof {
                    let p = IntPoly::Const(*c);
                    lemma_lia_affine_values_push(values@,sources,out,p);
                    sources = sources.push(p);
                }
                values.push(out);
            },
            LiaAffineSource::Visit(IntPoly::Var(v)) => {
                let out = lia_lift_variable(*v);
                proof {
                    let p = IntPoly::Var(*v);
                    lemma_lia_affine_values_push(values@,sources,out,p);
                    sources = sources.push(p);
                }
                values.push(out);
            },
            LiaAffineSource::Visit(p) => {
                let (op, l, r) = match p {
                    IntPoly::Add(l,r) => (PolyOp::Add,&**l,&**r),
                    IntPoly::Sub(l,r) => (PolyOp::Sub,&**l,&**r),
                    IntPoly::Mul(l,r) => (PolyOp::Mul,&**l,&**r),
                    _ => unreachable!(),
                };
                let join = LiaAffineSource::Join(op);
                let left = LiaAffineSource::Visit(l);
                let right = LiaAffineSource::Visit(r);
                proof {
                    let j = rest.push(join);
                    let rr = j.push(right);
                    lemma_lia_affine_push(rest,sources.push(*l).push(*r),join);
                    lemma_lia_affine_push(j,sources.push(*l),right);
                    lemma_lia_affine_push(rr,sources,left);
                    assert(sources.push(*l).push(*r).drop_last() =~= sources.push(*l));
                    assert(sources.push(*l).drop_last() =~= sources);
                    assert(sources.push(*l).push(*r)[sources.len() as int] == *l);
                    assert(op.poly_op_spec(*l,*r) == *p);
                }
                pending.push(join);
                pending.push(right);
                pending.push(left);
            },
            LiaAffineSource::Join(op) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                let ghost p = sources[sources.len() as int - 2];
                let ghost q = sources.last();
                assert(lia_affine_matches(p,a) && lia_affine_matches(q,b));
                assert(lia_affine_constant(a) && lia_affine_constant(b));
                let Some(out) = lia_join_affine(op,a,b,Ghost(p),Ghost(q)) else { return None; };
                proof {
                    sources = sources.drop_last().drop_last();
                    assert forall|k: int| 0 <= k < values@.len() implies
                        lia_affine_matches(#[trigger] sources[k], #[trigger] values@[k]) by {
                        assert(values@[k] == prior_values[k] && sources[k] == prior_source[k]);
                    }
                    assert forall|k: int| 0 <= k < values@.len() implies #[trigger] lia_affine_constant(values@[k]) by {
                        assert(values@[k] == prior_values[k]);
                    }
                    lemma_lia_affine_values_push(values@,sources,out,op.poly_op_spec(p,q));
                    sources = sources.push(op.poly_op_spec(p,q));
                }
                values.push(out);
            },
        }
    }
    assert(values@.len() == 1 && lia_affine_matches(*poly, values@[0]));
    Some(values.pop().unwrap().expr)
}

type LiaCoefficientMap = std::collections::BTreeMap<usize, ExactInt>;

spec fn lia_coeff_product(pair: (usize, ExactInt), env: Seq<int>) -> int {
    pair.1.view_int() * presburger_env_at(env,pair.0)
}

spec fn lia_coeff_combiner(env: Seq<int>) -> spec_fn(int,(usize, ExactInt)) -> int {
    |sum: int, pair: (usize, ExactInt)| sum + lia_coeff_product(pair,env)
}

spec fn lia_coeff_sum(coeffs: Set<(usize,ExactInt)>, env: Seq<int>) -> int {
    coeffs.fold(0int,lia_coeff_combiner(env))
}

proof fn lemma_lia_coeff_sum_empty(env: Seq<int>)
    ensures lia_coeff_sum(Set::empty(),env) == 0,
{
    assert(Set::<(usize,ExactInt)>::empty().to_iset() =~= ISet::empty());
    vstd::iset::fold::lemma_fold_empty(0int,lia_coeff_combiner(env));
}

proof fn lemma_lia_coeff_sum_insert(coeffs: Set<(usize,ExactInt)>, pair: (usize,ExactInt), env: Seq<int>)
    requires !coeffs.contains(pair),
    ensures lia_coeff_sum(coeffs.insert(pair),env) == lia_coeff_sum(coeffs,env) + lia_coeff_product(pair,env),
{
    use vstd::iset::fold::{is_fun_commutative,lemma_fold_insert};
    let f = lia_coeff_combiner(env);
    assert(is_fun_commutative(f)) by {
        assert forall|acc: int, a: (usize, ExactInt), b: (usize, ExactInt)|
            #[trigger] f(f(acc,a),b) == f(f(acc,b),a) by {};
    }
    assert(coeffs.insert(pair).to_iset() =~= coeffs.to_iset().insert(pair)) by {
        assert forall|x: (usize,ExactInt)| #[trigger] coeffs.insert(pair).to_iset().contains(x)
            == coeffs.to_iset().insert(pair).contains(x) by {
            assert(coeffs.insert(pair).contains(x) == (coeffs.contains(x) || x == pair));
        }
    }
    lemma_fold_insert(coeffs.to_iset(),0int,f,pair);
    assert(f(lia_coeff_sum(coeffs,env),pair) == lia_coeff_sum(coeffs,env) + lia_coeff_product(pair,env));
}

proof fn lemma_lia_kv_member(m: Map<usize,ExactInt>, pair: (usize,ExactInt))
    ensures m.kv_pairs().contains(pair) == m.contains_pair(pair.0,pair.1),
{
    let f = |k:usize| (k,m[k]);
    m.dom().lemma_map_contains(f,pair);
    if m.contains_pair(pair.0,pair.1) {
        assert(f(pair.0) == pair);
    }
}

proof fn lemma_lia_coeff_update(
    old: Map<usize, ExactInt>, v: usize, delta: ExactInt, value: ExactInt, env: Seq<int>,
)
    requires value.view_int() == delta.view_int()
        + if old.contains_key(v) { old[v].view_int() } else { 0 },
    ensures lia_coeff_sum(old.insert(v,value).kv_pairs(),env)
        == lia_coeff_sum(old.kv_pairs(),env) + lia_coeff_product((v,delta),env),
{
    let rest = old.remove(v).kv_pairs();
    let after = old.insert(v,value).kv_pairs();
    assert forall|pair: (usize,ExactInt)| #[trigger] after.contains(pair) ==
        rest.insert((v,value)).contains(pair) by {
        lemma_lia_kv_member(old.remove(v),pair);
        lemma_lia_kv_member(old.insert(v,value),pair);
    }
    assert(after =~= rest.insert((v,value)));
    lemma_lia_kv_member(old.remove(v),(v,value));
    lemma_lia_coeff_sum_insert(rest,(v,value),env);
    if old.contains_key(v) {
        let prior = old[v];
        assert forall|pair: (usize,ExactInt)| #[trigger] old.kv_pairs().contains(pair) ==
            rest.insert((v,prior)).contains(pair) by {
            lemma_lia_kv_member(old.remove(v),pair);
            lemma_lia_kv_member(old,pair);
        }
        assert(old.kv_pairs() =~= rest.insert((v,prior)));
        lemma_lia_kv_member(old.remove(v),(v,prior));
        lemma_lia_coeff_sum_insert(rest,(v,prior),env);
        let x = presburger_env_at(env,v);
        assert(value.view_int()*x == prior.view_int()*x + delta.view_int()*x)
            by (nonlinear_arith) requires value.view_int() == delta.view_int()+prior.view_int();
    } else {
        assert(old.remove(v) =~= old);
        assert(old.kv_pairs() == rest);
    }
}

fn lia_add_affine_coefficient(map: &mut LiaCoefficientMap, v: usize, delta: ExactInt)
    ensures forall|env: Seq<int>|
        #[trigger] lia_coeff_sum(final(map)@.kv_pairs(),env)
        == lia_coeff_sum(old(map)@.kv_pairs(),env) + lia_coeff_product((v,delta),env),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let ghost prev = map@;
    let value = match map.get(&v) {
        Some(prior) => prior.add(&delta),
        None => delta.clone_int(),
    };
    map.insert(v,value);
    assert forall|env: Seq<int>| #[trigger] lia_coeff_sum(map@.kv_pairs(),env) ==
        lia_coeff_sum(prev.kv_pairs(),env) + lia_coeff_product((v,delta),env) by {
        lemma_lia_coeff_update(prev,v,delta,value,env);
    }
}

type LiaAffineTerm<'a> = (&'a ConstIntAffineExpr, ExactInt);

spec fn lia_affine_work_value(work: Seq<LiaAffineTerm>, env: Seq<int>) -> int
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        let (term,factor) = work.last();
        lia_affine_work_value(work.drop_last(),env) + factor.view_int()*presburger_eval_affine(*term,env)
    }
}

spec fn lia_canon_expr_cost(expr: ConstIntAffineExpr) -> nat
    decreases expr,
{
    match expr {
        ConstIntAffineExpr::Add(l,r) | ConstIntAffineExpr::Sub(l,r) =>
            1 + lia_canon_expr_cost(*l) + lia_canon_expr_cost(*r),
        ConstIntAffineExpr::Smul(_,p) => 1 + lia_canon_expr_cost(*p),
        _ => 1,
    }
}

spec fn lia_canon_remaining(work: Seq<LiaAffineTerm>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_canon_remaining(work.drop_last()) + lia_canon_expr_cost(*work.last().0) }
}

proof fn lemma_lia_canon_push(work: Seq<LiaAffineTerm>, term: &ConstIntAffineExpr, factor: ExactInt)
    ensures
        lia_canon_remaining(work.push((term,factor))) == lia_canon_remaining(work) + lia_canon_expr_cost(*term),
        forall|env: Seq<int>| #[trigger] lia_affine_work_value(work.push((term,factor)),env)
            == lia_affine_work_value(work,env) + factor.view_int()*presburger_eval_affine(*term,env),
{
    assert(work.push((term,factor)).drop_last() =~= work);
}

#[verifier::spinoff_prover]
fn lia_collect_affine_coeffs(expr: &ConstIntAffineExpr) -> (out: (LiaCoefficientMap, ExactInt))
    ensures forall|env: Seq<int>| #[trigger] presburger_eval_affine(*expr,env)
        == out.1.view_int() + lia_coeff_sum(out.0@.kv_pairs(),env),
{
    let mut coeffs: LiaCoefficientMap = std::collections::BTreeMap::new();
    let mut constant = ExactInt::zero();
    let first = ExactInt::one();
    let mut work: Vec<LiaAffineTerm> = Vec::new();
    proof {
        lemma_lia_canon_push(work@,expr,first);
        assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(*expr,env)
            == constant.view_int() + lia_coeff_sum(coeffs@.kv_pairs(),env)
                + lia_affine_work_value(work@.push((expr,first)),env) by {
            assert(coeffs@.kv_pairs() =~= Set::empty());
            lemma_lia_coeff_sum_empty(env);
        }
    }
    work.push((expr,first));
    while work.len() > 0
        invariant forall|env: Seq<int>| #[trigger] presburger_eval_affine(*expr,env)
            == constant.view_int() + lia_coeff_sum(coeffs@.kv_pairs(),env) + lia_affine_work_value(work@,env),
        decreases lia_canon_remaining(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_coeffs = coeffs@;
        let ghost prior_constant = constant.view_int();
        let (node,scale) = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push((node,scale)));
            lemma_lia_canon_push(rest,node,scale);
        }
        let ghost factor = scale.view_int();
        match node {
            ConstIntAffineExpr::Const(n) => constant = constant.add(&scale.mul(n)),
            ConstIntAffineExpr::Var(v) => lia_add_affine_coefficient(&mut coeffs,*v,scale),
            ConstIntAffineExpr::Add(l,r) | ConstIntAffineExpr::Sub(l,r) => {
                let other = if matches!(node,ConstIntAffineExpr::Sub(_, _)) {
                    scale.neg()
                } else {
                    scale.clone_int()
                };
                proof {
                    lemma_lia_canon_push(rest,&**r,other);
                    lemma_lia_canon_push(rest.push((&**r,other)),&**l,scale);
                    assert forall|env: Seq<int>| #[trigger] lia_affine_work_value(
                        rest.push((&**r,other)).push((&**l,scale)),env)
                        == lia_affine_work_value(prior_work,env) by {
                        let a = presburger_eval_affine(**l,env);
                        let b = presburger_eval_affine(**r,env);
                        assert(factor*(a+b) == factor*a + factor*b
                            && factor*(a-b) == factor*a + (-factor)*b) by (nonlinear_arith);
                    }
                }
                work.push((&**r,other));
                work.push((&**l,scale));
            },
            ConstIntAffineExpr::Smul(n,p) => {
                let next = scale.mul(n);
                proof {
                    lemma_lia_canon_push(rest,&**p,next);
                    assert forall|env: Seq<int>| #[trigger] lia_affine_work_value(rest.push((&**p,next)),env)
                        == lia_affine_work_value(prior_work,env) by {
                        let a = n.view_int();
                        let b = presburger_eval_affine(**p,env);
                        assert((factor*a)*b == factor*(a*b)) by (nonlinear_arith);
                    }
                }
                work.push((&**p,next));
            },
        }
        assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(*expr,env)
            == constant.view_int() + lia_coeff_sum(coeffs@.kv_pairs(),env) + lia_affine_work_value(work@,env) by {
            assert(presburger_eval_affine(*expr,env)
                == prior_constant + lia_coeff_sum(prior_coeffs.kv_pairs(),env) + lia_affine_work_value(prior_work,env));
            assert(lia_affine_work_value(prior_work,env)
                == lia_affine_work_value(rest,env) + factor*presburger_eval_affine(*node,env));
        }
    }
    (coeffs,constant)
}

proof fn lemma_lia_affine_map_head(
    terms: Seq<(&usize,&ExactInt)>,
)
    requires terms.len() > 0, terms.no_duplicates(),
    ensures
        terms.drop_first().no_duplicates(),
        !terms.drop_first().unref().to_set().contains((*terms[0].0,*terms[0].1)),
        terms.unref().to_set() == terms.drop_first().unref().to_set().insert((*terms[0].0,*terms[0].1)),
{
    broadcast use Seq::to_set_ensures;
    let rest = terms.drop_first();
    let pair = (*terms[0].0,*terms[0].1);
    assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == terms[i+1] by {};
    if rest.unref().to_set().contains(pair) {
        let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest.unref()[i] == pair;
        assert(terms[i+1] == terms[0]);
        assert(false);
    }
    assert(terms.unref().to_set() =~= rest.unref().to_set().insert(pair)) by {
        assert forall|x: (usize, ExactInt)| #[trigger] terms.unref().to_set().contains(x)
            implies rest.unref().to_set().insert(pair).contains(x) by {
            let i = choose|i: int| 0 <= i < terms.len() && #[trigger] terms.unref()[i] == x;
            if i > 0 { assert(rest.unref()[i-1] == x); }
        }
        assert forall|x: (usize, ExactInt)| #[trigger] rest.unref().to_set().insert(pair).contains(x)
            implies terms.unref().to_set().contains(x) by {
            if x == pair {
                assert(terms.unref()[0] == x);
            } else {
                let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest.unref()[i] == x;
                assert(terms.unref()[i+1] == x);
            }
        }
    }
}

fn lia_build_canonical_affine(map: &LiaCoefficientMap, constant: ExactInt)
    -> (out: Result<ConstIntAffineExpr, LiaCompileError>)
    ensures out.is_err() ==> out == Err(LiaCompileError::ModulusPeriodOverflow),
        out.is_ok() ==> (forall|env: Seq<int>| #[trigger] presburger_eval_affine(out.unwrap(),env)
        == constant.view_int() + lia_coeff_sum(map@.kv_pairs(),env)),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let one = ExactInt::one();
    let max = ExactInt::from_i128(i128::MAX);
    let mut acc = ConstIntAffineExpr::Const(constant.clone_int());
    let mut iter = map.iter();
    proof {
        assert(vstd::std_specs::btree::key_obeys_cmp_spec::<usize>());
        assert(iter.remaining().unref().to_set() == map@.kv_pairs());
    }
    loop
        invariant
            iter.remaining().no_duplicates(),
            one.view_int() == 1, max.view_int() == i128::MAX,
            iter.decrease().is_some(),
            forall|env: Seq<int>|
                #[trigger] presburger_eval_affine(acc,env) + lia_coeff_sum(iter.remaining().unref().to_set(),env)
                == constant.view_int() + lia_coeff_sum(map@.kv_pairs(),env),
        decreases iter.decrease().unwrap(),
    {
        let ghost prior = iter.remaining();
        let ghost prior_acc = acc;
        let Some((v,c)) = iter.next() else {
            assert(iter.remaining().len() == 0);
            proof {
                assert(iter.remaining().unref().to_set() =~= Set::empty());
                assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(acc,env)
                    == constant.view_int() + lia_coeff_sum(map@.kv_pairs(),env) by {
                    lemma_lia_coeff_sum_empty(env);
                }
            }
            return Ok(acc);
        };
        proof { lemma_lia_affine_map_head(prior); }
        if !c.is_zero() {
            if max.lt_int(&c.abs_int()) {
                return Err(LiaCompileError::ModulusPeriodOverflow);
            }
            let unit = c.eq_int(&one);
            let term = if unit {
                ConstIntAffineExpr::Var(*v)
            } else {
                ConstIntAffineExpr::Smul(c.clone_int(),Box::new(ConstIntAffineExpr::Var(*v)))
            };
            let ghost old = acc;
            acc = if matches!(&acc, ConstIntAffineExpr::Const(k) if k.is_zero()) {
                term
            } else {
                ConstIntAffineExpr::Add(Box::new(term),Box::new(acc))
            };
            proof {
                assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(acc,env)
                    == presburger_eval_affine(old,env) + lia_coeff_product((*v,*c),env) by {
                    assert(presburger_eval_affine(term,env) == lia_coeff_product((*v,*c),env)) by {
                        if unit {
                            assert(c.view_int() == 1);
                        } else {
                            assert(presburger_eval_affine(term,env)
                                == c.view_int()*presburger_eval_affine(ConstIntAffineExpr::Var(*v),env));
                        }
                    }
                }
            }
        } else {
            assert(c.view_int() == 0);
            assert forall|env: Seq<int>| #[trigger] lia_coeff_product((*v,*c),env) == 0 by {};
        }
        assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(acc,env)
            + lia_coeff_sum(iter.remaining().unref().to_set(),env)
            == constant.view_int() + lia_coeff_sum(map@.kv_pairs(),env) by {
            let prev = prior.unref().to_set();
            let rest = iter.remaining().unref().to_set();
            let product = (*v,*c);
            assert(prev == rest.insert(product));
            lemma_lia_coeff_sum_insert(rest,product,env);
            assert(lia_coeff_sum(prev,env) == lia_coeff_sum(rest,env) + lia_coeff_product(product,env));
            assert(presburger_eval_affine(acc,env)
                == presburger_eval_affine(prior_acc,env) + lia_coeff_product(product,env));
            assert(presburger_eval_affine(prior_acc,env) + lia_coeff_sum(prev,env)
                == constant.view_int() + lia_coeff_sum(map@.kv_pairs(),env));
        }
    }
}

fn lia_canonical_affine(expr: &ConstIntAffineExpr)
    -> (out: Result<ConstIntAffineExpr, LiaCompileError>)
    ensures out.is_err() ==> out == Err(LiaCompileError::ModulusPeriodOverflow),
        out.is_ok() ==> forall|env: Seq<int>|
        #[trigger] presburger_eval_affine(out.unwrap(),env) == presburger_eval_affine(*expr,env),
{
    let (map,constant) = lia_collect_affine_coeffs(expr);
    let out = lia_build_canonical_affine(&map,constant);
    if let Ok(ref _value) = out {
        assert forall|env: Seq<int>| #[trigger] presburger_eval_affine(*_value,env)
            == presburger_eval_affine(*expr,env) by {};
    }
    out
}

spec fn lia_formula_plan_agree(source: IntFormula, query: LiaQueryPlan) -> bool {
    forall|t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>|
        #[trigger] presburger_eval_affine_query(query,t,i,lo,hi,env)
        == presburger_eval_formula(source,t,i,lo,hi,env)
}

spec fn lia_children_agree(source: IntFormula, children: Children<LiaQueryPlan>) -> bool {
    match (source, children) {
        (IntFormula::Rel { .. } | IntFormula::Tp(_) | IntFormula::Atom(_), Children::Leaf) => true,
        (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
         | IntFormula::Eventually(_,p) | IntFormula::ExAdom(p), Children::Unary(q)) =>
            lia_formula_plan_agree(*p,q),
        (IntFormula::Conj(p,r) | IntFormula::Disj(p,r) | IntFormula::Since(_,p,r)
         | IntFormula::Until(_,p,r), Children::Binary(a,b)) =>
            lia_formula_plan_agree(*p,a) && lia_formula_plan_agree(*r,b),
        _ => false,
    }
}

proof fn lemma_lia_rel_unchanged(s: IntSnapshot, rel: String, args: Seq<usize>, env: Seq<int>)
    ensures
        presburger_query_rel_holds(s,rel,args.map_values(|v: usize| ConstIntAffineExpr::Var(v)),env)
            == presburger_formula_rel_holds(s,rel,args,env),
{
    let terms = args.map_values(|v: usize| ConstIntAffineExpr::Var(v));
    let rows = presburger_rows_for(s.relations_spec(),rel);
    assert forall|k: int| 0 <= k < args.len() implies #[trigger] presburger_eval_affine(terms[k],env) == presburger_env_at(env,args[k]) by {
        assert(terms[k] == ConstIntAffineExpr::Var(args[k]));
    }
    assert forall|r:int,k:int| #![trigger rows[r]@[k]]
        0 <= r < rows.len() && 0 <= k < terms.len() implies
        (rows[r]@[k].view_int() == presburger_eval_affine(terms[k],env))
        == (rows[r]@[k].view_int() == presburger_env_at(env,args[k])) by {
        assert(presburger_eval_affine(terms[k],env) == presburger_env_at(env,args[k]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_nonarithmetic_point(
    source: IntFormula, children: Children<LiaQueryPlan>, query: LiaQueryPlan,
    t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>,
)
    requires
        lia_compile_nonarithmetic_node_spec(source,children,Ok(query)),
        lia_children_agree(source,children),
    ensures presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env),
{
    reveal_with_fuel(presburger_eval_affine_query, 2);
    reveal_with_fuel(presburger_eval_formula, 2);
    match (source,children) {
        (IntFormula::Rel { rel,args }, Children::Leaf) => {
            lemma_lia_rel_unchanged(t.snapshots_spec()[i],rel,args@,env);
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::Tp(_), Children::Leaf) => {
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::Neg(p),Children::Unary(q)) => {
            assert(presburger_eval_affine_query(q,t,i,lo,hi,env)
                == presburger_eval_formula(*p,t,i,lo,hi,env));
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::ExAdom(p),Children::Unary(q)) => {
            assert forall|z:int| #![trigger Seq::<int>::empty().push(z)]
                presburger_eval_affine_query(q,t,i,lo,hi,seq![z]+env) ==
                    presburger_eval_formula(*p,t,i,lo,hi,seq![z]+env) by {};
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::Prev(_,p),Children::Unary(q)) => {
            assert(presburger_eval_affine_query(q,t,i-1,lo,hi,env)
                == presburger_eval_formula(*p,t,i-1,lo,hi,env));
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::Next(_,p),Children::Unary(q)) => {
            assert(presburger_eval_affine_query(q,t,i+1,lo,hi,env)
                == presburger_eval_formula(*p,t,i+1,lo,hi,env));
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::Once(iv,p),Children::Unary(q)) => {
            if presburger_eval_formula(source,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_formula(*p,t,j,lo,hi,env));
                assert(presburger_eval_affine_query(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,env));
                assert(presburger_eval_affine_query(query,t,i,lo,hi,env));
            }
            if presburger_eval_affine_query(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_affine_query(q,t,j,lo,hi,env));
                assert(presburger_eval_affine_query(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,env));
                assert(presburger_eval_formula(source,t,i,lo,hi,env));
            }
        },
        (IntFormula::Eventually(iv,p),Children::Unary(q)) => {
            if presburger_eval_formula(source,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_formula(*p,t,j,lo,hi,env));
                assert(presburger_eval_affine_query(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,env));
                assert(presburger_eval_affine_query(query,t,i,lo,hi,env));
            }
            if presburger_eval_affine_query(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_affine_query(q,t,j,lo,hi,env));
                assert(presburger_eval_affine_query(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,env));
                assert(presburger_eval_formula(source,t,i,lo,hi,env));
            }
        },
        (IntFormula::Conj(p,r) | IntFormula::Disj(p,r), Children::Binary(a,b)) => {
            assert(presburger_eval_affine_query(a,t,i,lo,hi,env) == presburger_eval_formula(*p,t,i,lo,hi,env));
            assert(presburger_eval_affine_query(b,t,i,lo,hi,env) == presburger_eval_formula(*r,t,i,lo,hi,env));
            assert(presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env));
        },
        (IntFormula::Since(iv,p,r), Children::Binary(a,b)) => {
            if presburger_eval_formula(source,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_formula(*r,t,j,lo,hi,env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_formula(*p,t,k,lo,hi,env)))));
                assert(presburger_eval_affine_query(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,env));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && j < k <= i implies presburger_eval_affine_query(a,t,k,lo,hi,env) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,env) == presburger_eval_affine_query(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_affine_query(query,t,i,lo,hi,env));
            }
            if presburger_eval_affine_query(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_affine_query(b,t,j,lo,hi,env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_affine_query(a,t,k,lo,hi,env)))));
                assert(presburger_eval_affine_query(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,env));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && j < k <= i implies presburger_eval_formula(*p,t,k,lo,hi,env) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,env) == presburger_eval_affine_query(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_formula(source,t,i,lo,hi,env));
            }
        },
        (IntFormula::Until(iv,p,r), Children::Binary(a,b)) => {
            if presburger_eval_formula(source,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_formula(*r,t,j,lo,hi,env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_formula(*p,t,k,lo,hi,env)))));
                assert(presburger_eval_affine_query(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,env));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && i <= k < j implies presburger_eval_affine_query(a,t,k,lo,hi,env) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,env) == presburger_eval_affine_query(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_affine_query(query,t,i,lo,hi,env));
            }
            if presburger_eval_affine_query(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_affine_query(b,t,j,lo,hi,env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_affine_query(a,t,k,lo,hi,env)))));
                assert(presburger_eval_affine_query(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,env));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && i <= k < j implies presburger_eval_formula(*p,t,k,lo,hi,env) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,env) == presburger_eval_affine_query(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_formula(source,t,i,lo,hi,env));
            }
        },
        _ => assert(false),
    }
}

proof fn lemma_lia_nonarithmetic_agree(source: IntFormula, children: Children<LiaQueryPlan>, query: LiaQueryPlan)
    requires lia_compile_nonarithmetic_node_spec(source,children,Ok(query)), lia_children_agree(source,children),
    ensures lia_formula_plan_agree(source,query),
{
    assert forall|t: IntIndexedTrace, i:int, lo:int, hi:int, env:Seq<int>|
       #[trigger] presburger_eval_affine_query(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,env) by {
        lemma_lia_nonarithmetic_point(source,children,query,t,i,lo,hi,env);
    }
}

spec fn lia_compile_body_error(error: LiaPhillyRqcError) -> bool {
    matches!(error, LiaPhillyRqcError::InvalidPlan
        | LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus
            | LiaCompileError::NonAffineProduct | LiaCompileError::ModulusPeriodOverflow))
}

fn lia_lower_arithmetic_atom(a: &IntArithAtom) -> (out: Result<LiaQueryPlan, LiaPhillyRqcError>)
    ensures
        match out {
            Ok(plan) => lia_formula_plan_agree(IntFormula::Atom(*a),plan),
            Err(error) => lia_compile_body_error(error) && error is Compile,
        },
{
    let plan = match a {
        IntArithAtom::Cmp { op,lhs,rhs } => {
            let Some(left) = lia_affine_from_int_poly(lhs) else {
                return Err(LiaPhillyRqcError::Compile(LiaCompileError::NonAffineProduct));
            };
            let Some(right) = lia_affine_from_int_poly(rhs) else {
                return Err(LiaPhillyRqcError::Compile(LiaCompileError::NonAffineProduct));
            };
            let raw = ConstIntAffineExpr::Sub(Box::new(left),Box::new(right));
            let norm = match lia_canonical_affine(&raw) {
                Ok(q) => q,
                Err(err) => return Err(LiaPhillyRqcError::Compile(err)),
            };
            let zero = ConstIntAffineExpr::Const(ExactInt::zero());
            let norm_atom = ConstIntAtom::Cmp { op: *op, lhs:norm, rhs:zero };
            proof {
                assert forall|env: Seq<int>| #[trigger] presburger_eval_const_atom(norm_atom,env)
                    == presburger_eval_atom(*a,env) by {
                    let x = presburger_eval_poly(*lhs,env);
                    let y = presburger_eval_poly(*rhs,env);
                    assert(presburger_eval_affine(left,env) == x);
                    assert(presburger_eval_affine(right,env) == y);
                    assert(presburger_eval_affine(norm,env) == x-y);
                    assert(presburger_eval_affine(zero,env) == 0);
                    match op {
                        CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge | CmpOp::Eq | CmpOp::Ne => {},
                    }
                }
            }
            LiaQueryPlan::Atom(norm_atom)
        },
        IntArithAtom::Congr { expr,modulus,rem } => {
            if *modulus == 0 {
                return Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus));
            }
            let Some(raw) = lia_affine_from_int_poly(expr) else {
                return Err(LiaPhillyRqcError::Compile(LiaCompileError::NonAffineProduct));
            };
            let norm = match lia_canonical_affine(&raw) {
                Ok(q) => q,
                Err(err) => return Err(LiaPhillyRqcError::Compile(err)),
            };
            let norm_atom = ConstIntAtom::Congr { expr:norm, modulus:*modulus, rem:rem.clone_int() };
            proof {
                assert forall|env: Seq<int>| #[trigger] presburger_eval_const_atom(norm_atom,env)
                    == presburger_eval_atom(*a,env) by {
                    assert(presburger_eval_affine(raw,env) == presburger_eval_poly(*expr,env));
                    assert(presburger_eval_affine(norm,env) == presburger_eval_poly(*expr,env));
                }
            }
            LiaQueryPlan::Atom(norm_atom)
        },
    };
    assert forall|t: IntIndexedTrace, i:int, lo:int, hi:int, env:Seq<int>|
       #[trigger] presburger_eval_affine_query(plan,t,i,lo,hi,env) ==
            presburger_eval_formula(IntFormula::Atom(*a),t,i,lo,hi,env) by {};
    Ok(plan)
}

enum LiaLowerStep<'a> {
    Visit(&'a IntFormula),
    Unary(&'a IntFormula, &'a IntFormula),
    Binary(&'a IntFormula, &'a IntFormula, &'a IntFormula),
}

spec fn lia_lower_finish(work: Seq<LiaLowerStep>, sources: Seq<IntFormula>) -> Option<Seq<IntFormula>>
    decreases work.len(),
{
    if work.len() == 0 { Some(sources) }
    else {
        let rest = work.drop_last();
        match work.last() {
            LiaLowerStep::Visit(f) => lia_lower_finish(rest,sources.push(*f)),
            LiaLowerStep::Unary(parent,child) =>
                if sources.len() == 0 || sources.last() != *child { None }
                else { lia_lower_finish(rest,sources.drop_last().push(*parent)) },
            LiaLowerStep::Binary(parent,left,right) =>
                if sources.len() < 2 || sources.last() != *right || sources[sources.len() as int - 2] != *left { None }
                else { lia_lower_finish(rest,sources.drop_last().drop_last().push(*parent)) },
        }
    }
}

spec fn lia_lower_cost(work: Seq<LiaLowerStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lia_lower_cost(work.drop_last()) + match work.last() {
            LiaLowerStep::Visit(f) => 2 * lia_no_ex_z_formula_size(*f),
            _ => 1,
        }
    }
}

proof fn lemma_lia_lower_push(work: Seq<LiaLowerStep>, values: Seq<IntFormula>, step: LiaLowerStep)
    ensures
        lia_lower_cost(work.push(step)) == lia_lower_cost(work) + match step {
            LiaLowerStep::Visit(f) => 2 * lia_no_ex_z_formula_size(*f),
            _ => 1,
        },
        match step {
            LiaLowerStep::Visit(f) => lia_lower_finish(work.push(step),values) == lia_lower_finish(work,values.push(*f)),
            LiaLowerStep::Unary(f,c) => values.len() >= 1 && values.last() == *c ==> lia_lower_finish(work.push(step),values)
                == lia_lower_finish(work, values.drop_last().push(*f)),
            LiaLowerStep::Binary(f,l,r) => values.len() >= 2 && values.last() == *r && values[values.len() as int-2] == *l
                ==> lia_lower_finish(work.push(step),values) == lia_lower_finish(work, values.drop_last().drop_last().push(*f)),
        },
{
    assert(work.push(step).drop_last() =~= work);
}

spec fn lia_lower_values_match(values: Seq<LiaQueryPlan>, source: Seq<IntFormula>) -> bool {
    &&& values.len() == source.len()
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger] lia_formula_plan_agree(source[k],values[k])
}

proof fn lemma_lia_lower_values_push(values: Seq<LiaQueryPlan>, source: Seq<IntFormula>, q: LiaQueryPlan, f: IntFormula)
    requires lia_lower_values_match(values,source), lia_formula_plan_agree(f,q),
    ensures lia_lower_values_match(values.push(q),source.push(f)),
{
}

proof fn lemma_lia_lower_values_pop(values: Seq<LiaQueryPlan>, source: Seq<IntFormula>)
    requires values.len() > 0, lia_lower_values_match(values,source),
    ensures
        lia_lower_values_match(values.drop_last(),source.drop_last()),
        lia_formula_plan_agree(source.last(),values.last()),
{
    assert(lia_formula_plan_agree(source[source.len() as int-1],values[values.len() as int-1]));
    assert forall|k: int| 0 <= k < values.drop_last().len()
        implies #[trigger] lia_formula_plan_agree(source.drop_last()[k],values.drop_last()[k]) by {
        assert(lia_formula_plan_agree(source[k],values[k]));
    }
}

spec fn lia_unary_source(parent: IntFormula, child: IntFormula) -> bool {
    match parent {
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
        | IntFormula::Eventually(_,p) | IntFormula::ExAdom(p) => *p == child,
        _ => false,
    }
}

spec fn lia_binary_source(parent: IntFormula, left: IntFormula,right: IntFormula) -> bool {
    match parent {
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            *p == left && *q == right,
        _ => false,
    }
}

spec fn lia_lower_valid_frames(work: Seq<LiaLowerStep>) -> bool {
    forall|k: int| 0 <= k < work.len() ==> match #[trigger] work[k] {
        LiaLowerStep::Visit(_) => true,
        LiaLowerStep::Unary(p,c) => lia_unary_source(*p,*c),
        LiaLowerStep::Binary(p,l,r) => lia_binary_source(*p,*l,*r),
    }
}

spec fn lia_nonnegative_horizon_part(part: Option<(int,int)>) -> bool {
    match part {
        None => true,
        Some(p) => rat_wf(p) && rat_le(rat_zero(),p),
    }
}

proof fn lemma_lia_horizon_good_add(span: Option<(int,int)>, current: Option<(int,int)>)
    requires lia_nonnegative_horizon_part(span), lia_nonnegative_horizon_part(current),
    ensures lia_nonnegative_horizon_part(presburger_horizon_add(span,current)),
{
    if let (Some(a),Some(b)) = (span,current) {
        let sum = rat_add(a,b);
        assert(sum.0 >= 0 && sum.1 > 0) by (nonlinear_arith)
            requires a.1 > 0, b.1 > 0, a.0 >= 0, b.0 >= 0,
                sum.0 == a.0*b.1 + b.0*a.1, sum.1 == a.1*b.1;
        assert(lia_nonnegative_horizon_part(presburger_horizon_add(span,current)));
    }
}

proof fn lemma_lia_horizon_good_span(iv: Interval)
    requires iv.well_formed_spec(),
    ensures lia_nonnegative_horizon_part(presburger_upper_span(iv)),
{
    if let RightBound::Finite(right) = iv.right {
        let l = iv.left.view_rat();
        let r = right.view_rat();
        assert(rat_le(l,r));
        ExactRat::lemma_rat_le_trans(rat_zero(),l,r);
    }
}

proof fn lemma_lia_horizon_nonnegative(f: IntFormula)
    requires int_formula_intervals_wf_spec(f),
    ensures lia_nonnegative_horizon_part(presburger_horizon(f).0),
        lia_nonnegative_horizon_part(presburger_horizon(f).1),
    decreases f,
{
    match f {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {},
        IntFormula::Neg(p) | IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
            lemma_lia_horizon_nonnegative(*p);
        },
        IntFormula::Prev(iv,p) | IntFormula::Once(iv,p) | IntFormula::Next(iv,p) | IntFormula::Eventually(iv,p) => {
            lemma_lia_horizon_nonnegative(*p);
            lemma_lia_horizon_good_span(iv);
            let outer = presburger_upper_span(iv);
            let inner = presburger_horizon(*p);
            lemma_lia_horizon_good_add(outer,inner.0);
            lemma_lia_horizon_good_add(outer,inner.1);
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_lia_horizon_nonnegative(*p);
            lemma_lia_horizon_nonnegative(*q);
            let combined = lia_horizon_merge(presburger_horizon(*p),presburger_horizon(*q));
            match f {
                IntFormula::Since(iv,_,_) => {
                    lemma_lia_horizon_good_span(iv);
                    lemma_lia_horizon_good_add(presburger_upper_span(iv),combined.0);
                },
                IntFormula::Until(iv,_,_) => {
                    lemma_lia_horizon_good_span(iv);
                    lemma_lia_horizon_good_add(presburger_upper_span(iv),combined.1);
                },
                _ => {},
            }
        },
    }
}

pub(crate) fn check_lia_source(f: &IntFormula) -> (res: Result<(ExactRat, ExactRat, usize), LiaCompileError>)
    ensures
        if !int_formula_intervals_wf_spec(*f) {
            res == Err(LiaCompileError::MalformedInterval)
        } else if !int_formula_moduli_valid_spec(*f) {
            res == Err(LiaCompileError::InvalidModulus)
        } else if !int_formula_guarded_adom_spec(*f) {
            res == Err(LiaCompileError::UnguardedAdom)
        } else if !presburger_horizon(*f).0.is_some() || !presburger_horizon(*f).1.is_some() {
            res == Err(LiaCompileError::UnboundedHorizon)
        } else {
            res.is_ok()
        },
        match res {
            Ok((past, future, need)) => past.wf() && future.wf()
                && rat_le(rat_zero(), past.view_rat())
                && rat_le(rat_zero(), future.view_rat())
                && (match presburger_horizon(*f) {
                    (Some(p), Some(q)) => rat_eq(p, past.view_rat()) && rat_eq(q, future.view_rat()),
                    _ => false,
                })
                && int_formula_intervals_wf_spec(*f)
                && int_formula_moduli_valid_spec(*f)
                && int_formula_guarded_adom_spec(*f)
                && need as nat == int_formula_min_env_spec(*f),
            Err(_) => true,
        },
{
    if !check_lia_input(f,LiaInputCheck::Intervals) {
        return Err(LiaCompileError::MalformedInterval);
    }
    if !check_lia_input(f,LiaInputCheck::Moduli) {
        return Err(LiaCompileError::InvalidModulus);
    }
    if !check_lia_input(f,LiaInputCheck::GuardedActiveDomain) {
        return Err(LiaCompileError::UnguardedAdom);
    }
    let h = lia_checked_horizon(f);
    let (Some(past),Some(future)) = (h.past,h.future) else {
        return Err(LiaCompileError::UnboundedHorizon);
    };
    proof {
        lemma_lia_horizon_nonnegative(*f);
        let model = presburger_horizon(*f);
        ExactRat::lemma_rat_le_trans(rat_zero(),model.0.unwrap(),past.view_rat());
        ExactRat::lemma_rat_le_trans(rat_zero(),model.1.unwrap(),future.view_rat());
    }
    Ok((past, future, lia_source_env_requirement(f)))
}

pub(crate) fn compile_lia_leaf(f: &IntFormula) -> (out: Result<Option<LiaQueryPlan>, LiaCompileError>)
    requires
        *f is Tp || *f is Rel || *f is Atom,
        int_formula_moduli_valid_spec(*f),
    ensures
        match out {
            Ok(Some(q)) => forall|t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>|
                #[trigger] presburger_eval_affine_query(q,t,i,lo,hi,env) == presburger_eval_formula(*f,t,i,lo,hi,env),
            _ => true,
        },
{
    if let IntFormula::Atom(a) = f {
        match lia_lower_arithmetic_atom(a) {
            Ok(q) => Ok(Some(q)),
            Err(LiaPhillyRqcError::Compile(LiaCompileError::NonAffineProduct)) => Ok(None),
            Err(LiaPhillyRqcError::Compile(error)) => Err(error),
            Err(_) => unreachable!(),
        }
    } else {
        let q = match compile_nonarithmetic_node(f,Children::Leaf) {
            Ok(q) => q,
            Err(_) => unreachable!(),
        };
        proof { lemma_lia_nonarithmetic_agree(*f,Children::Leaf,q); }
        Ok(Some(q))
    }
}


#[verifier::spinoff_prover]
fn lia_compile_body(source: &IntFormula) -> (out: Result<LiaQueryPlan, LiaPhillyRqcError>)
    ensures
        match out {
            Ok(plan) => lia_formula_plan_agree(*source,plan),
            Err(error) => lia_compile_body_error(error),
        },
{
    let mut work: Vec<LiaLowerStep> = Vec::new();
    let mut values: Vec<LiaQueryPlan> = Vec::new();
    let ghost mut sources: Seq<IntFormula> = Seq::empty();
    proof {
        lemma_lia_lower_push(work@,sources,LiaLowerStep::Visit(source));
        assert(sources.push(*source) =~= seq![*source]);
    }
    work.push(LiaLowerStep::Visit(source));
    while work.len() > 0
        invariant
            lia_lower_values_match(values@,sources),
            lia_lower_finish(work@,sources) == Some(seq![*source]),
            lia_lower_valid_frames(work@),
        decreases lia_lower_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_vals = values@;
        let ghost prior_sources = sources;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_lower_push(rest,sources,step);
            assert forall|k: int| 0 <= k < rest.len() implies match #[trigger] rest[k] {
                LiaLowerStep::Visit(_) => true,
                LiaLowerStep::Unary(p,c) => lia_unary_source(*p,*c),
                LiaLowerStep::Binary(p,l,r) => lia_binary_source(*p,*l,*r),
            } by { assert(rest[k] == prior_work[k]); }
        }
        let (_f, compiled) = match step {
            LiaLowerStep::Visit(node) => {
                match node {
                    IntFormula::Atom(a) => (node,lia_lower_arithmetic_atom(a)),
                    IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        let children = Children::Leaf;
                        let out = compile_nonarithmetic_node(node,children);
                        proof {
                            if let Ok(ref q) = out { lemma_lia_nonarithmetic_agree(*node,Children::Leaf,*q); }
                        }
                        (node,out)
                    },
                    IntFormula::ExZ(_) => return Err(LiaPhillyRqcError::InvalidPlan),
                    IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                    | IntFormula::Eventually(_,p) | IntFormula::ExAdom(p) => {
                        let build = LiaLowerStep::Unary(node,&**p);
                        let child = LiaLowerStep::Visit(&**p);
                        proof {
                            lemma_lia_lower_push(rest,sources.push(**p),build);
                            lemma_lia_lower_push(rest.push(build),sources,child);
                            assert(sources.push(**p).drop_last() =~= sources);
                            assert(lia_unary_source(*node,**p));
                        }
                        work.push(build);
                        work.push(child);
                        continue;
                    },
                    IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                    | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                        let build = LiaLowerStep::Binary(node,&**p,&**q);
                        let left = LiaLowerStep::Visit(&**p);
                        let right = LiaLowerStep::Visit(&**q);
                        proof {
                            let j = rest.push(build);
                            let r = j.push(right);
                            lemma_lia_lower_push(rest,sources.push(**p).push(**q),build);
                            lemma_lia_lower_push(j,sources.push(**p),right);
                            lemma_lia_lower_push(r,sources,left);
                            assert(sources.push(**p).push(**q).drop_last() =~= sources.push(**p));
                            assert(sources.push(**p).drop_last() =~= sources);
                            assert(sources.push(**p).push(**q)[sources.len() as int] == **p);
                            assert(lia_binary_source(*node,**p,**q));
                        }
                        work.push(build);
                        work.push(right);
                        work.push(left);
                        continue;
                    },
                }
            },
            LiaLowerStep::Unary(node,_child) => {
                let q = values.pop().unwrap();
                proof {
                    lemma_lia_lower_values_pop(prior_vals,sources);
                    assert(sources.last() == *_child);
                    sources = sources.drop_last();
                    assert(lia_children_agree(*node,Children::Unary(q)));
                }
                let out = compile_nonarithmetic_node(node,Children::Unary(q));
                proof {
                    if let Ok(ref result) = out { lemma_lia_nonarithmetic_agree(*node,Children::Unary(q),*result); }
                }
                (node,out)
            },
            LiaLowerStep::Binary(node,_left,_right) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                proof {
                    lemma_lia_lower_values_pop(prior_vals,sources);
                    lemma_lia_lower_values_pop(prior_vals.drop_last(),sources.drop_last());
                    assert(sources.last() == *_right && sources[sources.len() as int-2] == *_left);
                    sources = sources.drop_last().drop_last();
                    assert(lia_children_agree(*node,Children::Binary(a,b)));
                }
                let out = compile_nonarithmetic_node(node,Children::Binary(a,b));
                proof {
                    if let Ok(ref result) = out { lemma_lia_nonarithmetic_agree(*node,Children::Binary(a,b),*result); }
                }
                (node,out)
            },
        };
        let res = match compiled {
            Ok(q) => q,
            Err(error) => return Err(error),
        };
        proof {
            lemma_lia_lower_values_push(values@,sources,res,*_f);
            sources = sources.push(*_f);
        }
        values.push(res);
    }
    assert(values@.len() == 1 && lia_formula_plan_agree(*source,values@[0]));
    Ok(values.pop().unwrap())
}

#[verifier::spinoff_prover]
proof fn lemma_lia_philly_window(
    source: IntFormula, collapsed: IntFormula, sep_tp: bool,
    query: LiaQueryPlan, plan: LiaCTRAPlan, t: IntIndexedTrace, i: usize,
    env: Seq<ExactInt>, lo: int, hi: int,
)
    requires
        t.wf_spec(),
        i < t.ts_spec().len(),
        env.len() >= int_formula_min_env_spec(source),
        sep_tp ==> int_event_times_in_snapshot_spec(t),
        int_formula_intervals_wf_spec(source),
        int_formula_guarded_adom_spec(source),
        plan.wf(),
        plan.body_spec() == LiaExecutableQuery::Affine(query),
        match int_formula_horizon_spec(source) {
            (Some(past), Some(future)) =>
                rat_eq(past, plan.past_spec().view_rat())
                    && rat_eq(future, plan.future_spec().view_rat()),
            _ => false,
        },
        window_bounds(t.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi),
        forall|w: IntIndexedTrace, a: usize, e: Seq<ExactInt>|
            int_trace_wf_spec(w)
                && (a as nat) < int_trace_len_spec(w)
                && e.len() >= int_formula_min_env_spec(source)
                && (sep_tp ==> int_times_in_data_domain_spec(w))
            ==> #[trigger] eval_lia_spec(collapsed, w, a, e) == eval_lia_spec(source, w, a, e),
        forall|w: IntIndexedTrace, a: int, l: int, h: int, e: Seq<int>|
            #[trigger] presburger_eval_affine_query(query, w, a, l, h, e)
                == presburger_eval_formula(collapsed, w, a, l, h, e),
    ensures
        presburger_eval_executable_query(plan.body_spec(), t, i as int, lo, hi,
            env.map_values(|v: ExactInt| v.view_int())) == eval_lia_spec(source, t, i, env),
{
    let w = lemma_int_trace_slice(t, lo, hi);
    let anchor = (i as int - lo) as usize;
    let venv = env.map_values(|v: ExactInt| v.view_int());
    if sep_tp {
        lemma_int_event_times_in_snapshot_slice(t, w, lo, hi);
        lemma_int_event_times_in_snapshot_implies_times_in_data_domain(w);
    }
    assert(eval_lia_spec(collapsed, w, anchor, env) == eval_lia_spec(source, w, anchor, env));

    lemma_int_formula_rebase(source, t, w, i as int, lo, hi, venv);
    assert(presburger_eval_formula(source, t, i as int, lo, hi, venv)
        == eval_lia_spec(source, w, anchor, env));
    lemma_int_formula_window_local(source, t, i, env, plan.past_spec(), plan.future_spec(), lo, hi);
    lemma_lia_affine_query_rebase(query, t, w, i as int, lo, hi, venv);
    assert(presburger_eval_affine_query(query, w, anchor as int, 0, hi - lo, venv)
        == presburger_eval_formula(collapsed, w, anchor as int, 0, hi - lo, venv));
}

#[verifier::spinoff_prover]
proof fn lemma_lia_philly_plan_sound(
    source: IntFormula, collapsed: IntFormula, sep_tp: bool,
    query: LiaQueryPlan, plan: LiaPhillyCollapsedPlan,
)
    requires
        int_formula_intervals_wf_spec(source),
        int_formula_guarded_adom_spec(source),
        plan.wf(),
        plan.requires_times_in_data_domain_spec() == sep_tp,
        plan.body_spec() == LiaExecutableQuery::Affine(query),
        match int_formula_horizon_spec(source) {
            (Some(past), Some(future)) =>
                rat_eq(past, plan.past_spec().view_rat())
                    && rat_eq(future, plan.future_spec().view_rat()),
            _ => false,
        },
        forall|w: IntIndexedTrace, a: usize, e: Seq<ExactInt>|
            int_trace_wf_spec(w)
                && (a as nat) < int_trace_len_spec(w)
                && e.len() >= int_formula_min_env_spec(source)
                && (sep_tp ==> int_times_in_data_domain_spec(w))
            ==> #[trigger] eval_lia_spec(collapsed, w, a, e) == eval_lia_spec(source, w, a, e),
        forall|w: IntIndexedTrace, a: int, l: int, h: int, e: Seq<int>|
            #[trigger] presburger_eval_affine_query(query, w, a, l, h, e)
                == presburger_eval_formula(collapsed, w, a, l, h, e),
    ensures
        forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
            int_trace_wf_spec(t)
                && (i as nat) < int_trace_len_spec(t)
                && env.len() >= int_formula_min_env_spec(source)
                && (plan.requires_times_in_data_domain_spec() ==> int_event_times_in_snapshot_spec(t))
            ==> #[trigger] eval_lia_plan_spec(plan.plan_spec(), t, i, env) == eval_lia_spec(source, t, i, env),
{
    assert forall|t: IntIndexedTrace, i: usize, env: Seq<ExactInt>|
        int_trace_wf_spec(t)
            && (i as nat) < int_trace_len_spec(t)
            && env.len() >= int_formula_min_env_spec(source)
            && (plan.requires_times_in_data_domain_spec() ==> int_event_times_in_snapshot_spec(t))
        implies #[trigger] eval_lia_plan_spec(plan.plan_spec(), t, i, env) == eval_lia_spec(source, t, i, env) by {
        let ctra = plan.plan_spec();
        let past = ctra.past_spec();
        let future = ctra.future_spec();
        let venv = env.map_values(|v: ExactInt| v.view_int());
        if eval_lia_spec(source, t, i, env) {
            lemma_window_exists(t.ts_spec(), i as int, past, future);
            let (lo, hi) = choose|lo: int, hi: int| #[trigger] window_bounds(t.ts_spec(), i as int, past, future, lo, hi);
            lemma_lia_philly_window(source, collapsed, sep_tp, query, ctra, t, i, env, lo, hi);
            assert(presburger_eval_executable_query(ctra.body_spec(), t, i as int, lo, hi, venv));
            assert(eval_lia_plan_spec(ctra, t, i, env));
        }
        if eval_lia_plan_spec(ctra, t, i, env) {
            let (lo, hi) = choose|lo: int, hi: int|
                window_bounds(t.ts_spec(), i as int, past, future, lo, hi)
                && presburger_eval_executable_query(ctra.body_spec(), t, i as int, lo, hi, venv);
            lemma_lia_philly_window(source, collapsed, sep_tp, query, ctra, t, i, env, lo, hi);
        }
    }
}

struct SplitPoly {
    coeff: ExactInt,
    rest: IntPoly,
    has_target: bool,
    constant: Option<ExactInt>,
}

spec fn lia_mentions_target(p: IntPoly, target: usize) -> bool
    decreases p,
{
    match p {
        IntPoly::Const(_) => false,
        IntPoly::Var(v) => v == target,
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) =>
            lia_mentions_target(*l,target) || lia_mentions_target(*r,target),
    }
}

spec fn lia_split_invariant(s: SplitPoly, target: usize) -> bool {
    &&& !lia_mentions_target(s.rest,target)
    &&& !s.has_target ==> s.coeff.view_int() == 0
    &&& s.constant.is_some() ==> !s.has_target
    &&& match s.constant {
        Some(n) => forall|env:Seq<int>| #[trigger] presburger_eval_poly(s.rest,env) == n.view_int(),
        None => true,
    }
}

spec fn lia_split_value(s: SplitPoly, target: usize, env: Seq<int>) -> int {
    s.coeff.view_int()*presburger_env_at(env,target) + presburger_eval_poly(s.rest,env)
}

spec fn lia_poly_structure_refines(source:IntPoly,out:IntPoly) -> bool {
    &&& (forall|d:nat| #[trigger] presburger_poly_env_len(d,out) <= presburger_poly_env_len(d,source))
    &&& (int_poly_is_constant(presburger_poly_binder_view(source)) ==> int_poly_is_constant(presburger_poly_binder_view(out)))
    &&& (forall|m:Seq<bool>| int_poly_no_var_in(presburger_poly_binder_view(source),m)
        ==> #[trigger] int_poly_no_var_in(presburger_poly_binder_view(out),m))
    &&& (forall|m:Seq<bool>| int_poly_linear_in(presburger_poly_binder_view(source),m)
        ==> #[trigger] int_poly_linear_in(presburger_poly_binder_view(out),m))
}

proof fn lemma_lia_poly_shape_binary(op:PolyOp,p:IntPoly,q:IntPoly,r:IntPoly,s:IntPoly)
    requires lia_poly_structure_refines(p,r), lia_poly_structure_refines(q,s),
    ensures lia_poly_structure_refines(op.poly_op_spec(p,q),op.poly_op_spec(r,s)),
{
    let source = op.poly_op_spec(p,q);
    let out = op.poly_op_spec(r,s);
    let vp = presburger_poly_binder_view(p);
    let vq = presburger_poly_binder_view(q);
    let vr = presburger_poly_binder_view(r);
    let vs = presburger_poly_binder_view(s);
    reveal_with_fuel(presburger_poly_binder_view,2);
    assert forall|d:nat| #[trigger] presburger_poly_env_len(d,out) <= presburger_poly_env_len(d,source) by {
        assert(presburger_poly_env_len(d,r) <= presburger_poly_env_len(d,p));
        assert(presburger_poly_env_len(d,s) <= presburger_poly_env_len(d,q));
    }
    assert forall|m:Seq<bool>| int_poly_no_var_in(presburger_poly_binder_view(source),m)
        implies #[trigger] int_poly_no_var_in(presburger_poly_binder_view(out),m) by {
        assert(int_poly_no_var_in(vp,m) && int_poly_no_var_in(vq,m));
        assert(int_poly_no_var_in(vr,m) && int_poly_no_var_in(vs,m));
    }
    assert forall|m:Seq<bool>| int_poly_linear_in(presburger_poly_binder_view(source),m)
        implies #[trigger] int_poly_linear_in(presburger_poly_binder_view(out),m) by {
        match op {
            PolyOp::Add | PolyOp::Sub => {
                assert(int_poly_linear_in(vp,m) && int_poly_linear_in(vq,m));
                assert(int_poly_linear_in(vr,m) && int_poly_linear_in(vs,m));
            },
            PolyOp::Mul => {
                if int_poly_no_var_in(vp,m) && int_poly_no_var_in(vq,m) {
                    assert(int_poly_no_var_in(vr,m) && int_poly_no_var_in(vs,m));
                } else if int_poly_is_constant(vp) && int_poly_linear_in(vq,m) {
                    assert(int_poly_is_constant(vr) && int_poly_linear_in(vs,m));
                } else {
                    assert(int_poly_is_constant(vq) && int_poly_linear_in(vp,m));
                    assert(int_poly_is_constant(vs) && int_poly_linear_in(vr,m));
                }
            },
        }
    }
}

proof fn lemma_lia_const_shape(source:IntPoly,literal:ExactInt)
    requires int_poly_is_constant(presburger_poly_binder_view(source)),
    ensures lia_poly_structure_refines(source,IntPoly::Const(literal)),
{
}

proof fn lemma_lia_binary_swap_shape(p:IntPoly,q:IntPoly)
    ensures lia_poly_structure_refines(IntPoly::Mul(Box::new(p),Box::new(q)),IntPoly::Mul(Box::new(q),Box::new(p))),
{
}

proof fn lemma_lia_shape_trans(source:IntPoly,middle:IntPoly,out:IntPoly)
    requires lia_poly_structure_refines(source,middle), lia_poly_structure_refines(middle,out),
    ensures lia_poly_structure_refines(source,out),
{
    assert forall|d:nat| #[trigger] presburger_poly_env_len(d,out) <= presburger_poly_env_len(d,source) by {
        assert(presburger_poly_env_len(d,middle) <= presburger_poly_env_len(d,source));
    }
    assert forall|m:Seq<bool>| int_poly_no_var_in(presburger_poly_binder_view(source),m)
        implies #[trigger] int_poly_no_var_in(presburger_poly_binder_view(out),m) by {
        assert(int_poly_no_var_in(presburger_poly_binder_view(middle),m));
    }
    assert forall|m:Seq<bool>| int_poly_linear_in(presburger_poly_binder_view(source),m)
        implies #[trigger] int_poly_linear_in(presburger_poly_binder_view(out),m) by {
        assert(int_poly_linear_in(presburger_poly_binder_view(middle),m));
    }
}

proof fn lemma_lia_mentioned_target_width(p:IntPoly,depth:nat,target:usize)
    requires lia_mentions_target(p,target),
    ensures presburger_poly_env_len(depth,IntPoly::Var(target)) <= presburger_poly_env_len(depth,p),
    decreases p,
{
    match p {
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
            if lia_mentions_target(*l,target) { lemma_lia_mentioned_target_width(*l,depth,target); }
            else { lemma_lia_mentioned_target_width(*r,depth,target); }
        },
        _ => {},
    }
}

spec fn lia_split_agrees(s: SplitPoly, f: IntPoly, target: usize) -> bool {
    &&& s.has_target == lia_mentions_target(f,target)
    &&& s.constant.is_some() == int_poly_is_constant(presburger_poly_binder_view(f))
    &&& lia_poly_structure_refines(f,s.rest)
    &&& forall|env: Seq<int>| #[trigger] lia_split_value(s,target,env) == presburger_eval_poly(f,env)
}

fn lia_split_literal(n: &ExactInt, Ghost(target): Ghost<usize>) -> (out: SplitPoly)
    ensures lia_split_invariant(out,target), lia_split_agrees(out,IntPoly::Const(*n),target),
{
    let out = SplitPoly {
        coeff: ExactInt::zero(),
        rest: IntPoly::Const(n.clone_int()),
        has_target: false,
        constant: Some(n.clone_int()),
    };
    proof {
        assert forall|env: Seq<int>| #[trigger] presburger_eval_poly(out.rest,env) == n.view_int() by {};
        assert forall|env: Seq<int>| #[trigger] lia_split_value(out,target,env)
            == presburger_eval_poly(IntPoly::Const(*n),env) by {};
    }
    out
}

fn lia_split_variable(v: usize, target: usize) -> (out: SplitPoly)
    ensures lia_split_invariant(out,target), lia_split_agrees(out,IntPoly::Var(v),target),
{
    let out = if v == target {
        SplitPoly { coeff: ExactInt::one(), rest: int_const(0), has_target:true, constant:None }
    } else {
        SplitPoly { coeff: ExactInt::zero(), rest: IntPoly::Var(v), has_target:false, constant:None }
    };
    assert forall|env: Seq<int>| #[trigger] lia_split_value(out,target,env)
        == presburger_eval_poly(IntPoly::Var(v),env) by {
        if v == target {
            assert(presburger_eval_poly(out.rest,env) == 0);
        }
    }
    out
}

proof fn lemma_lia_no_vars_implies_linear(p:IntPolyLinearityView,mask:Seq<bool>)
    requires int_poly_no_var_in(p,mask),
    ensures int_poly_linear_in(p,mask),
    decreases p,
{
    if let IntPolyLinearityView::AddOrSub(a,b) = p {
        lemma_lia_no_vars_implies_linear(*a,mask);
        lemma_lia_no_vars_implies_linear(*b,mask);
    }
}

proof fn lemma_lia_const_no_vars(p:IntPolyLinearityView,mask:Seq<bool>)
    requires int_poly_is_constant(p),
    ensures int_poly_no_var_in(p,mask),
    decreases p,
{
    match p {
        IntPolyLinearityView::AddOrSub(a,b) | IntPolyLinearityView::Mul(a,b) => {
            lemma_lia_const_no_vars(*a,mask);
            lemma_lia_const_no_vars(*b,mask);
        },
        _ => {},
    }
}

proof fn lemma_lia_poly_linear_children(op:PolyOp,p:IntPoly,q:IntPoly,mask:Seq<bool>)
    requires int_poly_linear_in(presburger_poly_binder_view(op.poly_op_spec(p,q)),mask),
    ensures int_poly_linear_in(presburger_poly_binder_view(p),mask),
        int_poly_linear_in(presburger_poly_binder_view(q),mask),
{
    let l = presburger_poly_binder_view(p);
    let r = presburger_poly_binder_view(q);
    match op {
        PolyOp::Add | PolyOp::Sub => {},
        PolyOp::Mul => {
            if int_poly_is_constant(l) { lemma_lia_const_no_vars(l,mask); }
            if int_poly_is_constant(r) { lemma_lia_const_no_vars(r,mask); }
            if int_poly_no_var_in(l,mask) { lemma_lia_no_vars_implies_linear(l,mask); }
            if int_poly_no_var_in(r,mask) { lemma_lia_no_vars_implies_linear(r,mask); }
        },
    }
}

proof fn lemma_lia_poly_target_is_masked(p:IntPoly,target:usize,mask:Seq<bool>)
    requires lia_mentions_target(p,target), is_ex_z_index(mask,target),
    ensures !int_poly_no_var_in(presburger_poly_binder_view(p),mask),
    decreases p,
{
    match p {
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
            if lia_mentions_target(*l,target) {
                lemma_lia_poly_target_is_masked(*l,target,mask);
            } else {
                lemma_lia_poly_target_is_masked(*r,target,mask);
            }
        },
        _ => {},
    }
}

spec fn lia_poly_linear_models(values:Seq<IntPoly>,mask:Seq<bool>) -> bool {
    forall|j:int| 0 <= j < values.len() ==> #[trigger] int_poly_linear_in(presburger_poly_binder_view(values[j]),mask)
}

proof fn lemma_lia_affine_finish_linearity(work:Seq<LiaAffineSource>, values:Seq<IntPoly>, result:Seq<IntPoly>, mask:Seq<bool>)
    requires lia_affine_finish(work,values) == Some(result), lia_poly_linear_models(result,mask),
    ensures lia_poly_linear_models(values,mask),
    decreases work.len(),
{
    if work.len() == 0 { assert(values == result); }
    else {
        let rest = work.drop_last();
        match work.last() {
            LiaAffineSource::Visit(p) => {
                let new = values.push(*p);
                lemma_lia_affine_finish_linearity(rest,new,result,mask);
                assert forall|j:int| 0 <= j < values.len() implies #[trigger]
                    int_poly_linear_in(presburger_poly_binder_view(values[j]),mask) by {
                    assert(values[j] == new[j]);
                }
            },
            LiaAffineSource::Join(op) => {
                assert(values.len() >= 2);
                let l = values[values.len() as int-2];
                let r = values.last();
                let new = values.drop_last().drop_last().push(op.poly_op_spec(l,r));
                lemma_lia_affine_finish_linearity(rest,new,result,mask);
                assert(int_poly_linear_in(presburger_poly_binder_view(new[new.len() as int-1]),mask));
                lemma_lia_poly_linear_children(op,l,r,mask);
                assert forall|j:int| 0 <= j < values.len() implies #[trigger]
                    int_poly_linear_in(presburger_poly_binder_view(values[j]),mask) by {
                    if j < values.len() as int-2 {
                        assert(values[j] == new[j]);
                    } else if j == values.len() as int-2 {
                        assert(values[j] == l);
                    } else { assert(values[j] == r); }
                }
            },
        }
    }
}

spec fn lia_poly_nonlinear_in_target(p:IntPoly,target:usize) -> bool {
    forall|mask:Seq<bool>| is_ex_z_index(mask,target) ==>
        !#[trigger] int_poly_linear_in(presburger_poly_binder_view(p),mask)
}

#[verifier::spinoff_prover]
fn lia_split_join(
    op: PolyOp, a: SplitPoly, b: SplitPoly,
    Ghost(p): Ghost<IntPoly>, Ghost(q): Ghost<IntPoly>, Ghost(target): Ghost<usize>,
) -> (res: Result<SplitPoly, LiaPhillyRqcError>)
    requires
        lia_split_invariant(a,target), lia_split_invariant(b,target),
        lia_split_agrees(a,p,target), lia_split_agrees(b,q,target),
    ensures
        match res {
            Ok(out) => lia_split_invariant(out,target)
                && lia_split_agrees(out,op.poly_op_spec(p,q),target),
            Err(err) => err == LiaPhillyRqcError::NonLinearExZTarget
                && lia_poly_nonlinear_in_target(op.poly_op_spec(p,q),target),
        },
{
    let has_target = a.has_target || b.has_target;
    let constant = match (&a.constant,&b.constant) {
        (Some(c),Some(d)) => Some(op.exact(c,d)),
        _ => None,
    };
    let ghost ca = a.constant;
    let ghost cb = b.constant;
    let (coeff,rest) = match op {
        PolyOp::Add | PolyOp::Sub => (op.exact(&a.coeff,&b.coeff), op.apply(a.rest,b.rest)),
        PolyOp::Mul if !has_target => (ExactInt::zero(), op.apply(a.rest,b.rest)),
        PolyOp::Mul => {
            let (literal, other_coeff, other_rest) = if let Some(k) = a.constant {
                (k,b.coeff,b.rest)
            } else if let Some(k) = b.constant {
                (k,a.coeff,a.rest)
            } else {
                proof {
                    let source = op.poly_op_spec(p,q);
                    assert forall|mask:Seq<bool>| is_ex_z_index(mask,target) implies
                        !#[trigger] int_poly_linear_in(presburger_poly_binder_view(source),mask) by {
                        if a.has_target { lemma_lia_poly_target_is_masked(p,target,mask); }
                        else { lemma_lia_poly_target_is_masked(q,target,mask); }
                        assert(!int_poly_is_constant(presburger_poly_binder_view(p)));
                        assert(!int_poly_is_constant(presburger_poly_binder_view(q)));
                    }
                }
                return Err(LiaPhillyRqcError::NonLinearExZTarget);
            };
            let coeff = literal.mul(&other_coeff);
            (coeff,op.apply(IntPoly::Const(literal),other_rest))
        },
    };
    let out = SplitPoly { coeff,rest,has_target,constant };
    proof {
        reveal_with_fuel(presburger_eval_poly,3);
        assert forall|env: Seq<int>| #[trigger] lia_split_value(out,target,env)
            == presburger_eval_poly(op.poly_op_spec(p,q),env) by {
            let x = presburger_env_at(env,target);
            let u = a.coeff.view_int();
            let v = b.coeff.view_int();
            let s = presburger_eval_poly(a.rest,env);
            let t = presburger_eval_poly(b.rest,env);
            assert(presburger_eval_poly(p,env) == u*x+s) by { assert(lia_split_value(a,target,env) == presburger_eval_poly(p,env)); }
            assert(presburger_eval_poly(q,env) == v*x+t) by { assert(lia_split_value(b,target,env) == presburger_eval_poly(q,env)); }
            match op {
                PolyOp::Add => assert((u+v)*x+s+t == (u*x+s)+(v*x+t)) by (nonlinear_arith),
                PolyOp::Sub => assert((u-v)*x+s-t == (u*x+s)-(v*x+t)) by (nonlinear_arith),
                PolyOp::Mul if !has_target => assert(u == 0 && v == 0),
                PolyOp::Mul => {
                    if let Some(k) = a.constant {
                        assert(s == k.view_int() && u == 0);
                        assert((s*v)*x+s*t == s*(v*x+t)) by (nonlinear_arith);
                    } else if let Some(k) = b.constant {
                        assert(t == k.view_int() && v == 0);
                        assert((t*u)*x+t*s == (u*x+s)*t) by (nonlinear_arith);
                    }
                },
            }
        }
        if let Some(ref n) = out.constant {
            assert forall|env:Seq<int>| #[trigger] presburger_eval_poly(out.rest,env) == n.view_int() by {
                assert(presburger_eval_poly(a.rest,env) == a.constant.unwrap().view_int());
                assert(presburger_eval_poly(b.rest,env) == b.constant.unwrap().view_int());
            }
        }
    }
    proof {
        let src = op.poly_op_spec(p,q);
        match op {
            PolyOp::Add | PolyOp::Sub => lemma_lia_poly_shape_binary(op,p,q,a.rest,b.rest),
            PolyOp::Mul if !has_target => lemma_lia_poly_shape_binary(op,p,q,a.rest,b.rest),
            PolyOp::Mul => {
                if let Some(k) = ca {
                    lemma_lia_const_shape(p,k);
                    lemma_lia_poly_shape_binary(op,p,q,IntPoly::Const(k),b.rest);
                } else if let Some(k) = cb {
                    lemma_lia_binary_swap_shape(p,q);
                    lemma_lia_const_shape(q,k);
                    lemma_lia_poly_shape_binary(op,q,p,IntPoly::Const(k),a.rest);
                    lemma_lia_shape_trans(src,op.poly_op_spec(q,p),out.rest);
                }
            },
        }
        reveal_with_fuel(lia_mentions_target,2);
        assert(!lia_mentions_target(out.rest,target));
        assert(out.has_target == lia_mentions_target(op.poly_op_spec(p,q),target));
        assert(out.has_target || out.coeff.view_int() == 0);
        assert(out.constant.is_some() ==> !out.has_target);
    }
    Ok(out)
}

spec fn lia_split_stack_valid(values: Seq<SplitPoly>, sources: Seq<IntPoly>, target: usize) -> bool {
    &&& values.len() == sources.len()
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger] lia_split_invariant(values[k],target)
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger] lia_split_agrees(values[k],sources[k],target)
}

proof fn lemma_lia_split_stack_push(values: Seq<SplitPoly>, sources: Seq<IntPoly>, out: SplitPoly, p: IntPoly, target: usize)
    requires lia_split_stack_valid(values,sources,target), lia_split_invariant(out,target), lia_split_agrees(out,p,target),
    ensures lia_split_stack_valid(values.push(out),sources.push(p),target),
{
}

#[verifier::spinoff_prover]
fn split_target_poly(poly: &IntPoly, target: usize) -> (res: Result<SplitPoly, LiaPhillyRqcError>)
    ensures
        match res {
            Ok(out) => lia_split_invariant(out,target) && lia_split_agrees(out,*poly,target),
            Err(err) => err == LiaPhillyRqcError::NonLinearExZTarget && lia_poly_nonlinear_in_target(*poly,target),
        },
{
    let mut pending = Vec::new();
    let mut values: Vec<SplitPoly> = Vec::new();
    let ghost mut sources: Seq<IntPoly> = Seq::empty();
    proof {
        lemma_lia_affine_push(pending@,sources,LiaAffineSource::Visit(poly));
        assert(sources.push(*poly) =~= seq![*poly]);
    }
    pending.push(LiaAffineSource::Visit(poly));
    while pending.len() > 0
        invariant
            lia_split_stack_valid(values@,sources,target),
            lia_affine_finish(pending@,sources) == Some(seq![*poly]),
        decreases lia_affine_remaining(pending@),
    {
        let ghost prior_work = pending@;
        let ghost prior_values = values@;
        let ghost prior_source = sources;
        let step = pending.pop().unwrap();
        let ghost rest = pending@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_affine_push(rest,sources,step);
        }
        match step {
            LiaAffineSource::Visit(IntPoly::Const(c)) => {
                let out = lia_split_literal(c,Ghost(target));
                proof {
                    let p = IntPoly::Const(*c);
                    lemma_lia_split_stack_push(values@,sources,out,p,target);
                    sources = sources.push(p);
                }
                values.push(out);
            },
            LiaAffineSource::Visit(IntPoly::Var(v)) => {
                let out = lia_split_variable(*v,target);
                proof {
                    let p = IntPoly::Var(*v);
                    lemma_lia_split_stack_push(values@,sources,out,p,target);
                    sources = sources.push(p);
                }
                values.push(out);
            },
            LiaAffineSource::Visit(p) => {
                let (op, l, r) = match p {
                    IntPoly::Add(l,r) => (PolyOp::Add,&**l,&**r),
                    IntPoly::Sub(l,r) => (PolyOp::Sub,&**l,&**r),
                    IntPoly::Mul(l,r) => (PolyOp::Mul,&**l,&**r),
                    _ => unreachable!(),
                };
                let join = LiaAffineSource::Join(op);
                let left = LiaAffineSource::Visit(l);
                let right = LiaAffineSource::Visit(r);
                proof {
                    let j = rest.push(join);
                    let rr = j.push(right);
                    lemma_lia_affine_push(rest,sources.push(*l).push(*r),join);
                    lemma_lia_affine_push(j,sources.push(*l),right);
                    lemma_lia_affine_push(rr,sources,left);
                    assert(sources.push(*l).push(*r).drop_last() =~= sources.push(*l));
                    assert(sources.push(*l).drop_last() =~= sources);
                    assert(sources.push(*l).push(*r)[sources.len() as int] == *l);
                    assert(op.poly_op_spec(*l,*r) == *p);
                }
                pending.push(join);
                pending.push(right);
                pending.push(left);
            },
            LiaAffineSource::Join(op) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                let ghost p = sources[sources.len() as int - 2];
                let ghost q = sources.last();
                assert(lia_split_agrees(a,p,target) && lia_split_agrees(b,q,target));
                assert(lia_split_invariant(a,target) && lia_split_invariant(b,target));
                let out = match lia_split_join(op,a,b,Ghost(p),Ghost(q),Ghost(target)) {
                    Ok(out) => out,
                    Err(err) => {
                        proof {
                            let op_term = op.poly_op_spec(p,q);
                            let remains = sources.drop_last().drop_last().push(op_term);
                            assert(lia_affine_finish(rest,remains) == Some(seq![*poly]));
                            assert forall|mask:Seq<bool>| is_ex_z_index(mask,target) implies
                                !#[trigger] int_poly_linear_in(presburger_poly_binder_view(*poly),mask) by {
                                if int_poly_linear_in(presburger_poly_binder_view(*poly),mask) {
                                    let root = seq![*poly];
                                    assert(lia_poly_linear_models(root,mask));
                                    lemma_lia_affine_finish_linearity(rest,remains,root,mask);
                                    assert(remains.last() == op_term);
                                    assert(int_poly_linear_in(presburger_poly_binder_view(remains[remains.len() as int-1]),mask));
                                    assert(!int_poly_linear_in(presburger_poly_binder_view(op_term),mask));
                                }
                            }
                        }
                        return Err(err);
                    },
                };
                proof {
                    sources = sources.drop_last().drop_last();
                    assert forall|k: int| 0 <= k < values@.len() implies
                        #[trigger] lia_split_agrees(values@[k],sources[k],target) by {
                        assert(values@[k] == prior_values[k] && sources[k] == prior_source[k]);
                        assert(lia_split_agrees(prior_values[k],prior_source[k],target));
                    }
                    assert forall|k: int| 0 <= k < values@.len() implies #[trigger] lia_split_invariant(values@[k],target) by {
                        assert(values@[k] == prior_values[k]);
                    }
                    lemma_lia_split_stack_push(values@,sources,out,op.poly_op_spec(p,q),target);
                    sources = sources.push(op.poly_op_spec(p,q));
                }
                values.push(out);
            },
        }
    }
    assert(values@.len() == 1 && lia_split_agrees(values@[0],*poly,target));
    Ok(values.pop().unwrap())
}

spec fn lia_atom_difference(a: IntArithAtom, env: Seq<int>) -> int {
    match a {
        IntArithAtom::Cmp { lhs,rhs,.. } => presburger_eval_poly(lhs,env) - presburger_eval_poly(rhs,env),
        IntArithAtom::Congr { expr,.. } => presburger_eval_poly(expr,env),
    }
}

spec fn lia_atom_polynomial(atom:IntArithAtom) -> IntPoly {
    match atom {
        IntArithAtom::Cmp {lhs,rhs,..} => IntPoly::Sub(Box::new(lhs),Box::new(rhs)),
        IntArithAtom::Congr {expr,..} => expr,
    }
}

proof fn lemma_lia_atom_poly_model(atom:IntArithAtom,d:nat,mask:Seq<bool>)
    ensures presburger_atom_env_len(d,atom) == presburger_poly_env_len(d,lia_atom_polynomial(atom)),
        linear_in_ex_z_view(presburger_atom_binder_view(atom),mask)
            == int_poly_linear_in(presburger_poly_binder_view(lia_atom_polynomial(atom)),mask),
{
    match atom {
        IntArithAtom::Cmp { .. } | IntArithAtom::Congr { .. } => {},
    }
}

spec fn lia_atom_nonlinear_in_target(atom:IntArithAtom,target:usize) -> bool {
    forall|mask:Seq<bool>| is_ex_z_index(mask,target) ==>
        !#[trigger] linear_in_ex_z_view(presburger_atom_binder_view(atom),mask)
}

fn split_target_atom(
    atom: &IntArithAtom,
    target: usize,
) -> (res: Result<(ExactInt, IntPoly), LiaPhillyRqcError>)
    ensures
        match res {
            Ok((coeff,rest)) => !lia_mentions_target(rest,target)
                && lia_poly_structure_refines(lia_atom_polynomial(*atom),rest)
                && (coeff.view_int() != 0 ==> lia_mentions_target(lia_atom_polynomial(*atom),target))
                && (forall|env:Seq<int>| #[trigger] lia_atom_difference(*atom,env)
                    == coeff.view_int()*presburger_env_at(env,target) + presburger_eval_poly(rest,env)),
            Err(err) => err == LiaPhillyRqcError::NonLinearExZTarget && lia_atom_nonlinear_in_target(*atom,target),
        },
{
    match atom {
        IntArithAtom::Cmp { lhs, rhs, .. } => {
            let l = match split_target_poly(lhs,target) {
                Ok(s) => s,
                Err(error) => {
                    assert forall|mask:Seq<bool>| is_ex_z_index(mask,target) implies
                        !#[trigger] linear_in_ex_z_view(presburger_atom_binder_view(*atom),mask) by {
                        assert(!int_poly_linear_in(presburger_poly_binder_view(*lhs),mask));
                    }
                    return Err(error);
                },
            };
            let r = match split_target_poly(rhs,target) {
                Ok(s) => s,
                Err(error) => {
                    assert forall|mask:Seq<bool>| is_ex_z_index(mask,target) implies
                        !#[trigger] linear_in_ex_z_view(presburger_atom_binder_view(*atom),mask) by {
                        assert(!int_poly_linear_in(presburger_poly_binder_view(*rhs),mask));
                    }
                    return Err(error);
                },
            };
            let coeff = l.coeff.sub(&r.coeff);
            let rest = PolyOp::Sub.apply(l.rest,r.rest);
            proof {
                lemma_lia_poly_shape_binary(PolyOp::Sub,*lhs,*rhs,l.rest,r.rest);
                assert(lia_atom_polynomial(*atom) == PolyOp::Sub.poly_op_spec(*lhs,*rhs));
                assert(coeff.view_int() != 0 ==> lia_mentions_target(lia_atom_polynomial(*atom),target));
                assert forall|env:Seq<int>| #[trigger] lia_atom_difference(*atom,env)
                    == coeff.view_int()*presburger_env_at(env,target) + presburger_eval_poly(rest,env) by {
                    let a = l.coeff.view_int();
                    let b = r.coeff.view_int();
                    let z = presburger_env_at(env,target);
                    assert(presburger_eval_poly(*lhs,env) == lia_split_value(l,target,env));
                    assert(presburger_eval_poly(*rhs,env) == lia_split_value(r,target,env));
                    assert((a-b)*z == a*z-b*z) by (nonlinear_arith);
                }
            }
            Ok((coeff,rest))
        },
        IntArithAtom::Congr { expr, .. } => {
            let split = match split_target_poly(expr,target) {
                Ok(s) => s,
                Err(error) => {
                    assert forall|mask:Seq<bool>| is_ex_z_index(mask,target) implies
                        !#[trigger] linear_in_ex_z_view(presburger_atom_binder_view(*atom),mask) by {
                        assert(!int_poly_linear_in(presburger_poly_binder_view(*expr),mask));
                    }
                    return Err(error);
                },
            };
            assert forall|env:Seq<int>| #[trigger] lia_atom_difference(*atom,env)
                == split.coeff.view_int()*presburger_env_at(env,target) + presburger_eval_poly(split.rest,env) by {
                assert(presburger_eval_poly(*expr,env) == lia_split_value(split,target,env));
            }
            Ok((split.coeff,split.rest))
        },
    }
}

proof fn lemma_lia_target_unused(p: IntPoly, target: usize, env: Seq<int>, v: int)
    requires target < env.len(), !lia_mentions_target(p,target),
    ensures presburger_eval_poly(p,env.update(target as int,v)) == presburger_eval_poly(p,env),
    decreases p,
{
    match p {
        IntPoly::Var(i) => {
            if i < env.len() {
                assert(env.update(target as int,v)[i as int] == env[i as int]);
            }
        },
        IntPoly::Add(l,r) | IntPoly::Sub(l,r) | IntPoly::Mul(l,r) => {
            lemma_lia_target_unused(*l,target,env,v);
            lemma_lia_target_unused(*r,target,env,v);
        },
        _ => {},
    }
}

spec fn lia_target_atom_coefficient(atom: IntArithAtom, target: usize) -> int {
    let zero = Seq::new(target as nat+1, |i:int| 0int);
    lia_atom_difference(atom,zero.update(target as int,1)) - lia_atom_difference(atom,zero)
}

proof fn lemma_lia_split_coefficient(atom: IntArithAtom, target: usize, coefficient: int, rest: IntPoly)
    requires
        !lia_mentions_target(rest,target),
        forall|env:Seq<int>| #[trigger] lia_atom_difference(atom,env)
            == coefficient*presburger_env_at(env,target) + presburger_eval_poly(rest,env),
    ensures coefficient == lia_target_atom_coefficient(atom,target),
{
    let zero = Seq::new(target as nat+1, |i:int| 0int);
    let point = zero.update(target as int,1);
    lemma_lia_target_unused(rest,target,zero,1);
    assert(presburger_env_at(zero,target) == 0);
    assert(presburger_env_at(point,target) == 1);
    assert(lia_atom_difference(atom,zero) == presburger_eval_poly(rest,zero));
    assert(lia_atom_difference(atom,point) == coefficient + presburger_eval_poly(rest,point));
}

spec fn lia_atom_scaling_admitted(atom: IntArithAtom, target: usize, lcm: usize) -> bool {
    let coeff = lia_target_atom_coefficient(atom,target);
    let abs = if coeff < 0 { -coeff } else { coeff };
    lcm > 0 && (coeff == 0 || lcm as int % abs == 0) && presburger_atom_moduli_valid(atom)
}

spec fn lia_unit_atom_rest(expr:IntPoly,target:usize) -> Option<IntPoly> {
    match expr {
        IntPoly::Add(var,rest) => if *var == IntPoly::Var(target) && !lia_mentions_target(*rest,target) {
            Some(*rest)
        } else { None },
        _ => None,
    }
}

spec fn lia_unit_atom_ready(atom:IntArithAtom,target:usize,period:int) -> bool {
    match atom {
        IntArithAtom::Cmp {lhs,rhs,..} =>
            (!lia_mentions_target(lhs,target) && !lia_mentions_target(rhs,target)) ||
            (lia_unit_atom_rest(lhs,target).is_some()
                && match rhs { IntPoly::Const(c) => c.view_int() == 0, _ => false }),
        IntArithAtom::Congr {expr,modulus,..} =>
            !lia_mentions_target(expr,target) ||
            ((expr == IntPoly::Var(target) || lia_unit_atom_rest(expr,target).is_some()) && modulus > 0 && period % modulus as int == 0),
    }
}

spec fn lia_atom_cut(atom:IntArithAtom,target:usize,env:Seq<int>) -> Option<int> {
    match atom {
        IntArithAtom::Cmp {lhs,..} => match lia_unit_atom_rest(lhs,target) {
            Some(p) => Some(-presburger_eval_poly(p,env)), None => None,
        },
        _ => None,
    }
}

proof fn lemma_lia_atom_periodic(atom:IntArithAtom,target:usize,period:int,env:Seq<int>,x:int,y:int)
    requires target < env.len(), period > 0, lia_unit_atom_ready(atom,target,period),
        x % period == y % period,
        match lia_atom_cut(atom,target,env) {
            Some(cut) => (x < cut) == (y < cut) && (x == cut) == (y == cut),
            None => true,
        },
    ensures
        presburger_eval_atom(atom,env.update(target as int,x)) ==
            presburger_eval_atom(atom,env.update(target as int,y)),
{
    let gx = env.update(target as int,x);
    let gy = env.update(target as int,y);
    assert(presburger_env_at(gx,target) == x && presburger_env_at(gy,target) == y);
    match atom {
        IntArithAtom::Cmp { op,lhs,rhs } => {
            if !lia_mentions_target(lhs,target) && !lia_mentions_target(rhs,target) {
                lemma_lia_target_unused(lhs,target,env,x);
                lemma_lia_target_unused(lhs,target,env,y);
                lemma_lia_target_unused(rhs,target,env,x);
                lemma_lia_target_unused(rhs,target,env,y);
            } else {
                let rest = lia_unit_atom_rest(lhs,target).unwrap();
                lemma_lia_target_unused(rest,target,env,x);
                lemma_lia_target_unused(rest,target,env,y);
                let g = presburger_eval_poly(rest,env);
                lemma_unit_cut_order_invariant(op,x,y,g);
                reveal_with_fuel(presburger_eval_poly,2);
                assert(presburger_eval_poly(lhs,gx) == x+g);
                assert(presburger_eval_poly(lhs,gy) == y+g);
            }
        },
        IntArithAtom::Congr {expr,modulus,rem} => {
            if !lia_mentions_target(expr,target) {
                lemma_lia_target_unused(expr,target,env,x);
                lemma_lia_target_unused(expr,target,env,y);
            } else {
                let m = modulus as int;
                let g = if expr == IntPoly::Var(target) { 0int } else {
                    let rest = lia_unit_atom_rest(expr,target).unwrap();
                    lemma_lia_target_unused(rest,target,env,x);
                    lemma_lia_target_unused(rest,target,env,y);
                    presburger_eval_poly(rest,env)
                };
                let q = period / m;
                lemma_fundamental_div_mod(period,m);
                assert(period == m*q);
                assert(q > 0) by (nonlinear_arith) requires period == m*q, period > 0, m > 0;
                lemma_period_multiple_mod_invariant(x,y,m,period,q);
                lemma_mod_equivalence(x,y,m);
                lemma_mod_equivalence(x+g,y+g,m);
                reveal_with_fuel(presburger_eval_poly,2);
                assert(presburger_eval_poly(expr,gx) == x+g);
                assert(presburger_eval_poly(expr,gy) == y+g);
            }
        },
    }
}

#[verifier::spinoff_prover]
fn lia_scale_target_atom(
    atom: &IntArithAtom, target: usize, lcm: usize, period: usize,
) -> (res: Result<(IntFormula, usize), LiaPhillyRqcError>)
    ensures
        match res {
            Ok((IntFormula::Atom(out),factor)) =>
                (factor == period || period_within_budget_spec(factor))
                && (period > 0 ==> factor > 0 && factor as int % period as int == 0)
                && (presburger_atom_moduli_valid(*atom) ==> presburger_atom_moduli_valid(out))
                && lia_unit_atom_ready(out,target,factor as int)
                && (forall|d:nat| #[trigger] presburger_atom_env_len(d,out) <= presburger_atom_env_len(d,*atom))
                && (forall|mask:Seq<bool>| linear_in_ex_z_view(presburger_atom_binder_view(*atom),mask)
                    ==> #[trigger] linear_in_ex_z_view(presburger_atom_binder_view(out),mask))
                && (lia_atom_scaling_admitted(*atom,target,lcm) ==> forall|env:Seq<int>|
                    target < env.len() ==> #[trigger] presburger_eval_atom(
                        out,env.update(target as int,lcm as int*presburger_env_at(env,target)))
                        == presburger_eval_atom(*atom,env)),
            Ok(_) => false,
            Err(error) => matches!(error, LiaPhillyRqcError::PeriodOverflow | LiaPhillyRqcError::NonLinearExZTarget)
                && (error == LiaPhillyRqcError::NonLinearExZTarget ==> lia_atom_nonlinear_in_target(*atom,target)),
        },
{
    let (coeff,rest) = match split_target_atom(atom,target) {
        Ok(pair) => pair,
        Err(error) => return Err(error),
    };
    let negative = coeff.is_negative();
    let zero = coeff.is_zero();
    let q = if zero {
        1
    } else {
        let abs = match coefficient_abs(&coeff) {
            Ok(n) => n,
            Err(error) => return Err(error),
        };
        let q = lcm / abs;
        proof {
            let c = coeff.view_int();
            lemma_fundamental_div_mod(lcm as int,abs as int);
            lemma_lia_split_coefficient(*atom,target,c,rest);
            if lia_atom_scaling_admitted(*atom,target,lcm) {
                assert(lcm as int == (q as int)*(abs as int)) by (nonlinear_arith)
                    requires lcm as int == abs as int*(q as int)+(lcm as int % abs as int),
                        lcm as int % abs as int == 0;
                assert(q > 0) by (nonlinear_arith) requires lcm > 0, lcm as int == (q as int)*(abs as int);
            }
        }
        q
    };
    let factor = ExactInt::from_i128(if negative { -(q as i128) } else { q as i128 });
    let ghost source = lia_atom_polynomial(*atom);
    let expr = if zero {
        rest
    } else {
        let constant = IntPoly::Const(factor.clone_int());
        let scaled_rest = PolyOp::Mul.apply(constant,rest);
        assert(!lia_mentions_target(constant,target));
        assert(!lia_mentions_target(rest,target));
        assert(!lia_mentions_target(scaled_rest,target));
        let out = PolyOp::Add.apply(IntPoly::Var(target),scaled_rest);
        assert(lia_unit_atom_rest(out,target) == Some(scaled_rest));
        proof {
            assert(lia_mentions_target(source,target));
            assert forall|d:nat| #[trigger] presburger_poly_env_len(d,out) <= presburger_poly_env_len(d,source) by {
                lemma_lia_mentioned_target_width(source,d,target);
                assert(presburger_poly_env_len(d,rest) <= presburger_poly_env_len(d,source));
                reveal_with_fuel(presburger_poly_env_len,3);
            }
            assert forall|mask:Seq<bool>| int_poly_linear_in(presburger_poly_binder_view(source),mask) implies
                #[trigger] int_poly_linear_in(presburger_poly_binder_view(out),mask) by {
                assert(int_poly_linear_in(presburger_poly_binder_view(rest),mask));
                reveal_with_fuel(presburger_poly_binder_view,3);
                reveal_with_fuel(int_poly_linear_in,3);
            }
        }
        out
    };
    let mut new_period = period;
    let out = match atom {
        IntArithAtom::Cmp { op,.. } => {
            let rhs = int_const(0);
            let out = IntArithAtom::Cmp { op:scaled_cmp_op(negative,*op), lhs:expr, rhs };
            proof {
                assert(if zero { !lia_mentions_target(expr,target) } else { lia_unit_atom_rest(expr,target).is_some() });
                assert(lia_unit_atom_ready(out,target,new_period as int));
            }
            out
        },
        IntArithAtom::Congr { modulus,rem,.. } if zero => {
            let out = IntArithAtom::Congr { expr,modulus:*modulus,rem:rem.clone_int() };
            assert(lia_unit_atom_ready(out,target,new_period as int));
            out
        },
        IntArithAtom::Congr { modulus,rem,.. } => {
            let Some(scaled) = (*modulus as u128).checked_mul(q as u128) else {
                return Err(LiaPhillyRqcError::PeriodOverflow);
            };
            new_period = match extend_period(period,scaled) {
                Ok(p) => p,
                Err(error) => return Err(error),
            };
            let Ok(new_modulus) = usize::try_from(scaled) else {
                return Err(LiaPhillyRqcError::PeriodOverflow);
            };
            proof {
                assert(new_modulus as int == (q as int)*(*modulus as int)) by (nonlinear_arith)
                    requires new_modulus as int == scaled as int, scaled as int == (*modulus as int)*(q as int);
                assert(checked_lcm_u128_spec(period as int, scaled as int, Some(new_period)));
                assert(new_period as int % new_modulus as int == 0 && new_modulus > 0);
                assert(new_period as int % period as int == 0 && new_period > 0);
            }
            let out = IntArithAtom::Congr { expr,modulus:new_modulus,rem:factor.mul(rem) };
            assert(lia_unit_atom_rest(expr,target).is_some());
            assert(lia_unit_atom_ready(out,target,new_period as int));
            assert(presburger_atom_moduli_valid(out));
            out
        },
    };
    proof {
        if period > 0 && new_period == period {
            lemma_mod_self_0(period as int);
        }
        assert forall|d:nat| #[trigger] presburger_atom_env_len(d,out) <= presburger_atom_env_len(d,*atom) by {
            lemma_lia_atom_poly_model(*atom,d,Seq::empty());
            assert(presburger_poly_env_len(d,expr) <= presburger_poly_env_len(d,source));
        }
        assert forall|mask:Seq<bool>| linear_in_ex_z_view(presburger_atom_binder_view(*atom),mask) implies
            #[trigger] linear_in_ex_z_view(presburger_atom_binder_view(out),mask) by {
            lemma_lia_atom_poly_model(*atom,0,mask);
            assert(int_poly_linear_in(presburger_poly_binder_view(source),mask));
            assert(int_poly_linear_in(presburger_poly_binder_view(expr),mask));
        }
        let c = coeff.view_int();
        assert(lia_atom_scaling_admitted(*atom,target,lcm) ==> forall|env: Seq<int>|
            target < env.len() ==> #[trigger] presburger_eval_atom(
                out,env.update(target as int,lcm as int*presburger_env_at(env,target)))
                == presburger_eval_atom(*atom,env)) by {
            if lia_atom_scaling_admitted(*atom,target,lcm) {
                assert forall|env: Seq<int>| target < env.len() implies #[trigger] presburger_eval_atom(
                    out,env.update(target as int,lcm as int*presburger_env_at(env,target))) == presburger_eval_atom(*atom,env) by {
                    let z = presburger_env_at(env,target);
                    let scaled_env = env.update(target as int,lcm as int*z);
                    let g = presburger_eval_poly(rest,env);
                    lemma_lia_target_unused(rest,target,env,lcm as int*z);
                    assert(lia_atom_difference(*atom,env) == c*z+g);
                    assert(presburger_env_at(scaled_env,target) == lcm as int*z);
                    reveal_with_fuel(presburger_eval_poly,3);
                    if zero {
                        assert(presburger_eval_poly(expr,scaled_env) == g);
                    } else {
                        assert(presburger_eval_poly(expr,scaled_env) == lcm as int*z+factor.view_int()*g);
                    }
                    match atom {
                        IntArithAtom::Cmp { op,lhs,rhs } => {
                            let a = presburger_eval_poly(*lhs,env);
                            let b = presburger_eval_poly(*rhs,env);
                            assert(a-b == c*z+g);
                            assert(cmp_eval_int_spec(*op,a,b) == cmp_eval_int_spec(*op,c*z+g,0));
                            if !zero {
                                lemma_scaled_cmp_unit_reconstruct(*op,c,lcm as int,q as int,z,g);
                            }
                            assert(scaled_cmp_flip_spec(negative,*op) ==
                                (if zero { *op } else { scaled_cmp_flip_spec(c < 0,*op) }));
                            assert(presburger_eval_atom(out,scaled_env)
                                == cmp_eval_int_spec(scaled_cmp_flip_spec(negative,*op),presburger_eval_poly(expr,scaled_env),0));
                            assert(presburger_eval_atom(out,scaled_env) == presburger_eval_atom(*atom,env));
                        },
                        IntArithAtom::Congr { modulus,rem,.. } => {
                            if zero {
                                assert(presburger_eval_atom(out,scaled_env) ==
                                    (presburger_eval_poly(expr,scaled_env) % (*modulus as int) == rem.view_int() % (*modulus as int)));
                            } else {
                                lemma_scaled_congr_unit_reconstruct(c,lcm as int,q as int,z,g,rem.view_int(),*modulus as int);
                                assert(out->Congr_modulus as int == (q as int) * (*modulus as int));
                                assert(out->Congr_rem.view_int() == factor.view_int() * rem.view_int());
                                assert(factor.view_int() == if c < 0 { -(q as int) } else { q as int });
                                assert(presburger_eval_atom(out,scaled_env) ==
                                    (presburger_eval_poly(expr,scaled_env) % out->Congr_modulus as int ==
                                        out->Congr_rem.view_int() % out->Congr_modulus as int));
                            }
                            assert(presburger_eval_atom(out,scaled_env) == presburger_eval_atom(*atom,env));
                        },
                    }
                }
            }
        }
    }
    Ok((IntFormula::Atom(out),new_period))
}

spec fn lia_coeff_divides(a: IntArithAtom, target: usize, n: int) -> bool {
    let c = lia_target_atom_coefficient(a,target);
    let absolute = if c < 0 {-c} else {c};
    c == 0 || n % absolute == 0
}

spec fn lia_coefficients_divide(f: IntFormula, target: usize, n: int) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(a) => lia_coeff_divides(a,target,n),
        IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
        | IntFormula::Eventually(_,p) => lia_coefficients_divide(*p,target,n),
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => target < usize::MAX
            && lia_coefficients_divide(*p, (target as int + 1) as usize,n),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
        | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            lia_coefficients_divide(*p,target,n) && lia_coefficients_divide(*q,target,n),
    }
}

type LiaCoefficientFrame<'a> = (&'a IntFormula,usize);

spec fn lia_coefficients_pending(work: Seq<LiaCoefficientFrame>, n: int) -> bool {
    forall|i: int| 0 <= i < work.len() ==>
        #[trigger] lia_coefficients_divide(*work[i].0,work[i].1,n)
}

spec fn lia_coefficient_work(work: Seq<LiaCoefficientFrame>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lia_coefficient_work(work.drop_last()) + lia_no_ex_z_formula_size(*work.last().0) }
}

proof fn lemma_lia_coefficient_push(work: Seq<LiaCoefficientFrame>, frame: LiaCoefficientFrame)
    ensures
        lia_coefficient_work(work.push(frame)) == lia_coefficient_work(work) + lia_no_ex_z_formula_size(*frame.0),
        forall|n: int| #[trigger] lia_coefficients_pending(work.push(frame),n)
            == (lia_coefficients_pending(work,n) && lia_coefficients_divide(*frame.0,frame.1,n)),
{
    let next = work.push(frame);
    assert(next.drop_last() =~= work);
    assert forall|n:int| #[trigger] lia_coefficients_pending(next,n)
        == (lia_coefficients_pending(work,n) && lia_coefficients_divide(*frame.0,frame.1,n)) by {
        if lia_coefficients_pending(next,n) {
            assert(lia_coefficients_divide(*next[work.len() as int].0,next[work.len() as int].1,n));
            assert forall|i:int| 0 <= i < work.len() implies #[trigger] lia_coefficients_divide(*work[i].0,work[i].1,n) by {
                assert(next[i] == work[i]);
            }
        }
    }
}

proof fn lemma_lia_multiple_trans(n:int,m:int,d:int)
    requires n % m == 0, m % d == 0, m > 0, d > 0,
    ensures n % d == 0,
{
    lemma_fundamental_div_mod(n,m);
    lemma_fundamental_div_mod(m,d);
    let a = n/m;
    let b = m/d;
    assert(n == d*(a*b)) by (nonlinear_arith) requires n == m*a, m == d*b;
    lemma_fundamental_div_mod_converse_mod(n,d,a*b,0);
}

#[verifier::spinoff_prover]
spec fn lia_formula_target_linear(f:IntFormula,depth:usize) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(a) => !lia_atom_nonlinear_in_target(a,depth),
        IntFormula::Rel { .. } | IntFormula::Tp(_) => true,
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p) => lia_formula_target_linear(*p,depth),
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => depth < usize::MAX
            ==> lia_formula_target_linear(*p,(depth as int+1) as usize),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
            | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            lia_formula_target_linear(*p,depth) && lia_formula_target_linear(*q,depth),
    }
}

proof fn lemma_lia_formula_target_linear_from_mask(f:IntFormula,depth:usize,mask:Seq<bool>)
    requires is_ex_z_index(mask,depth), linear_in_ex_z_view(int_formula_binder_view(f),mask),
    ensures lia_formula_target_linear(f,depth),
    decreases f,
{
    match f {
        IntFormula::Atom(a) => {
            assert(linear_in_ex_z_view(presburger_atom_binder_view(a),mask));
        },
        IntFormula::Rel { .. } | IntFormula::Tp(_) => {},
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p) => {
            lemma_lia_formula_target_linear_from_mask(*p,depth,mask);
        },
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
            if depth < usize::MAX {
                let descended = seq![f is ExZ]+mask;
                let d = (depth as int+1) as usize;
                assert(descended[d as int] == mask[depth as int]);
                lemma_lia_formula_target_linear_from_mask(*p,d,descended);
            }
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
            | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_lia_formula_target_linear_from_mask(*p,depth,mask);
            lemma_lia_formula_target_linear_from_mask(*q,depth,mask);
        },
    }
}

spec fn lia_pending_target_linear(work:Seq<LiaCoefficientFrame>) -> bool {
    forall|j:int| 0 <= j < work.len() ==>
        #[trigger] lia_formula_target_linear(*work[j].0,work[j].1)
}

proof fn lemma_lia_coefficient_linear_push(work:Seq<LiaCoefficientFrame>,item:LiaCoefficientFrame)
    requires lia_pending_target_linear(work), lia_formula_target_linear(*item.0,item.1),
    ensures lia_pending_target_linear(work.push(item)),
{
}

fn target_coeff_lcm(root: &IntFormula) -> (res: Result<usize, LiaPhillyRqcError>)
    ensures
        match res {
            Ok(lcm) => period_within_budget_spec(lcm) && lia_coefficients_divide(*root,0,lcm as int),
            Err(error) => matches!(error, LiaPhillyRqcError::BinderIndexOverflow
                | LiaPhillyRqcError::NonLinearExZTarget | LiaPhillyRqcError::PeriodOverflow)
                && (error == LiaPhillyRqcError::NonLinearExZTarget ==> !lia_formula_target_linear(*root,0)),
        },
{
    let mut lcm = 1;
    let mut work: Vec<LiaCoefficientFrame> = Vec::new();
    let ghost linear = lia_formula_target_linear(*root,0);
    proof {
        lemma_lia_coefficient_push(work@,(root,0));
        if linear { lemma_lia_coefficient_linear_push(work@,(root,0)); }
    }
    work.push((root,0));
    while work.len() > 0
        invariant
            period_within_budget_spec(lcm),
            linear == lia_formula_target_linear(*root,0),
            linear ==> lia_pending_target_linear(work@),
            forall|n:int| n > 0 && n % (lcm as int) == 0
                && #[trigger] lia_coefficients_pending(work@,n) ==> lia_coefficients_divide(*root,0,n),
        decreases lia_coefficient_work(work@),
    {
        let ghost prior = work@;
        let ghost previous_lcm = lcm as int;
        let (node,target) = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior =~= rest.push((node,target)));
            lemma_lia_coefficient_push(rest,(node,target));
            if linear {
                assert(lia_formula_target_linear(*prior[prior.len() as int-1].0,prior[prior.len() as int-1].1));
                assert(lia_formula_target_linear(*node,target));
                assert forall|j:int| 0 <= j < rest.len() implies #[trigger] lia_formula_target_linear(*rest[j].0,rest[j].1) by {
                    assert(rest[j] == prior[j]);
                }
            }
        }
        let ghost mut coeff_magnitude = 0int;
        match node {
            IntFormula::Atom(a) => {
                let (coeff,_rest) = match split_target_atom(a,target) {
                    Ok(pair) => pair,
                    Err(error) => {
                        assert(!linear);
                        return Err(error);
                    },
                };
                proof {
                    lemma_lia_split_coefficient(*a,target,coeff.view_int(),_rest);
                    coeff_magnitude = if coeff.view_int() < 0 { -coeff.view_int() } else {coeff.view_int()};
                }
                if !coeff.is_zero() {
                    let abs = match coefficient_abs(&coeff) {
                        Ok(abs) => abs,
                        Err(err) => return Err(err),
                    };
                    let ghost prior_lcm = lcm;
                    lcm = match extend_period(lcm,abs as u128) {
                        Ok(period) => period,
                        Err(err) => return Err(err),
                    };
                    assert(positive_common_multiple(lcm as int,prior_lcm as int,coeff_magnitude));
                }
            },
            IntFormula::Rel { .. } | IntFormula::Tp(_) => {},
            IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
                let d = match add_index(target,1) {
                    Ok(d) => d,
                    Err(err) => return Err(err),
                };
                proof {
                    lemma_lia_coefficient_push(rest,(&**p,d));
                    if linear { lemma_lia_coefficient_linear_push(rest,(&**p,d)); }
                }
                work.push((&**p,d));
            },
            IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p)
            | IntFormula::Next(_,p) | IntFormula::Eventually(_,p) => {
                proof {
                    lemma_lia_coefficient_push(rest,(&**p,target));
                    if linear { lemma_lia_coefficient_linear_push(rest,(&**p,target)); }
                }
                work.push((&**p,target));
            },
            IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
            | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                proof {
                    lemma_lia_coefficient_push(rest,(&**q,target));
                    lemma_lia_coefficient_push(rest.push((&**q,target)),(&**p,target));
                    if linear {
                        lemma_lia_coefficient_linear_push(rest,(&**q,target));
                        lemma_lia_coefficient_linear_push(rest.push((&**q,target)),(&**p,target));
                    }
                }
                work.push((&**q,target));
                work.push((&**p,target));
            },
        }
        proof {
            assert forall|n:int| n > 0 && n % (lcm as int) == 0
                && #[trigger] lia_coefficients_pending(work@,n) implies lia_coefficients_divide(*root,0,n) by {
                if lcm as int != previous_lcm {
                    lemma_lia_multiple_trans(n,lcm as int,previous_lcm);
                }
                if let IntFormula::Atom(a) = node {
                    if coeff_magnitude > 0 {
                        lemma_lia_multiple_trans(n,lcm as int,coeff_magnitude);
                    }
                    assert(lia_coeff_divides(*a,target,n));
                }
                assert(lia_coefficients_pending(rest,n));
                assert(lia_coefficients_divide(*node,target,n));
                assert(lia_coefficients_pending(prior,n));
            }
        }
    }
    proof {
        lemma_mod_self_0(lcm as int);
        assert(lia_coefficients_pending(work@,lcm as int));
    }
    Ok(lcm)
}

#[derive(Copy, Clone)]
enum LiaPolyRewrite<'a> {
    Lift(usize),
    Project(usize, usize),
    Substitute(usize, usize, &'a IntPoly),
}

spec fn lia_lookup_wide(env: Seq<int>, key: int) -> int {
    if 0 <= key < env.len() { env[key] } else { 0 }
}

spec fn lia_lift_environment(env: Seq<int>, depth: usize) -> Seq<int> {
    Seq::new((env.len() as int-depth as int) as nat, |i:int| lia_lookup_wide(env,i+depth as int))
}

spec fn lia_project_environment(env: Seq<int>, target: usize, slots: usize, value: int) -> Seq<int> {
    let n = if target as int >= env.len() as int-slots as int {
        target as nat+1
    } else {
        (env.len() as int-slots as int+1) as nat
    };
    Seq::new(n, |i:int|
        if i < target { lia_lookup_wide(env,i) }
        else if i == target { value }
        else { lia_lookup_wide(env, i-1+slots as int) })
}

proof fn lemma_lia_lift_lookup(env: Seq<int>, depth: usize, v: usize)
    ensures presburger_env_at(lia_lift_environment(env,depth),v) == lia_lookup_wide(env,v as int+depth as int),
{
    let lifted = lia_lift_environment(env,depth);
    if v < lifted.len() {
        assert(lifted[v as int] == lia_lookup_wide(env,v as int+depth as int));
    }
}

proof fn lemma_lia_project_lookup(env: Seq<int>, target: usize, slots: usize, value: int, v: usize)
    ensures presburger_env_at(lia_project_environment(env,target,slots,value),v)
        == if v < target { lia_lookup_wide(env,v as int) } else if v == target { value }
           else { lia_lookup_wide(env,v as int-1+slots as int) },
{
    let projected = lia_project_environment(env,target,slots,value);
    if v < projected.len() {
        assert(projected[v as int] == if v < target { lia_lookup_wide(env,v as int) }
            else if v == target { value } else { lia_lookup_wide(env,v as int-1+slots as int) });
    } else {
        assert(v > target);
        assert(v as int-1+slots as int >= env.len());
    }
}

proof fn lemma_lia_substitution_root(env: Seq<int>, slots: usize, candidate: IntPoly)
    requires slots <= env.len(),
    ensures lia_substitute_environment(env,0,slots,candidate) =~=
        seq![presburger_eval_poly(candidate,env)]+env.skip(slots as int),
{
    assert(lia_lift_environment(env,0) =~= env);
    let z = presburger_eval_poly(candidate,env);
    let projected = lia_project_environment(env,0,slots,z);
    let suffix = env.skip(slots as int);
    let joined = seq![z]+suffix;
    assert(projected.len() == joined.len());
    assert forall|k: int| 0 <= k < projected.len() implies projected[k] == joined[k] by {
        if k == 0 { assert(joined[k] == z); }
        else {
            assert(k-1 < suffix.len());
            assert(suffix[k-1] == env[k-1+slots as int]);
            assert(joined[k] == suffix[k-1]);
        }
    }
}

spec fn lia_rewrite_environment(env: Seq<int>, mode: LiaPolyRewrite) -> Seq<int> {
    match mode {
        LiaPolyRewrite::Lift(depth) => lia_lift_environment(env,depth),
        LiaPolyRewrite::Project(target,slots) => lia_project_environment(env,target,slots,0),
        LiaPolyRewrite::Substitute(target,slots,candidate) => lia_project_environment(
            env,target,slots,presburger_eval_poly(*candidate,lia_lift_environment(env,target))),
    }
}

proof fn lemma_lia_environment_binder(env: Seq<int>, value: int, target: usize, child: usize, slots: usize, candidate: IntPoly)
    requires child as int == target as int+1,
    ensures lia_rewrite_environment(seq![value]+env,LiaPolyRewrite::Substitute(child,slots,&candidate))
        =~= seq![value]+lia_rewrite_environment(env,LiaPolyRewrite::Substitute(target,slots,&candidate)),
{
    let inner = seq![value]+env;
    let outer_lifted = lia_lift_environment(env,target);
    let inner_lifted = lia_lift_environment(inner,child);
    assert forall|k: int| 0 <= k < outer_lifted.len() implies outer_lifted[k] == inner_lifted[k] by {
        if 0 <= k+(target as int) < env.len() {
            assert(inner[k+child as int] == env[k+target as int]);
        }
    }
    assert(outer_lifted =~= inner_lifted);
    let z = presburger_eval_poly(candidate,outer_lifted);
    let old = lia_project_environment(env,target,slots,z);
    let next = lia_project_environment(inner,child,slots,z);
    let appended = seq![value]+old;
    assert(appended.len() == next.len());
    assert forall|k: int| 0 <= k < appended.len() implies appended[k] == next[k] by {
        if k == 0 { assert(inner[k] == value); }
        else {
            assert(appended[k] == old[k-1]);
            if k < child {
                if k-1 < env.len() { assert(inner[k] == env[k-1]); }
            } else if k > child && k-2+(slots as int) < env.len() {
                assert(inner[k-1+slots as int] == env[k-2+slots as int]);
            }
        }
    }
}

spec fn lia_poly_env_width_after(extra:nat,shift:nat,p:IntPoly) -> nat {
    presburger_poly_env_len(extra+shift,p)
}

spec fn lia_rewrite_width_at(out:IntPoly,source:IntPoly,mode:LiaPolyRewrite,extra:nat) -> bool {
    match mode {
        LiaPolyRewrite::Lift(shift) =>
            lia_poly_env_width_after(extra,shift as nat,out)==presburger_poly_env_len(extra,source),
        LiaPolyRewrite::Project(d,slots) =>
            presburger_poly_env_len(extra+d as nat+slots as nat,out)<=presburger_poly_env_len(extra+d as nat+1,source),
        LiaPolyRewrite::Substitute(d,slots,candidate) =>
            presburger_poly_env_len(extra+d as nat+slots as nat,out)
                <=presburger_env_max(presburger_poly_env_len(extra+d as nat+1,source),
                    presburger_poly_env_len(extra+slots as nat,*candidate)),
    }
}

spec fn lia_rewrite_width(out:IntPoly,source:IntPoly,mode:LiaPolyRewrite) -> bool {
    forall|extra:nat| #[trigger] lia_rewrite_width_at(out,source,mode,extra)
}

proof fn lemma_lia_projected_var_width(v:usize,i:usize,d:usize,slots:usize,extra:nat)
    requires lia_projected_argument(v,i,d,slots),
    ensures presburger_var_req(extra+d as nat+slots as nat,i as nat)==presburger_var_req(extra+d as nat+1,v as nat),
{
}

proof fn lemma_lia_rewrite_width_join(
    op:PolyOp, a:IntPoly,b:IntPoly,l:IntPoly,r:IntPoly,mode:LiaPolyRewrite,
)
    requires lia_rewrite_width(a,l,mode), lia_rewrite_width(b,r,mode),
    ensures lia_rewrite_width(op.poly_op_spec(a,b),op.poly_op_spec(l,r),mode),
{
    let lhs=op.poly_op_spec(a,b);
    let rhs=op.poly_op_spec(l,r);
    assert forall|extra:nat| #[trigger] lia_rewrite_width_at(lhs,rhs,mode,extra) by {
        assert(lia_rewrite_width_at(a,l,mode,extra));
        assert(lia_rewrite_width_at(b,r,mode,extra));
        match op { PolyOp::Add | PolyOp::Sub | PolyOp::Mul => {} }
    }
}

spec fn lia_candidate_forms_preserved(source:IntFormula, query:IntFormula) -> bool {
    &&& is_no_ex_z_spec(source) ==> is_no_ex_z_spec(query)
    &&& int_formula_moduli_valid_spec(source) ==> int_formula_moduli_valid_spec(query)
}

spec fn lia_batch_env_width(forms:Seq<IntFormula>,d:nat) -> nat {
    forms.fold_left(0nat,|a:nat,f:IntFormula| presburger_env_max(a,presburger_formula_env_len(d,f)))
}

proof fn lemma_lia_batch_width(formulas:Seq<IntFormula>,d:nat,cap:nat)
    ensures (lia_batch_env_width(formulas,d)<=cap)
        == (forall|i:int| 0<=i<formulas.len() ==> presburger_formula_env_len(d,#[trigger] formulas[i])<=cap),
    decreases formulas.len(),
{
    if formulas.len()>0 {
        let rest=formulas.drop_last();
        lemma_lia_batch_width(rest,d,cap);
        assert(formulas.last()==formulas[formulas.len()-1]);
        assert(rest.push(formulas.last()) =~= formulas);
        if lia_batch_env_width(formulas,d)<=cap {
            assert forall|i:int| 0<=i<formulas.len() implies presburger_formula_env_len(d,#[trigger] formulas[i])<=cap by {
                if i<rest.len() { assert(formulas[i]==rest[i]); }
            }
        } else if forall|i:int| 0<=i<formulas.len() ==> presburger_formula_env_len(d,#[trigger] formulas[i])<=cap {
            assert(presburger_formula_env_len(d,formulas.last())<=cap);
            assert forall|i:int| 0<=i<rest.len() implies presburger_formula_env_len(d,#[trigger] rest[i])<=cap by {
                assert(formulas[i]==rest[i]);
            }
        }
    }
}

spec fn lia_batch_scope_valid(formulas:Seq<IntFormula>,mask:Seq<bool>,check:LiaScopeCheck) -> bool {
    forall|i:int| 0<=i<formulas.len() ==> #[trigger] lia_scope_property(formulas[i],mask,check)
}

spec fn lia_batch_scope_preserved(formulas:Seq<IntFormula>,q:IntFormula,mask:Seq<bool>,check:LiaScopeCheck) -> bool {
    lia_batch_scope_valid(formulas,mask,check) ==> lia_scope_property(q,mask,check)
}

spec fn lia_forms_batch_preserved(source:Seq<IntFormula>,query:IntFormula) -> bool {
    &&& (forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_batch_scope_preserved(source,query,mask,check))
    &&& (forall|d:nat| #[trigger] presburger_formula_env_len(d,query)<=lia_batch_env_width(source,d))
    &&& (forall|i:int| 0<=i<source.len() ==> is_no_ex_z_spec(#[trigger] source[i])) ==> is_no_ex_z_spec(query)
    &&& (forall|i:int| 0<=i<source.len() ==> int_formula_moduli_valid_spec(#[trigger] source[i]))
        ==> int_formula_moduli_valid_spec(query)
}

spec fn lia_substitution_width_at(
    source:IntFormula, query:IntFormula, target:usize, slots:usize, candidate:IntPoly, extra:nat,
) -> bool {
    presburger_formula_env_len(extra+target as nat+slots as nat,query)
        <= presburger_env_max(presburger_formula_env_len(extra+target as nat+1,source),
                presburger_poly_env_len(extra+slots as nat,candidate))
}

spec fn lia_substitution_width(source:IntFormula, query:IntFormula, target:usize, slots:usize, candidate:IntPoly) -> bool {
    forall|extra:nat| #[trigger] lia_substitution_width_at(source,query,target,slots,candidate,extra)
}

proof fn lemma_lia_projected_args_width(args:Seq<usize>, out:Seq<usize>, d:usize, slots:usize, extra:nat)
    requires args.len()==out.len(),
        forall|i:int| 0<=i<args.len() ==> #[trigger] lia_projected_argument(args[i],out[i],d,slots),
    ensures args.fold_left(0nat,|a:nat,v:usize| presburger_env_max(a,presburger_var_req(extra+d as nat+1,v as nat)))
        == out.fold_left(0nat,|a:nat,v:usize| presburger_env_max(a,presburger_var_req(extra+d as nat+slots as nat,v as nat))),
    decreases args.len(),
{
    if args.len()>0 {
        assert forall|i:int| 0<=i<args.drop_last().len() implies
            #[trigger] lia_projected_argument(args.drop_last()[i],out.drop_last()[i],d,slots) by {
            assert(args.drop_last()[i]==args[i]);
            assert(out.drop_last()[i]==out[i]);
        }
        lemma_lia_projected_args_width(args.drop_last(),out.drop_last(),d,slots,extra);
        assert(args.last()==args[args.len()-1]);
        assert(out.last()==out[out.len()-1]);
        lemma_lia_projected_var_width(args.last(),out.last(),d,slots,extra);
        assert(args.drop_last().push(args.last()) =~= args);
        assert(out.drop_last().push(out.last()) =~= out);
    }
}

spec fn lia_inert_slots(n:nat) -> Seq<bool> {
    Seq::new(n,|i:int| false)
}

spec fn lia_candidate_mask_valid(expr:Option<IntPoly>,slots:nat,outer:Seq<bool>) -> bool {
    match expr {
        Some(p) => int_poly_linear_in(presburger_poly_binder_view(p),lia_inert_slots(slots)+outer),
        None => true,
    }
}

spec fn lia_candidate_scope_at(source:IntFormula,branch:IntFormula,expr:Option<IntPoly>,slots:usize,outer:Seq<bool>) -> bool {
    lia_candidate_mask_valid(expr,slots as nat,outer)
        ==> lia_formula_masks_preserved(source,branch,seq![true]+outer,lia_inert_slots(slots as nat)+outer)
}

spec fn lia_candidate_width_at(source:IntFormula,branch:IntFormula,expr:Option<IntPoly>,slots:usize,d:nat) -> bool {
    presburger_formula_env_len(d+slots as nat,branch)
        <= presburger_env_max(presburger_formula_env_len(d+1,source),
            crate::lia_compiler::presburger_slope_env_len(d+slots as nat,expr))
}

proof fn lemma_lia_template_sources_width(f:IntFormula,d:usize,extra:nat,i:int)
    requires 0<=i<lia_formula_template_sources(f,d).len(),
    ensures
        ({
            let v=lia_formula_template_sources(f,d)[i];
            presburger_poly_env_len(extra+v.0 as nat+1,v.1)<=presburger_formula_env_len(extra+d as nat+1,f)
        }),
    decreases f,
{
    let all=lia_formula_template_sources(f,d);
    match f {
        IntFormula::Atom(IntArithAtom::Cmp {lhs:IntPoly::Add(var,rest),rhs:IntPoly::Const(z),..}) => {
            assert(lia_template_source(f,d)==Some(*rest));
            assert(all =~= seq![(d,*rest)]);
            reveal_with_fuel(presburger_poly_env_len,2);
        },
        IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)|IntFormula::Eventually(_,p) => {
            lemma_lia_template_sources_width(*p,d,extra,i);
        },
        IntFormula::ExZ(p)|IntFormula::ExAdom(p) => {
            let at=(d as int+1) as usize;
            lemma_lia_template_sources_width(*p,at,extra,i);
        },
        IntFormula::Conj(p,q)|IntFormula::Disj(p,q)|IntFormula::Since(_,p,q)|IntFormula::Until(_,p,q) => {
            let ls=lia_formula_template_sources(*p,d);
            let rs=lia_formula_template_sources(*q,d);
            if i<ls.len() {
                assert(all[i]==ls[i]);
                lemma_lia_template_sources_width(*p,d,extra,i);
            } else {
                assert(all[i]==rs[i-ls.len()]);
                lemma_lia_template_sources_width(*q,d,extra,i-ls.len());
            }
        },
        _ => {},
    }
}

proof fn lemma_lia_template_sources_mask(f:IntFormula,d:usize,outer:Seq<bool>,i:int)
    requires
        0<=i<lia_formula_template_sources(f,d).len(), is_no_ex_z_spec(f),
        linear_in_ex_z_view(int_formula_binder_view(f),lia_inert_slots(d as nat)+(seq![true]+outer)),
    ensures
        ({
            let v=lia_formula_template_sources(f,d)[i];
            int_poly_linear_in(presburger_poly_binder_view(v.1),lia_inert_slots(v.0 as nat)+(seq![true]+outer))
        }),
    decreases f,
{
    let all=lia_formula_template_sources(f,d);
    let at=lia_inert_slots(d as nat)+(seq![true]+outer);
    match f {
        IntFormula::Atom(IntArithAtom::Cmp {lhs:IntPoly::Add(var,rest),rhs:IntPoly::Const(z),..}) => {
            assert(lia_template_source(f,d)==Some(*rest));
            assert(all =~= seq![(d,*rest)]);
            reveal_with_fuel(presburger_poly_binder_view,2);
        },
        IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)|IntFormula::Eventually(_,p) => {
            lemma_lia_template_sources_mask(*p,d,outer,i);
        },
        IntFormula::ExAdom(p) => {
            let child=(d as int+1) as usize;
            assert(seq![false]+lia_inert_slots(d as nat) =~= lia_inert_slots(child as nat));
            assert(seq![false]+at =~= lia_inert_slots(child as nat)+(seq![true]+outer));
            lemma_lia_template_sources_mask(*p,child,outer,i);
        },
        IntFormula::Conj(p,q)|IntFormula::Disj(p,q)|IntFormula::Since(_,p,q)|IntFormula::Until(_,p,q) => {
            let ls=lia_formula_template_sources(*p,d);
            let rs=lia_formula_template_sources(*q,d);
            if i<ls.len() {
                assert(all[i]==ls[i]);
                lemma_lia_template_sources_mask(*p,d,outer,i);
            } else {
                assert(all[i]==rs[i-ls.len()]);
                lemma_lia_template_sources_mask(*q,d,outer,i-ls.len());
            }
        },
        _ => {},
    }
}

proof fn lemma_lia_collected_template_mask(source:IntFormula,templates:Seq<IntTemplate>,i:int,outer:Seq<bool>)
    requires
        lia_template_sources_match(lia_formula_template_sources(source,0),templates),0<=i<templates.len(),
        is_no_ex_z_spec(source),linear_in_ex_z_view(int_formula_binder_view(source),seq![true]+outer),
    ensures lia_candidate_mask_valid(Some(templates[i].expr),templates[i].slots as nat,outer),
{
    assert(lia_inert_slots(0) =~= Seq::<bool>::empty());
    lemma_lia_template_sources_mask(source,0,outer,i);
    let v=lia_formula_template_sources(source,0)[i];
    let temp=templates[i];
    assert(lia_template_source_matches(v,temp));
    let dst=lia_inert_slots(v.0 as nat)+outer;
    assert(dst.take(v.0 as int) =~= lia_inert_slots(v.0 as nat));
    assert(dst.skip(v.0 as int) =~= outer);
    assert(lia_project_mask(dst,v.0,0) =~= lia_inert_slots(v.0 as nat)+(seq![true]+outer));
    assert(lia_template_poly_scope_at(v,temp,dst));
}

spec fn lia_template_width_bound(source:IntFormula,template:IntTemplate,extra:nat) -> bool {
    presburger_poly_env_len(extra+template.slots as nat,template.expr)
        <=presburger_formula_env_len(extra+1,source)
}

proof fn lemma_lia_collected_template_width(
    source:IntFormula,templates:Seq<IntTemplate>,i:int,extra:nat,
)
    requires lia_template_sources_match(lia_formula_template_sources(source,0),templates), 0<=i<templates.len(),
    ensures lia_template_width_bound(source,templates[i],extra),
{
    lemma_lia_template_sources_width(source,0,extra,i);
    let all=lia_formula_template_sources(source,0);
    let v=all[i];
    assert(lia_template_source_matches(v,templates[i]));
    assert(presburger_poly_env_len(extra+v.0 as nat,templates[i].expr)
        <=presburger_poly_env_len(extra+v.0 as nat+1,v.1));
}

spec fn lia_project_mask(dst:Seq<bool>, target:usize, slots:usize) -> Seq<bool> {
    dst.take(target as int).push(true)+dst.skip(target as int+slots as int)
}

spec fn lia_rewrite_source_mask(mode:LiaPolyRewrite,dst:Seq<bool>) -> Seq<bool> {
    match mode {
        LiaPolyRewrite::Lift(shift) => dst.skip(shift as int),
        LiaPolyRewrite::Project(d,slots) | LiaPolyRewrite::Substitute(d,slots,_) => lia_project_mask(dst,d,slots),
    }
}

spec fn lia_rewrite_mask_admissible(mode:LiaPolyRewrite,dst:Seq<bool>) -> bool {
    match mode {
        LiaPolyRewrite::Lift(shift) => shift<=dst.len(),
        LiaPolyRewrite::Project(d,slots) => d as int+slots as int<=dst.len(),
        LiaPolyRewrite::Substitute(d,slots,cp) => d as int+slots as int<=dst.len()
            && int_poly_linear_in(presburger_poly_binder_view(*cp),dst.skip(d as int)),
    }
}

spec fn lia_rewrite_const(out:IntPoly,source:IntPoly) -> bool {
    int_poly_is_constant(presburger_poly_binder_view(source))
        ==> int_poly_is_constant(presburger_poly_binder_view(out))
}

spec fn lia_rewrite_mask_at(out:IntPoly,source:IntPoly,mode:LiaPolyRewrite,dst:Seq<bool>) -> bool {
    let a=presburger_poly_binder_view(source);
    let b=presburger_poly_binder_view(out);
    let old=lia_rewrite_source_mask(mode,dst);
    lia_rewrite_mask_admissible(mode,dst)
        ==> ((int_poly_linear_in(a,old) ==> int_poly_linear_in(b,dst))
            && (int_poly_no_var_in(a,old) ==> int_poly_no_var_in(b,dst)))
}

proof fn lemma_lia_projected_mask(dst:Seq<bool>,v:usize,out:usize,d:usize,slots:usize)
    requires d as int+slots as int<=dst.len(),lia_projected_argument(v,out,d,slots),
    ensures is_ex_z_index(lia_project_mask(dst,d,slots),v)==is_ex_z_index(dst,out),
{
    let old=lia_project_mask(dst,d,slots);
    if v<d {
        assert(old[v as int]==dst[out as int]);
    } else if out<dst.len() {
        assert(old[v as int]==dst[out as int]);
    } else {
        assert(v>=old.len());
    }
}

proof fn lemma_lia_rewrite_linear_join(
    op:PolyOp, a:IntPoly,b:IntPoly,l:IntPoly,r:IntPoly,mode:LiaPolyRewrite,
)
    requires lia_rewrite_const(a,l), lia_rewrite_const(b,r),
        (forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(a,l,mode,dst)),
        (forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(b,r,mode,dst)),
    ensures lia_rewrite_const(op.poly_op_spec(a,b),op.poly_op_spec(l,r)),
        forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(op.poly_op_spec(a,b),op.poly_op_spec(l,r),mode,dst),
{
    let out=op.poly_op_spec(a,b);
    let source=op.poly_op_spec(l,r);
    match op { PolyOp::Add | PolyOp::Sub | PolyOp::Mul => {} }
    assert forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(out,source,mode,dst) by {
        assert(lia_rewrite_mask_at(a,l,mode,dst));
        assert(lia_rewrite_mask_at(b,r,mode,dst));
        match op { PolyOp::Add | PolyOp::Sub | PolyOp::Mul => {} }
    }
}

spec fn lia_rewrite_matches(out: IntPoly, source: IntPoly, mode: LiaPolyRewrite) -> bool {
    &&& lia_rewrite_const(out,source)
    &&& (forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(out,source,mode,dst))
    &&& lia_rewrite_width(out,source,mode)
    &&& forall|env:Seq<int>| #[trigger] presburger_eval_poly(out,env)
        == presburger_eval_poly(source,lia_rewrite_environment(env,mode))
}

spec fn lia_rewrite_depth(mode: LiaPolyRewrite) -> nat {
    if mode is Substitute { 1 } else { 0 }
}

fn lia_rewrite_variable(v: usize, mode: LiaPolyRewrite) -> (res: Result<IntPoly,LiaPhillyRqcError>)
    ensures
        matches!(res, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        res.is_ok() ==> lia_rewrite_matches(res.unwrap(),IntPoly::Var(v),mode),
    decreases lia_rewrite_depth(mode), 0nat,
{
    let out = match mode {
        LiaPolyRewrite::Lift(depth) => match add_index(v,depth) {
            Ok(i) => {
                let output=IntPoly::Var(i);
                assert forall|extra:nat| #[trigger] lia_rewrite_width_at(output,IntPoly::Var(v),mode,extra) by {}
                assert forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(output,IntPoly::Var(v),mode,dst) by {
                    if lia_rewrite_mask_admissible(mode,dst) {
                        let input=dst.skip(depth as int);
                        if v<input.len() { assert(input[v as int]==dst[i as int]); }
                    }
                }
                output
            },
            Err(error) => return Err(error),
        },
        LiaPolyRewrite::Substitute(target,_slots,candidate) if target == v => {
            match lia_rewrite_polynomial(candidate,LiaPolyRewrite::Lift(target)) {
                Ok(p) => {
                    let ghost lift = LiaPolyRewrite::Lift(target);
                    assert(lia_rewrite_matches(p,*candidate,lift));
                    assert(lia_rewrite_width(p,*candidate,lift));
                    assert forall|extra:nat| #[trigger] lia_rewrite_width_at(p,IntPoly::Var(v),mode,extra) by {
                        assert(lia_rewrite_width_at(p,*candidate,lift,extra+_slots as nat));
                        assert(lia_poly_env_width_after(extra+_slots as nat,target as nat,p)
                            ==presburger_poly_env_len(extra+_slots as nat,*candidate));
                    }
                    assert forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(p,IntPoly::Var(v),mode,dst) by {
                        if lia_rewrite_mask_admissible(mode,dst) {
                            let old=lia_project_mask(dst,target,_slots);
                            assert(old[target as int]);
                            assert(lia_rewrite_mask_at(p,*candidate,lift,dst));
                        }
                    }
                    p
                },
                Err(error) => return Err(error),
            }
        },
        LiaPolyRewrite::Project(target,slots) | LiaPolyRewrite::Substitute(target,slots,_) => {
            match project_index(v,target,slots) {
                Ok(i) => {
                    let output=IntPoly::Var(i);
                    assert forall|extra:nat| #[trigger] lia_rewrite_width_at(output,IntPoly::Var(v),mode,extra) by {
                        lemma_lia_projected_var_width(v,i,target,slots,extra);
                    }
                    assert forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(output,IntPoly::Var(v),mode,dst) by {
                        if lia_rewrite_mask_admissible(mode,dst) {
                            lemma_lia_projected_mask(dst,v,i,target,slots);
                        }
                    }
                    output
                },
                Err(error) => return Err(error),
            }
        },
    };
    proof {
        assert forall|env:Seq<int>| #[trigger] presburger_eval_poly(out,env)
            == presburger_eval_poly(IntPoly::Var(v),lia_rewrite_environment(env,mode)) by {
            let replaced = lia_rewrite_environment(env,mode);
            match mode {
                LiaPolyRewrite::Lift(depth) => lemma_lia_lift_lookup(env,depth,v),
                LiaPolyRewrite::Project(target,slots) => lemma_lia_project_lookup(env,target,slots,0,v),
                LiaPolyRewrite::Substitute(target,slots,candidate) =>
                    lemma_lia_project_lookup(env,target,slots,
                        presburger_eval_poly(*candidate,lia_lift_environment(env,target)),v),
            }
            assert(presburger_eval_poly(IntPoly::Var(v),replaced) == presburger_env_at(replaced,v));
        }
    }
    Ok(out)
}

spec fn lia_rewrite_stack_valid(values: Seq<IntPoly>, sources: Seq<IntPoly>, mode: LiaPolyRewrite) -> bool {
    &&& values.len() == sources.len()
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger] lia_rewrite_matches(values[k],sources[k],mode)
}

proof fn lemma_lia_rewrite_stack_push(values: Seq<IntPoly>, sources: Seq<IntPoly>, out: IntPoly, p: IntPoly, mode: LiaPolyRewrite)
    requires lia_rewrite_stack_valid(values,sources,mode), lia_rewrite_matches(out,p,mode),
    ensures lia_rewrite_stack_valid(values.push(out),sources.push(p),mode),
{
}

#[verifier::spinoff_prover]
fn lia_rewrite_polynomial(poly: &IntPoly, mode: LiaPolyRewrite) -> (res: Result<IntPoly, LiaPhillyRqcError>)
    ensures
        matches!(res, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        res.is_ok() ==> lia_rewrite_matches(res.unwrap(),*poly,mode),
    decreases lia_rewrite_depth(mode), 1nat,
{
    let mut pending = Vec::new();
    let mut values: Vec<IntPoly> = Vec::new();
    let ghost mut sources: Seq<IntPoly> = Seq::empty();
    proof {
        lemma_lia_affine_push(pending@,sources,LiaAffineSource::Visit(poly));
        assert(sources.push(*poly) =~= seq![*poly]);
    }
    pending.push(LiaAffineSource::Visit(poly));
    while pending.len() > 0
        invariant
            lia_rewrite_stack_valid(values@,sources,mode),
            lia_affine_finish(pending@,sources) == Some(seq![*poly]),
        decreases lia_affine_remaining(pending@),
    {
        let ghost prior_work = pending@;
        let ghost prior_values = values@;
        let ghost prior_source = sources;
        let step = pending.pop().unwrap();
        let ghost rest = pending@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_affine_push(rest,sources,step);
        }
        let (out, Ghost(result)) = match step {
            LiaAffineSource::Visit(IntPoly::Const(c)) => {
                let out = IntPoly::Const(c.clone_int());
                let ghost p = IntPoly::Const(*c);
                assert forall|dst:Seq<bool>| #[trigger] lia_rewrite_mask_at(out,p,mode,dst) by {}
                assert forall|extra:nat| #[trigger] lia_rewrite_width_at(out,p,mode,extra) by {}
                assert forall|env:Seq<int>| #[trigger] presburger_eval_poly(out,env)
                    == presburger_eval_poly(p,lia_rewrite_environment(env,mode)) by {};
                (out,Ghost(p))
            },
            LiaAffineSource::Visit(IntPoly::Var(v)) => {
                let out = match lia_rewrite_variable(*v,mode) {
                    Ok(p) => p,
                    Err(error) => return Err(error),
                };
                (out,Ghost(IntPoly::Var(*v)))
            },
            LiaAffineSource::Visit(p) => {
                let (op, l, r) = match p {
                    IntPoly::Add(l,r) => (PolyOp::Add,&**l,&**r),
                    IntPoly::Sub(l,r) => (PolyOp::Sub,&**l,&**r),
                    IntPoly::Mul(l,r) => (PolyOp::Mul,&**l,&**r),
                    _ => unreachable!(),
                };
                let join = LiaAffineSource::Join(op);
                let left = LiaAffineSource::Visit(l);
                let right = LiaAffineSource::Visit(r);
                proof {
                    let j = rest.push(join);
                    let rr = j.push(right);
                    lemma_lia_affine_push(rest,sources.push(*l).push(*r),join);
                    lemma_lia_affine_push(j,sources.push(*l),right);
                    lemma_lia_affine_push(rr,sources,left);
                    assert(sources.push(*l).push(*r).drop_last() =~= sources.push(*l));
                    assert(sources.push(*l).drop_last() =~= sources);
                    assert(sources.push(*l).push(*r)[sources.len() as int] == *l);
                    assert(op.poly_op_spec(*l,*r) == *p);
                }
                pending.push(join);
                pending.push(right);
                pending.push(left);
                continue;
            },
            LiaAffineSource::Join(op) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                let ghost p = sources[sources.len() as int-2];
                let ghost q = sources.last();
                assert(lia_rewrite_matches(a,p,mode) && lia_rewrite_matches(b,q,mode));
                let out = op.apply(a,b);
                let ghost source = op.poly_op_spec(p,q);
                proof {
                    lemma_lia_rewrite_width_join(op,a,b,p,q,mode);
                    lemma_lia_rewrite_linear_join(op,a,b,p,q,mode);
                    sources = sources.drop_last().drop_last();
                    assert forall|k:int| 0 <= k < values@.len() implies
                        #[trigger] lia_rewrite_matches(values@[k],sources[k],mode) by {
                        assert(values@[k] == prior_values[k] && sources[k] == prior_source[k]);
                        assert(lia_rewrite_matches(prior_values[k],prior_source[k],mode));
                    }
                    assert forall|env:Seq<int>| #[trigger] presburger_eval_poly(out,env)
                        == presburger_eval_poly(source,lia_rewrite_environment(env,mode)) by {
                        assert(presburger_eval_poly(a,env)
                            == presburger_eval_poly(p,lia_rewrite_environment(env,mode)));
                        assert(presburger_eval_poly(b,env)
                            == presburger_eval_poly(q,lia_rewrite_environment(env,mode)));
                        match op { PolyOp::Add | PolyOp::Sub | PolyOp::Mul => {} }
                    }
                }
                (out,Ghost(source))
            },
        };
        proof {
            lemma_lia_rewrite_stack_push(values@,sources,out,result,mode);
            sources = sources.push(result);
        }
        values.push(out);
    }
    assert(values@.len() == 1 && lia_rewrite_matches(values@[0],*poly,mode));
    Ok(values.pop().unwrap())
}

spec fn lia_any_formula(values: Seq<IntFormula>, t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>) -> bool {
    exists|k:int| 0 <= k < values.len() && #[trigger] presburger_eval_formula(values[k],t,i,lo,hi,env)
}

spec fn lia_any_split(done: Seq<IntFormula>, remaining: Seq<IntFormula>, t: IntIndexedTrace,
    i:int,lo:int,hi:int,env:Seq<int>) -> bool {
    lia_any_formula(done,t,i,lo,hi,env) || lia_any_formula(remaining,t,i,lo,hi,env)
}

proof fn lemma_lia_any_push(values: Seq<IntFormula>, f: IntFormula, t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>)
    ensures lia_any_formula(values.push(f),t,i,lo,hi,env)
        == (lia_any_formula(values,t,i,lo,hi,env) || presburger_eval_formula(f,t,i,lo,hi,env)),
{
    let next = values.push(f);
    if lia_any_formula(next,t,i,lo,hi,env) {
        let k = choose|k:int| 0<=k<next.len() && #[trigger] presburger_eval_formula(next[k],t,i,lo,hi,env);
        if k < values.len() {
            assert(values[k] == next[k]);
            assert(lia_any_formula(values,t,i,lo,hi,env));
        } else {
            assert(next[k] == f);
        }
    }
    if lia_any_formula(values,t,i,lo,hi,env) {
        let k = choose|k:int| 0<=k<values.len() && #[trigger] presburger_eval_formula(values[k],t,i,lo,hi,env);
        assert(next[k] == values[k]);
        assert(lia_any_formula(next,t,i,lo,hi,env));
    }
    if presburger_eval_formula(f,t,i,lo,hi,env) {
        assert(next[values.len() as int] == f);
        assert(lia_any_formula(next,t,i,lo,hi,env));
    }
}

proof fn lemma_lia_any_head(values: Seq<IntFormula>, t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>)
    requires values.len() > 0,
    ensures lia_any_formula(values,t,i,lo,hi,env)
        == (lia_any_formula(values.drop_first(),t,i,lo,hi,env) || presburger_eval_formula(values[0],t,i,lo,hi,env)),
{
    let rest = values.drop_first();
    if lia_any_formula(values,t,i,lo,hi,env) {
        let k = choose|k:int| 0<=k<values.len() && #[trigger] presburger_eval_formula(values[k],t,i,lo,hi,env);
        if k > 0 {
            assert(values[k] == rest[k-1]);
            assert(lia_any_formula(rest,t,i,lo,hi,env));
        }
    }
    if lia_any_formula(rest,t,i,lo,hi,env) {
        let k = choose|k:int| 0<=k<rest.len() && #[trigger] presburger_eval_formula(rest[k],t,i,lo,hi,env);
        assert(rest[k] == values[k+1]);
        assert(lia_any_formula(values,t,i,lo,hi,env));
    }
    if presburger_eval_formula(values[0],t,i,lo,hi,env) {
        assert(lia_any_formula(values,t,i,lo,hi,env));
    }
}

#[verifier::spinoff_prover]
fn lia_disjoin_round(formulas: Vec<IntFormula>) -> (out: Vec<IntFormula>)
    requires formulas@.len() >= 2,
    ensures 1 <= out@.len() < formulas@.len(),
        forall|i:int| 0<=i<out@.len() ==> lia_forms_batch_preserved(formulas@,#[trigger] out@[i]),
        forall|t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>|
            #[trigger] lia_any_formula(out@,t,i,lo,hi,env) == lia_any_formula(formulas@,t,i,lo,hi,env),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let len = formulas.len();
    let mut next = Vec::with_capacity(len / 2 + len % 2);
    let ghost source = formulas@;
    let mut round = formulas.into_iter();
    let mut left_to_pair = len;
    while left_to_pair > 0
        invariant
            len == source.len(), len >= 2,
            left_to_pair == round.remaining().len(),
            forall|i:int| 0<=i<next@.len() ==> lia_forms_batch_preserved(source,#[trigger] next@[i]),
            round.remaining() == source.skip((len-left_to_pair) as int),
            2*next@.len() == len-left_to_pair || (left_to_pair == 0 && 2*next@.len() == len+1),
            forall|t: IntIndexedTrace, i:int, lo:int, hi:int, env:Seq<int>|
                #[trigger] lia_any_split(next@,round.remaining(),t,i,lo,hi,env)
                    == lia_any_formula(source,t,i,lo,hi,env),
        decreases left_to_pair,
    {
        let ghost prior_round = round.remaining();
        let ghost prior_next = next@;
        let left = round.next().unwrap();
        let rhs = round.next();
        let ghost prior_rhs = rhs;
        let pair = match rhs {
            Some(right) => {
                left_to_pair -= 2;
                IntFormula::Disj(Box::new(left),Box::new(right))
            },
            None => {
                left_to_pair -= 1;
                left
            },
        };
        proof {
            let at = len-left_to_pair as int;
            assert(prior_round[0]==source[source.len()-prior_round.len()]);
            if let Some(right) = prior_rhs {
                assert(prior_round[1]==source[source.len()-prior_round.len()+1]);
            }
            assert forall|d:nat| #[trigger] presburger_formula_env_len(d,pair)<=lia_batch_env_width(source,d) by {
                let cap=lia_batch_env_width(source,d);
                lemma_lia_batch_width(source,d,cap);
                assert(presburger_formula_env_len(d,left)<=cap);
                if let Some(right)=prior_rhs {
                    assert(presburger_formula_env_len(d,right)<=cap);
                }
            }
            assert forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_batch_scope_preserved(source,pair,mask,check) by {
                if lia_batch_scope_valid(source,mask,check) {
                    assert(lia_scope_property(left,mask,check));
                    if let Some(right)=prior_rhs {
                        assert(lia_scope_property(right,mask,check));
                    }
                    lemma_lia_scope_decompose(pair,mask,check);
                }
            }
            assert(lia_forms_batch_preserved(source,pair));
            assert(round.remaining() =~= source.skip(at));
        }
        next.push(pair);
        assert forall|i:int| 0<=i<next@.len() implies lia_forms_batch_preserved(source,#[trigger] next@[i]) by {
            if i<prior_next.len() { assert(next@[i]==prior_next[i]); }
        }
        proof {
            assert forall|t: IntIndexedTrace, i:int, lo:int, hi:int, env:Seq<int>|
                #[trigger] lia_any_split(next@,round.remaining(),t,i,lo,hi,env)
                    == lia_any_formula(source,t,i,lo,hi,env) by {
                lemma_lia_any_head(prior_round,t,i,lo,hi,env);
                if prior_round.len() >= 2 {
                    lemma_lia_any_head(prior_round.drop_first(),t,i,lo,hi,env);
                }
                lemma_lia_any_push(prior_next,pair,t,i,lo,hi,env);
                assert(next@ == prior_next.push(pair));
                assert(lia_any_split(prior_next,prior_round,t,i,lo,hi,env)
                    == lia_any_formula(source,t,i,lo,hi,env));
                assert(lia_any_formula(prior_round,t,i,lo,hi,env)
                    == (presburger_eval_formula(pair,t,i,lo,hi,env)
                         || lia_any_formula(round.remaining(),t,i,lo,hi,env)));
            }
        }
    }
    assert(round.remaining().len() == 0);
    assert forall|t: IntIndexedTrace, i:int, lo:int, hi:int, env:Seq<int>|
        #[trigger] lia_any_formula(next@,t,i,lo,hi,env) == lia_any_formula(source,t,i,lo,hi,env) by {
        assert(lia_any_split(next@,round.remaining(),t,i,lo,hi,env)
            == lia_any_formula(source,t,i,lo,hi,env));
        assert(!lia_any_formula(round.remaining(),t,i,lo,hi,env));
    }
    next
}

#[verifier::spinoff_prover]
fn disjoin_int(mut formulas: Vec<IntFormula>) -> (out: IntFormula)
    ensures lia_forms_batch_preserved(formulas@,out),
        forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) == lia_any_formula(formulas@,t,i,lo,hi,env),
{
    let ghost source = formulas@;
    assert forall|i:int| 0<=i<formulas@.len() implies lia_forms_batch_preserved(source,#[trigger] formulas@[i]) by {
        assert forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_batch_scope_preserved(source,source[i],mask,check) by {
            if lia_batch_scope_valid(source,mask,check) { assert(lia_scope_property(source[i],mask,check)); }
        }
        assert forall|d:nat| #[trigger] presburger_formula_env_len(d,source[i])<=lia_batch_env_width(source,d) by {
            lemma_lia_batch_width(source,d,lia_batch_env_width(source,d));
        }
    }
    while formulas.len() > 1
        invariant
            forall|i:int| 0<=i<formulas@.len() ==> lia_forms_batch_preserved(source,#[trigger] formulas@[i]),
            forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            #[trigger] lia_any_formula(formulas@,t,i,lo,hi,env) == lia_any_formula(source,t,i,lo,hi,env),
        decreases formulas.len(),
    {
        let ghost before = formulas@;
        formulas = lia_disjoin_round(formulas);
        proof {
            assert forall|i:int| 0<=i<formulas@.len() implies lia_forms_batch_preserved(source,#[trigger] formulas@[i]) by {
                assert(lia_forms_batch_preserved(before,formulas@[i]));
                assert forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_batch_scope_preserved(source,formulas@[i],mask,check) by {
                    if lia_batch_scope_valid(source,mask,check) {
                        assert forall|j:int| 0<=j<before.len() implies #[trigger] lia_scope_property(before[j],mask,check) by {
                            assert(lia_forms_batch_preserved(source,before[j]));
                            assert(lia_batch_scope_preserved(source,before[j],mask,check));
                        }
                        assert(lia_batch_scope_preserved(before,formulas@[i],mask,check));
                    }
                }
                assert forall|d:nat| #[trigger] presburger_formula_env_len(d,formulas@[i]) <=lia_batch_env_width(source,d) by {
                    let cap=lia_batch_env_width(source,d);
                    assert forall|j:int| 0<=j<before.len() implies presburger_formula_env_len(d,#[trigger] before[j])<=cap by {
                        assert(lia_forms_batch_preserved(source,before[j]));
                    }
                    lemma_lia_batch_width(before,d,cap);
                    assert(presburger_formula_env_len(d,formulas@[i])<=lia_batch_env_width(before,d));
                }
                if forall|j:int| 0<=j<source.len() ==> is_no_ex_z_spec(#[trigger] source[j]) {
                    assert forall|j:int| 0<=j<before.len() implies is_no_ex_z_spec(#[trigger] before[j]) by {}
                }
                if forall|j:int| 0<=j<source.len() ==> int_formula_moduli_valid_spec(#[trigger] source[j]) {
                    assert forall|j:int| 0<=j<before.len() implies int_formula_moduli_valid_spec(#[trigger] before[j]) by {}
                }
            }
            assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                #[trigger] lia_any_formula(formulas@,t,i,lo,hi,env) == lia_any_formula(source,t,i,lo,hi,env) by {
                assert(lia_any_formula(formulas@,t,i,lo,hi,env) == lia_any_formula(before,t,i,lo,hi,env));
            }
        }
    }
    let ghost before = formulas@;
    let out = match formulas.pop() {
        Some(f) => f,
        None => int_cmp(CmpOp::Eq,int_const(0),int_const(1)),
    };
    proof {
        if before.len()>0 {
            assert(lia_forms_batch_preserved(source,before[0]));
        } else {
            assert forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_batch_scope_preserved(source,out,mask,check) by {
                reveal(lia_scope_property);
            }
            assert forall|d:nat| #[trigger] presburger_formula_env_len(d,out)<=lia_batch_env_width(source,d) by {
                assert(presburger_formula_env_len(d,out)==0);
            }
        }
        assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) == lia_any_formula(source,t,i,lo,hi,env) by {
            if before.len() > 0 {
                lemma_lia_any_head(before,t,i,lo,hi,env);
            }
            assert(lia_any_formula(before,t,i,lo,hi,env) == lia_any_formula(source,t,i,lo,hi,env));
            if before.len() == 0 {
                reveal_with_fuel(presburger_eval_formula,2);
                assert(!presburger_eval_formula(out,t,i,lo,hi,env));
            }
        }
    }
    out
}

spec fn lia_projected_argument(src: usize, dst: usize, target: usize, slots: usize) -> bool {
    src != target && dst as int == if src < target { src as int } else { src as int - 1 + slots as int }
}

fn lia_project_arguments(
    args: &[usize], target: usize, slots: usize,
) -> (res: Result<Vec<usize>, LiaPhillyRqcError>)
    ensures
        matches!(res, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        res.is_ok() ==> {
        let out = res.unwrap()@;
        &&& out.len() == args@.len()
        &&& forall|k: int| 0 <= k < args@.len()
            ==> #[trigger] lia_projected_argument(args@[k],out[k],target,slots)
    },
{
    let mut out = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len()
        invariant i <= args@.len(), out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] lia_projected_argument(args@[k],out@[k],target,slots),
        decreases args.len()-i,
    {
        let v = match project_index(args[i],target,slots) {
            Ok(v) => v, Err(error) => return Err(error),
        };
        let ghost prior = out@;
        out.push(v);
        assert forall|k:int| 0 <= k <= i implies #[trigger] lia_projected_argument(args@[k],out@[k],target,slots) by {
            if k < i {
                assert(lia_projected_argument(args@[k],prior[k],target,slots));
                assert(out@[k] == prior[k]);
            } else {
                assert(out@[k] == v);
                assert(args@[k] == args@[i as int]);
                assert(lia_projected_argument(args@[i as int],v,target,slots));
            }
        }
        i += 1;
    }
    Ok(out)
}

proof fn lemma_lia_projected_row(
    args: Seq<usize>, mapped: Seq<usize>, target: usize, slots: usize,
    env: Seq<int>, old_value: int, snap: IntSnapshot, rel: String,
)
    requires
        args.len() == mapped.len(),
        forall|k: int| 0 <= k < args.len() ==> #[trigger] lia_projected_argument(args[k],mapped[k],target,slots),
    ensures
        presburger_formula_rel_holds(snap,rel,mapped,env)
            == presburger_formula_rel_holds(snap,rel,args,lia_project_environment(env,target,slots,old_value)),
{
    let old = lia_project_environment(env,target,slots,old_value);
    assert forall|k:int| 0 <= k < args.len() implies #[trigger] presburger_env_at(env,mapped[k])
        == presburger_env_at(old,args[k]) by {
        assert(lia_projected_argument(args[k],mapped[k],target,slots));
        lemma_lia_project_lookup(env,target,slots,old_value,args[k]);
        assert(presburger_env_at(env,mapped[k]) == lia_lookup_wide(env,mapped[k] as int));
    }
    let rows = presburger_rows_for(snap.relations_spec(),rel);
    assert forall|r:int,k:int| #![trigger rows[r]@[k]]
        0 <= r < rows.len() && 0 <= k < args.len() implies
        (rows[r]@[k].view_int() == presburger_env_at(env,mapped[k]))
         == (rows[r]@[k].view_int() == presburger_env_at(old,args[k])) by {
        assert(presburger_env_at(env,mapped[k]) == presburger_env_at(old,args[k]));
    }
}

spec fn lia_formula_masks_preserved(source:IntFormula,out:IntFormula,old:Seq<bool>,dst:Seq<bool>) -> bool {
    &&& linear_in_ex_z_view(int_formula_binder_view(source),old) ==> linear_in_ex_z_view(int_formula_binder_view(out),dst)
    &&& no_bound_ex_z_tp_view(int_formula_binder_view(source),old) ==> no_bound_ex_z_tp_view(int_formula_binder_view(out),dst)
}

spec fn lia_substitution_mask_at(source:IntFormula,out:IntFormula,target:usize,slots:usize,cp:IntPoly,dst:Seq<bool>) -> bool {
    let mode=LiaPolyRewrite::Substitute(target,slots,&cp);
    lia_rewrite_mask_admissible(mode,dst) ==> lia_formula_masks_preserved(source,out,lia_project_mask(dst,target,slots),dst)
}

proof fn lemma_lia_substitution_mask_cons(dst:Seq<bool>,target:usize,slots:usize,cp:IntPoly,active:bool)
    requires target<usize::MAX, lia_rewrite_mask_admissible(LiaPolyRewrite::Substitute(target,slots,&cp),dst),
    ensures
        lia_rewrite_mask_admissible(LiaPolyRewrite::Substitute((target+1) as usize,slots,&cp),seq![active]+dst),
        lia_project_mask(seq![active]+dst,(target+1) as usize,slots) =~= seq![active]+lia_project_mask(dst,target,slots),
{
    let next=seq![active]+dst;
    assert(next.skip(target as int+1) =~= dst.skip(target as int));
    assert(next.skip(target as int+slots as int+1) =~= dst.skip(target as int+slots as int));
    assert(next.take(target as int+1) =~= seq![active]+dst.take(target as int));
    assert(lia_project_mask(next,(target+1) as usize,slots) =~= seq![active]+lia_project_mask(dst,target,slots));
}

fn lia_substitute_leaf(
    node: &IntFormula, target: usize, slots: usize, candidate: &IntPoly,
) -> (res: Result<IntFormula, LiaPhillyRqcError>)
    requires *node is Atom || *node is Rel || *node is Tp,
    ensures
        res.is_ok() ==> forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(*node,res.unwrap(),target,slots,*candidate,dst),
        matches!(res, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        res.is_ok() ==> lia_substitution_width(*node,res.unwrap(),target,slots,*candidate),
        res.is_ok() ==> lia_candidate_forms_preserved(*node,res.unwrap()),
        res.is_ok() ==> forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            #[trigger] presburger_eval_formula(res.unwrap(),t,i,lo,hi,env) ==
                presburger_eval_formula(*node,t,i,lo,hi,
                    lia_rewrite_environment(env,LiaPolyRewrite::Substitute(target,slots,candidate))),
{
    let mode = LiaPolyRewrite::Substitute(target,slots,candidate);
    let out = match node {
        IntFormula::Atom(IntArithAtom::Cmp {op,lhs,rhs}) => {
            let l = match lia_rewrite_polynomial(lhs,mode) {
                Ok(p) => p, Err(error) => return Err(error),
            };
            let r = match lia_rewrite_polynomial(rhs,mode) {
                Ok(p) => p, Err(error) => return Err(error),
            };
            let out = int_cmp(*op,l,r);
            proof {
                assert forall|extra:nat| #[trigger] lia_substitution_width_at(*node,out,target,slots,*candidate,extra) by {
                    let out_depth=extra+target as nat+slots as nat;
                    assert(lia_rewrite_width_at(l,*lhs,mode,extra));
                    assert(lia_rewrite_width_at(r,*rhs,mode,extra));
                    assert(presburger_poly_env_len(out_depth,l)<=presburger_env_max(
                        presburger_poly_env_len(extra+target as nat+1,*lhs),presburger_poly_env_len(extra+slots as nat,*candidate)));
                    assert(presburger_poly_env_len(out_depth,r)<=presburger_env_max(
                        presburger_poly_env_len(extra+target as nat+1,*rhs),presburger_poly_env_len(extra+slots as nat,*candidate)));
                }
                assert forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(*node,out,target,slots,*candidate,dst) by {
                    assert(lia_rewrite_mask_at(l,*lhs,mode,dst));
                    assert(lia_rewrite_mask_at(r,*rhs,mode,dst));
                }
                assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                    #[trigger] presburger_eval_formula(out,t,i,lo,hi,env)
                        == presburger_eval_formula(*node,t,i,lo,hi,lia_rewrite_environment(env,mode)) by {
                    assert(presburger_eval_poly(l,env) == presburger_eval_poly(*lhs,lia_rewrite_environment(env,mode)));
                    assert(presburger_eval_poly(r,env) == presburger_eval_poly(*rhs,lia_rewrite_environment(env,mode)));
                }
            }
            out
        },
        IntFormula::Atom(IntArithAtom::Congr {expr,modulus,rem}) => {
            let p = match lia_rewrite_polynomial(expr,mode) {
                Ok(p) => p, Err(error) => return Err(error),
            };
            let ghost query_poly=p;
            assert(lia_rewrite_matches(query_poly,*expr,mode));
            assert(lia_rewrite_width(query_poly,*expr,mode));
            let out = int_congr(p,*modulus,rem.clone_int());
            proof {
                assert forall|extra:nat| #[trigger] lia_substitution_width_at(*node,out,target,slots,*candidate,extra) by {
                    assert(lia_rewrite_width_at(query_poly,*expr,mode,extra));
                    assert(presburger_poly_env_len(extra+target as nat+slots as nat,query_poly)
                        <=presburger_env_max(presburger_poly_env_len(extra+target as nat+1,*expr),
                            presburger_poly_env_len(extra+slots as nat,*candidate)));
                }
                assert forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(*node,out,target,slots,*candidate,dst) by {
                    assert(lia_rewrite_mask_at(query_poly,*expr,mode,dst));
                }
                assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                    #[trigger] presburger_eval_formula(out,t,i,lo,hi,env)
                        == presburger_eval_formula(*node,t,i,lo,hi,lia_rewrite_environment(env,mode)) by {
                    assert(presburger_eval_poly(p,env) == presburger_eval_poly(*expr,lia_rewrite_environment(env,mode)));
                }
            }
            out
        },
        IntFormula::Rel { rel,args } => {
            let mapped = match lia_project_arguments(args.as_slice(),target,slots) {
                Ok(out) => out, Err(error) => return Err(error),
            };
            let ghost view = mapped@;
            let out = IntFormula::Rel {rel:rel.clone(),args:mapped};
            proof {
                assert forall|extra:nat| #[trigger] lia_substitution_width_at(*node,out,target,slots,*candidate,extra) by {
                    lemma_lia_projected_args_width(args@,view,target,slots,extra);
                }
                assert forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(*node,out,target,slots,*candidate,dst) by {
                }
                assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                    #[trigger] presburger_eval_formula(out,t,i,lo,hi,env)
                        == presburger_eval_formula(*node,t,i,lo,hi,lia_rewrite_environment(env,mode)) by {
                    let old_value = presburger_eval_poly(*candidate,lia_lift_environment(env,target));
                    lemma_lia_projected_row(args@,view,target,slots,env,old_value,t.snapshots_spec()[i],*rel);
                }
            }
            out
        },
        IntFormula::Tp(v) => {
            let index = match project_index(*v,target,slots) {
                Ok(v) => v, Err(error) => return Err(error),
            };
            let out = IntFormula::Tp(index);
            proof {
                assert forall|extra:nat| #[trigger] lia_substitution_width_at(*node,out,target,slots,*candidate,extra) by {
                    lemma_lia_projected_var_width(*v,index,target,slots,extra);
                }
                assert forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(*node,out,target,slots,*candidate,dst) by {
                    if lia_rewrite_mask_admissible(mode,dst) {
                        lemma_lia_projected_mask(dst,*v,index,target,slots);
                    }
                }
                assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                    #[trigger] presburger_eval_formula(out,t,i,lo,hi,env)
                        == presburger_eval_formula(*node,t,i,lo,hi,lia_rewrite_environment(env,mode)) by {
                    let old = lia_rewrite_environment(env,mode);
                    lemma_lia_project_lookup(env,target,slots,
                        presburger_eval_poly(*candidate,lia_lift_environment(env,target)),*v);
                    assert(presburger_env_at(old,*v) == presburger_env_at(env,index));
                }
            }
            out
        },
        _ => unreachable!(),
    };
    Ok(out)
}

spec fn lia_candidate_expr(expr: Option<&IntPoly>) -> Option<IntPoly> {
    match expr { Some(p) => Some(*p), None => None }
}

spec fn lia_candidate_value(expr: Option<IntPoly>, delta: int, env: Seq<int>) -> int {
    match expr {
        Some(p) => presburger_eval_poly(p,env)+delta,
        None => delta,
    }
}

spec fn lia_candidate_branch(branch: IntFormula, source: IntFormula, expr: Option<IntPoly>, slots: usize, delta: int)
    -> bool {
    &&& (forall|outer:Seq<bool>| #[trigger] lia_candidate_scope_at(source,branch,expr,slots,outer))
    &&& (forall|d:nat| #[trigger] lia_candidate_width_at(source,branch,expr,slots,d))
    &&& lia_candidate_forms_preserved(source,branch)
    &&&     forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        slots <= env.len() ==> #[trigger] presburger_eval_formula(branch,t,i,lo,hi,env) ==
        presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,delta,env)]+env.skip(slots as int))
}

spec fn lia_candidate_vector(values: Seq<IntFormula>, source: IntFormula, expr: Option<IntPoly>,
    slots: usize, first: int, end: int) -> bool {
    &&& values.len() == end-first
    &&& forall|j:int| 0 <= j < values.len() ==> #[trigger]
        lia_candidate_branch(values[j],source,expr,slots,first+j)
}

#[verifier::spinoff_prover]
fn lia_enumerate_candidates(source:&IntFormula, expr: Option<&IntPoly>, slots:usize, first:i128,end:i128)
    -> (out: Result<Vec<IntFormula>,LiaPhillyRqcError>)
    requires first <= end,
    ensures
        matches!(out, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        out.is_ok() ==> lia_candidate_vector(out.unwrap()@,*source,lia_candidate_expr(expr),slots,first as int,end as int),
{
    let mut values = Vec::new();
    let mut offset = first;
    while offset < end
        invariant first <= offset <= end,
            lia_candidate_vector(values@,*source,lia_candidate_expr(expr),slots,first as int,offset as int),
        decreases end-offset,
    {
        let c = int_const(offset);
        let candidate = match expr {
            Some(p) => PolyOp::Add.apply(crate::lia_compiler::clone_int_poly(p),c),
            None => c,
        };
        let branch = match substitute_candidate(source,&candidate,slots) {
            Ok(b) => b, Err(error) => return Err(error),
        };
        proof {
            let model = lia_candidate_expr(expr);
            let k = values@.len() as int;
            assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                slots <= env.len() implies #[trigger] presburger_eval_formula(branch,t,i,lo,hi,env) ==
                    presburger_eval_formula(*source,t,i,lo,hi,seq![lia_candidate_value(model,first as int+k,env)]+env.skip(slots as int)) by {
                assert(presburger_eval_poly(c,env) == offset as int);
                reveal_with_fuel(presburger_eval_poly,2);
                assert(presburger_eval_poly(candidate,env) == lia_candidate_value(model,offset as int,env));
                lemma_lia_substitution_root(env,slots,candidate);
                assert(lia_substitution_agrees(*source,branch,0,slots,candidate));
                assert(presburger_eval_formula(branch,t,i,lo,hi,env) ==
                    presburger_eval_formula(*source,t,i,lo,hi,lia_substitute_environment(env,0,slots,candidate)));
            }
            let old = values@;
            let pushed = old.push(branch);
            assert forall|d:nat| #[trigger] lia_candidate_width_at(*source,branch,model,slots,d) by {
                assert(lia_substitution_agrees(*source,branch,0,slots,candidate));
                assert(lia_substitution_width_at(*source,branch,0,slots,candidate,d));
                match model {
                    Some(p) => { assert(presburger_poly_env_len(d+slots as nat,candidate)==presburger_poly_env_len(d+slots as nat,p)); },
                    None => { assert(presburger_poly_env_len(d+slots as nat,candidate)==0); },
                }
            }
            assert forall|outer:Seq<bool>| #[trigger] lia_candidate_scope_at(*source,branch,model,slots,outer) by {
                if lia_candidate_mask_valid(model,slots as nat,outer) {
                    let dst=lia_inert_slots(slots as nat)+outer;
                    assert(dst.skip(0) =~= dst);
                    assert(dst.skip(slots as int) =~= outer);
                    assert(lia_project_mask(dst,0,slots) =~= seq![true]+outer);
                    assert(lia_candidate_mask_valid(model,slots as nat,outer));
                    reveal_with_fuel(presburger_poly_binder_view,3);
                    reveal_with_fuel(int_poly_linear_in,3);
                    match model {
                        Some(p) => { assert(int_poly_linear_in(presburger_poly_binder_view(p),dst)); assert(int_poly_linear_in(presburger_poly_binder_view(candidate),dst)); },
                        None => { assert(int_poly_linear_in(presburger_poly_binder_view(candidate),dst)); },
                    }
                    assert(lia_substitution_agrees(*source,branch,0,slots,candidate));
                    assert(lia_substitution_mask_at(*source,branch,0,slots,candidate,dst));
                }
            }
            assert(lia_candidate_branch(branch,*source,model,slots,first as int+k));
            assert forall|j:int| 0 <= j < pushed.len() implies #[trigger]
                lia_candidate_branch(pushed[j],*source,model,slots,first as int+j) by {
                if j < k {
                    assert(pushed[j] == old[j]);
                    assert(lia_candidate_branch(old[j],*source,model,slots,first as int+j));
                } else { assert(pushed[j] == branch); }
            }
            assert(lia_candidate_vector(pushed,*source,model,slots,first as int,offset as int+1));
        }
        values.push(branch);
        offset += 1;
    }
    Ok(values)
}

proof fn lemma_lia_offset_candidates(values: Seq<IntFormula>, source: IntFormula, expr: Option<IntPoly>,
    slots: usize, first: int, end: int, t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>)
    requires slots <= env.len(), lia_candidate_vector(values,source,expr,slots,first,end),
    ensures lia_any_formula(values,t,i,lo,hi,env) ==
        (exists|k:int| #[trigger] presburger_int_range(k,first,end) &&
            presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,k,env)]+env.skip(slots as int))),
{
    if lia_any_formula(values,t,i,lo,hi,env) {
        let j = choose|j:int| 0 <= j < values.len() && #[trigger] presburger_eval_formula(values[j],t,i,lo,hi,env);
        let k = first+j;
        assert(presburger_int_range(k,first,end));
        assert(lia_candidate_branch(values[j],source,expr,slots,k));
        assert(presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,k,env)]+env.skip(slots as int)));
    }
    if exists|k:int| #[trigger] presburger_int_range(k,first,end) &&
        presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,k,env)]+env.skip(slots as int))
    {
        let k = choose|k:int| #[trigger] presburger_int_range(k,first,end) &&
            presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,k,env)]+env.skip(slots as int));
        let j = k-first;
        assert(0 <= j < values.len());
        assert(lia_candidate_branch(values[j],source,expr,slots,first+j));
        assert(lia_candidate_branch(values[j],source,expr,slots,k));
        assert(presburger_eval_formula(values[j],t,i,lo,hi,env));
    }
}

struct IntTemplate {
    slots: usize,
    expr: IntPoly,
}

spec fn lia_substitute_environment(env: Seq<int>, target: usize, slots: usize, candidate: IntPoly) -> Seq<int> {
    lia_project_environment(env,target,slots,presburger_eval_poly(candidate,lia_lift_environment(env,target)))
}

spec fn lia_substitution_agrees(source: IntFormula, query: IntFormula, target: usize, slots: usize,
    candidate: IntPoly) -> bool {
    &&& (forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(source,query,target,slots,candidate,dst))
    &&& lia_substitution_width(source,query,target,slots,candidate)
    &&& lia_candidate_forms_preserved(source,query)
    &&&     forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        #[trigger] presburger_eval_formula(query,t,i,lo,hi,env) ==
            presburger_eval_formula(source,t,i,lo,hi,lia_substitute_environment(env,target,slots,candidate))
}

spec fn lia_substitution_children(source: IntFormula, children: Children<IntFormula>, target: usize,
    slots: usize,candidate: IntPoly) -> bool {
    match (source, children) {
        (IntFormula::ExAdom(p) | IntFormula::ExZ(p), Children::Unary(q)) => target < usize::MAX
            && lia_substitution_agrees(*p,q,(target+1) as usize,slots,candidate),
        (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
         | IntFormula::Eventually(_,p), Children::Unary(q)) => lia_substitution_agrees(*p,q,target,slots,candidate),
        (IntFormula::Conj(p,r) | IntFormula::Disj(p,r) | IntFormula::Since(_,p,r)
         | IntFormula::Until(_,p,r), Children::Binary(a,b)) =>
            lia_substitution_agrees(*p,a,target,slots,candidate) && lia_substitution_agrees(*r,b,target,slots,candidate),
        _ => false,
    }
}

spec fn lia_rebuild_spec(node: IntFormula, children: Children<IntFormula>) -> Option<IntFormula> {
    match (node, children) {
        (IntFormula::Neg(_), Children::Unary(p)) => Some(IntFormula::Neg(Box::new(p))),
        (IntFormula::ExAdom(_), Children::Unary(p)) => Some(IntFormula::ExAdom(Box::new(p))),
        (IntFormula::ExZ(_), Children::Unary(p)) => Some(IntFormula::ExZ(Box::new(p))),
        (IntFormula::Prev(iv, _), Children::Unary(p)) => Some(IntFormula::Prev(iv,Box::new(p))),
        (IntFormula::Once(iv, _), Children::Unary(p)) => Some(IntFormula::Once(iv,Box::new(p))),
        (IntFormula::Next(iv, _), Children::Unary(p)) => Some(IntFormula::Next(iv,Box::new(p))),
        (IntFormula::Eventually(iv, _), Children::Unary(p)) => Some(IntFormula::Eventually(iv,Box::new(p))),
        (IntFormula::Conj(_, _), Children::Binary(p,q)) => Some(IntFormula::Conj(Box::new(p),Box::new(q))),
        (IntFormula::Disj(_, _), Children::Binary(p,q)) => Some(IntFormula::Disj(Box::new(p),Box::new(q))),
        (IntFormula::Since(iv,_,_), Children::Binary(p,q)) => Some(IntFormula::Since(iv,Box::new(p),Box::new(q))),
        (IntFormula::Until(iv,_,_), Children::Binary(p,q)) => Some(IntFormula::Until(iv,Box::new(p),Box::new(q))),
        _ => None,
    }
}

spec fn lia_same_evaluation(source:IntFormula,target:IntFormula,t:IntIndexedTrace,i:int,lo:int,hi:int,
    old:Seq<int>,new:Seq<int>) -> bool {
    forall|j:int| (lo<=i<hi ==> lo<=j<hi) ==> #[trigger] presburger_eval_formula(target,t,j,lo,hi,new) ==
        presburger_eval_formula(source,t,j,lo,hi,old)
}

spec fn lia_scoped_children_eq(source:IntFormula,children:Children<IntFormula>,
    t:IntIndexedTrace,i:int,lo:int,hi:int,old:Seq<int>,new:Seq<int>) -> bool {
    match (source,children) {
        (IntFormula::ExAdom(p),Children::Unary(q)) =>
            forall|a:int| #![trigger Seq::<int>::empty().push(a)] presburger_value_in_window(t,lo,hi,a) ==>
                presburger_eval_formula(q,t,i,lo,hi,seq![a]+new) == presburger_eval_formula(*p,t,i,lo,hi,seq![a]+old),
        (IntFormula::ExZ(p),Children::Unary(q)) =>
            forall|a:int| #![trigger Seq::<int>::empty().push(a)]
                presburger_eval_formula(q,t,i,lo,hi,seq![a]+new) == presburger_eval_formula(*p,t,i,lo,hi,seq![a]+old),
        (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
         | IntFormula::Eventually(_,p), Children::Unary(q)) => lia_same_evaluation(*p,q,t,i,lo,hi,old,new),
        (IntFormula::Conj(p,r) | IntFormula::Disj(p,r) | IntFormula::Since(_,p,r)
         | IntFormula::Until(_,p,r), Children::Binary(a,b)) =>
            lia_same_evaluation(*p,a,t,i,lo,hi,old,new) && lia_same_evaluation(*r,b,t,i,lo,hi,old,new),
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_scope_point(
    source: IntFormula, children: Children<IntFormula>, query: IntFormula,
    t: IntIndexedTrace, i: int, lo: int, hi: int, old: Seq<int>, env: Seq<int>,
)
    requires
        lia_rebuild_spec(source,children) == Some(query),
        lia_scoped_children_eq(source,children,t,i,lo,hi,old,env),
    ensures presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,old),
{
    reveal_with_fuel(presburger_eval_formula, 2);
    match (source,children) {
        (IntFormula::Neg(p),Children::Unary(q)) => {
            assert(presburger_eval_formula(q,t,i,lo,hi,env)
                == presburger_eval_formula(*p,t,i,lo,hi,old));
            assert(presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,old));
        },
        (IntFormula::ExAdom(p) | IntFormula::ExZ(p),Children::Unary(q)) => {
            assert(presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,old));
        },
        (IntFormula::Prev(_,p),Children::Unary(q)) => {
            assert(lo < i ==> presburger_eval_formula(q,t,i-1,lo,hi,env)
                == presburger_eval_formula(*p,t,i-1,lo,hi,old));
            assert(presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,old));
        },
        (IntFormula::Next(_,p),Children::Unary(q)) => {
            assert(i+1 < hi ==> presburger_eval_formula(q,t,i+1,lo,hi,env)
                == presburger_eval_formula(*p,t,i+1,lo,hi,old));
            assert(presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,old));
        },
        (IntFormula::Once(iv,p),Children::Unary(q)) => {
            if presburger_eval_formula(source,t,i,lo,hi,old) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_formula(*p,t,j,lo,hi,old));
                assert(presburger_eval_formula(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,old));
                assert(presburger_eval_formula(query,t,i,lo,hi,env));
            }
            if presburger_eval_formula(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_formula(q,t,j,lo,hi,env));
                assert(presburger_eval_formula(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,old));
                assert(presburger_eval_formula(source,t,i,lo,hi,old));
            }
        },
        (IntFormula::Eventually(iv,p),Children::Unary(q)) => {
            if presburger_eval_formula(source,t,i,lo,hi,old) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_formula(*p,t,j,lo,hi,old));
                assert(presburger_eval_formula(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,old));
                assert(presburger_eval_formula(query,t,i,lo,hi,env));
            }
            if presburger_eval_formula(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_formula(q,t,j,lo,hi,env));
                assert(presburger_eval_formula(q,t,j,lo,hi,env) == presburger_eval_formula(*p,t,j,lo,hi,old));
                assert(presburger_eval_formula(source,t,i,lo,hi,old));
            }
        },
        (IntFormula::Conj(p,r) | IntFormula::Disj(p,r), Children::Binary(a,b)) => {
            assert(presburger_eval_formula(a,t,i,lo,hi,env) == presburger_eval_formula(*p,t,i,lo,hi,old));
            assert(presburger_eval_formula(b,t,i,lo,hi,env) == presburger_eval_formula(*r,t,i,lo,hi,old));
            assert(presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,old));
        },
        (IntFormula::Since(iv,p,r), Children::Binary(a,b)) => {
            if presburger_eval_formula(source,t,i,lo,hi,old) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_formula(*r,t,j,lo,hi,old) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_formula(*p,t,k,lo,hi,old)))));
                assert(presburger_eval_formula(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,old));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && j < k <= i implies presburger_eval_formula(a,t,k,lo,hi,env) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,old) == presburger_eval_formula(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_formula(query,t,i,lo,hi,env));
            }
            if presburger_eval_formula(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (j <= i && iv.contains_rat_spec(rat_sub(t.ts_spec()[i].view_rat(),t.ts_spec()[j].view_rat())) && presburger_eval_formula(b,t,j,lo,hi,env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (j < k ==> (k <= i ==> presburger_eval_formula(a,t,k,lo,hi,env)))));
                assert(presburger_eval_formula(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,old));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && j < k <= i implies presburger_eval_formula(*p,t,k,lo,hi,old) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,old) == presburger_eval_formula(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_formula(source,t,i,lo,hi,old));
            }
        },
        (IntFormula::Until(iv,p,r), Children::Binary(a,b)) => {
            if presburger_eval_formula(source,t,i,lo,hi,old) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_formula(*r,t,j,lo,hi,old) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_formula(*p,t,k,lo,hi,old)))));
                assert(presburger_eval_formula(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,old));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && i <= k < j implies presburger_eval_formula(a,t,k,lo,hi,env) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,old) == presburger_eval_formula(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_formula(query,t,i,lo,hi,env));
            }
            if presburger_eval_formula(query,t,i,lo,hi,env) {
                let j = choose|j:int| #[trigger] presburger_int_range(j,lo,hi) && (i <= j && iv.contains_rat_spec(rat_sub(t.ts_spec()[j].view_rat(),t.ts_spec()[i].view_rat())) && presburger_eval_formula(b,t,j,lo,hi,env) && (forall|k: int| #[trigger] presburger_int_range(k,lo,hi) ==> (i <= k ==> (k < j ==> presburger_eval_formula(a,t,k,lo,hi,env)))));
                assert(presburger_eval_formula(b,t,j,lo,hi,env) == presburger_eval_formula(*r,t,j,lo,hi,old));
                assert forall|k:int| #[trigger] presburger_int_range(k,lo,hi) && i <= k < j implies presburger_eval_formula(*p,t,k,lo,hi,old) by {
                    assert(presburger_eval_formula(*p,t,k,lo,hi,old) == presburger_eval_formula(a,t,k,lo,hi,env));
                }
                assert(presburger_eval_formula(source,t,i,lo,hi,old));
            }
        },
        _ => assert(false),
    }
}

proof fn lemma_lia_substitute_point(
    source: IntFormula, children: Children<IntFormula>, query: IntFormula,
    target: usize, slots: usize, candidate: IntPoly,
    t: IntIndexedTrace, i: int, lo: int, hi: int, env: Seq<int>,
)
    requires
        lia_rebuild_spec(source,children) == Some(query),
        lia_substitution_children(source,children,target,slots,candidate),
    ensures presburger_eval_formula(query,t,i,lo,hi,env) == presburger_eval_formula(source,t,i,lo,hi,
        lia_substitute_environment(env,target,slots,candidate)),
{
    let old = lia_substitute_environment(env,target,slots,candidate);
    match (source,children) {
        (IntFormula::ExAdom(p) | IntFormula::ExZ(p),Children::Unary(q)) => {
            let child = (target+1) as usize;
            assert forall|z:int| #![trigger Seq::<int>::empty().push(z)]
                presburger_eval_formula(q,t,i,lo,hi,seq![z]+env) ==
                    presburger_eval_formula(*p,t,i,lo,hi,seq![z]+old) by {
                lemma_lia_environment_binder(env,z,target,child,slots,candidate);
                assert(lia_substitution_agrees(*p,q,child,slots,candidate));
                assert(presburger_eval_formula(q,t,i,lo,hi,seq![z]+env) ==
                    presburger_eval_formula(*p,t,i,lo,hi,lia_substitute_environment(seq![z]+env,child,slots,candidate)));
            }
        },
        _ => {},
    }
    lemma_lia_scope_point(source,children,query,t,i,lo,hi,old,env);
}

fn lia_rebuild_nonleaf(node: &IntFormula, children: Children<IntFormula>)
    -> (out: Result<IntFormula, LiaPhillyRqcError>)
    ensures match out {
        Ok(q) => lia_rebuild_spec(*node,children) == Some(q),
        Err(error) => error == LiaPhillyRqcError::InvalidPlan && lia_rebuild_spec(*node,children).is_none(),
    },
{
    let out = match (node,children) {
        (IntFormula::Neg(_), Children::Unary(p)) => IntFormula::Neg(Box::new(p)),
        (IntFormula::ExAdom(_), Children::Unary(p)) => IntFormula::ExAdom(Box::new(p)),
        (IntFormula::ExZ(_), Children::Unary(p)) => IntFormula::ExZ(Box::new(p)),
        (IntFormula::Prev(iv, _), Children::Unary(p)) => IntFormula::Prev(lia_clone_interval(iv),Box::new(p)),
        (IntFormula::Once(iv, _), Children::Unary(p)) => IntFormula::Once(lia_clone_interval(iv),Box::new(p)),
        (IntFormula::Next(iv, _), Children::Unary(p)) => IntFormula::Next(lia_clone_interval(iv),Box::new(p)),
        (IntFormula::Eventually(iv, _), Children::Unary(p)) => IntFormula::Eventually(lia_clone_interval(iv),Box::new(p)),
        (IntFormula::Conj(_, _), Children::Binary(p,q)) => IntFormula::Conj(Box::new(p),Box::new(q)),
        (IntFormula::Disj(_, _), Children::Binary(p,q)) => IntFormula::Disj(Box::new(p),Box::new(q)),
        (IntFormula::Since(iv,_,_), Children::Binary(p,q)) => IntFormula::Since(lia_clone_interval(iv),Box::new(p),Box::new(q)),
        (IntFormula::Until(iv,_,_), Children::Binary(p,q)) => IntFormula::Until(lia_clone_interval(iv),Box::new(p),Box::new(q)),
        _ => return Err(LiaPhillyRqcError::InvalidPlan),
    };
    Ok(out)
}

spec fn db_valid_eval(t: IntIndexedTrace,i: int,sep_tp: bool) -> bool {
    t.wf_spec() && 0<=i<t.ts_spec().len() && (sep_tp ==> int_times_in_data_domain_spec(t))
}

spec fn db_eval(f: IntFormula,t: IntIndexedTrace,i: int,env: Seq<int>) -> bool {
    presburger_eval_formula(f,t,i,0,t.ts_spec().len() as int,env)
}

spec fn db_agrees(f: IntFormula,g: IntFormula,d: usize,sep_tp: bool) -> bool {
    &&& (!sep_tp ==> forall|mask:Seq<bool>| no_bound_ex_z_tp_view(int_formula_binder_view(f),mask)
        ==> #[trigger] no_bound_ex_z_tp_view(int_formula_binder_view(g),mask))
    &&& lia_no_target_db(g,d)
    &&& (is_no_ex_z_spec(f) ==> is_no_ex_z_spec(g))
    &&& (int_formula_moduli_valid_spec(f) ==> int_formula_moduli_valid_spec(g))
    &&& (forall|mask: Seq<bool>| linear_in_ex_z_view(int_formula_binder_view(f),mask)
        ==> #[trigger] linear_in_ex_z_view(int_formula_binder_view(g),mask))
    &&& (forall|k: nat| k>d ==> #[trigger] presburger_formula_env_len(k,g) <= presburger_formula_env_len(k,f))
    &&& (forall|t: IntIndexedTrace,i: int,env: Seq<int>| db_valid_eval(t,i,sep_tp)
        ==> #[trigger] db_eval(g,t,i,env) == #[trigger] db_eval(f,t,i,env))
}

spec fn db_guard(d: usize,g: IntFormula) -> IntFormula {
    IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq, lhs: IntPoly::Var(0), rhs: IntPoly::Var(d),
        })), Box::new(g))))
}

proof fn lemma_db_guard(d: usize,q: IntFormula,t: IntIndexedTrace,i: int,env: Seq<int>)
    requires d<usize::MAX,
    ensures db_eval(db_guard((d+1) as usize,q),t,i,env) ==
        (presburger_value_in_window(t,0,t.ts_spec().len() as int,presburger_env_at(env,d))
            && db_eval(q,t,i,seq![presburger_env_at(env,d)]+env)),
{
    let next = (d+1) as usize;
    let x = presburger_env_at(env,d);
    let hi = t.ts_spec().len() as int;
    let cmp = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,lhs: IntPoly::Var(0),rhs: IntPoly::Var(next),
    });
    let body = IntFormula::Conj(Box::new(cmp),Box::new(q));
    assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
        db_eval(body,t,i,seq![a]+env) ==
            (a==x && db_eval(q,t,i,seq![a]+env)) by {
        assert(presburger_env_at(seq![a]+env,next)==x);
        assert(db_eval(cmp,t,i,seq![a]+env)==(a==x));
    }
    if db_eval(db_guard(next,q),t,i,env) {
        let a = choose|a: int| #![trigger Seq::<int>::empty().push(a)]
            presburger_value_in_window(t,0,hi,a) && db_eval(body,t,i,seq![a]+env);
        assert(a==x);
    }
    assert(db_eval(body,t,i,seq![x]+env)==db_eval(q,t,i,seq![x]+env));
}

proof fn lemma_db_member(rels: Seq<(String,Vec<Vec<ExactInt>>)>,name: String,r: int)
    requires 0<=r<presburger_rows_for(rels,name).len(),
    ensures exists|k:int| 0<=k<rels.len() &&
        #[trigger] rels[k].1@ == presburger_rows_for(rels,name),
    decreases rels.len(),
{
    if rels.len()>0 {
        if rels[0].0@ == name@ {
            assert(rels[0].1@ == presburger_rows_for(rels,name));
        } else {
            lemma_db_member(rels.drop_first(),name,r);
            let k = choose|k:int| 0<=k<rels.drop_first().len() &&
                #[trigger] rels.drop_first()[k].1@ == presburger_rows_for(rels.drop_first(),name);
            assert(rels[k+1]==rels.drop_first()[k]);
            assert(rels[k+1].1@ == presburger_rows_for(rels,name));
        }
    }
}

proof fn lemma_db_active(t: IntIndexedTrace,i: int,rel: String,args: Seq<usize>,env: Seq<int>,v: usize)
    requires 0<=i<t.snapshots_spec().len(), args.contains(v),
        presburger_formula_rel_holds(t.snapshots_spec()[i],rel,args,env),
    ensures int_snapshot_contains_spec(t.snapshots_spec()[i],presburger_env_at(env,v)),
{
    let rs = t.snapshots_spec()[i].relations_spec();
    let rows = presburger_rows_for(rs,rel);
    let r = choose|r: int| 0<=r<rows.len() && (#[trigger] rows[r])@.len() == args.len()
        && (forall|k: int| 0<=k<args.len() ==> (#[trigger] rows[r]@[k]).view_int() == presburger_env_at(env,args[k]));
    let k = choose|k:int| 0<=k<args.len() && args[k]==v;
    lemma_db_member(rs,rel,r);
    let index = choose|j:int| 0<=j<rs.len() && #[trigger] rs[j].1@ == rows;
    assert(rows[r]@[k].view_int()==presburger_env_at(env,v));
    assert(rs[index].1@[r]@[k].view_int()==presburger_env_at(env,v));
}

spec fn db_mapped(a: usize,b: usize,d: usize,n: usize) -> bool {
    if a==d {b<n} else {b as int==a as int+n}
}

spec fn db_extended(env: Seq<int>,d: usize,n: nat) -> Seq<int> {
    Seq::new(n,|_:int| presburger_env_at(env,d))+env
}

proof fn lemma_db_mapped_rel(s: IntSnapshot,rel: String,old: Seq<usize>,new: Seq<usize>,
    d: usize,n: usize,env: Seq<int>)
    requires new.len()==old.len(),
        forall|k: int| 0<=k<old.len() ==> #[trigger] db_mapped(old[k],new[k],d,n),
    ensures presburger_formula_rel_holds(s,rel,old,env)
        == presburger_formula_rel_holds(s,rel,new,db_extended(env,d,n as nat)),
{
    let e = db_extended(env,d,n as nat);
    assert forall|k: int| 0<=k<old.len() implies
        #[trigger] presburger_env_at(e,new[k]) == presburger_env_at(env,old[k]) by {
        assert(db_mapped(old[k],new[k],d,n));
    }
    let rows=presburger_rows_for(s.relations_spec(),rel);
    assert forall|r:int,k:int| #![trigger rows[r]@[k]]
        0<=r<rows.len() && 0<=k<old.len() implies
        (rows[r]@[k].view_int()==presburger_env_at(e,new[k])) ==
        (rows[r]@[k].view_int()==presburger_env_at(env,old[k])) by {
        assert(presburger_env_at(e,new[k])==presburger_env_at(env,old[k]));
    }
}

spec fn db_needs(args: Seq<usize>,k: nat) -> nat {
    args.fold_left(0nat,|a:nat,v:usize| presburger_env_max(a,presburger_var_req(k,v as nat)))
}

proof fn lemma_db_mapped_width(old: Seq<usize>,new: Seq<usize>, d: usize,n: usize,k:nat)
    requires new.len()==old.len(),
        forall|i: int| 0<=i<old.len() ==> #[trigger] db_mapped(old[i],new[i],d,n),
    ensures db_needs(new,k+n as nat)<=db_needs(old,k),
    decreases old.len(),
{
    if old.len()>0 {
        assert forall|i: int| 0<=i<old.drop_last().len()
            implies #[trigger] db_mapped(old.drop_last()[i],new.drop_last()[i],d,n) by {
            assert(db_mapped(old[i],new[i],d,n));
        }
        lemma_db_mapped_width(old.drop_last(),new.drop_last(),d,n,k);
        assert(old.drop_last().push(old.last()) =~= old);
        assert(new.drop_last().push(new.last()) =~= new);
        assert(db_mapped(old.last(),new.last(),d,n));
        assert(presburger_var_req(k+n as nat,new.last() as nat)<=presburger_var_req(k,old.last() as nat));
    }
}

spec fn db_stage(f: IntFormula,g: IntFormula,d: usize,n: nat,sep_tp: bool) -> bool {
    &&& (!sep_tp ==> forall|mask:Seq<bool>| #[trigger] no_bound_ex_z_tp_view(int_formula_binder_view(g),mask))
    &&& d+n<=usize::MAX
    &&& lia_no_target_db(g,(d+n) as usize)
    &&& is_no_ex_z_spec(g)
    &&& int_formula_moduli_valid_spec(g)
    &&& (forall|mask: Seq<bool>| #[trigger] linear_in_ex_z_view(int_formula_binder_view(g),mask))
    &&& (forall|k: nat| k>d ==> #[trigger] presburger_formula_env_len(k+n,g) <= presburger_formula_env_len(k,f))
    &&& (forall|t: IntIndexedTrace,i: int,env: Seq<int>| db_valid_eval(t,i,sep_tp) ==>
        #[trigger] db_eval(f,t,i,env) == db_eval(g,t,i,db_extended(env,d,n)))
    &&& (n>0 ==> forall|t: IntIndexedTrace,i: int,env: Seq<int>|
        db_valid_eval(t,i,sep_tp) && #[trigger] db_eval(f,t,i,env) ==>
        presburger_value_in_window(t,0,t.ts_spec().len() as int,presburger_env_at(env,d)))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_db_wrap(f:IntFormula,q:IntFormula,d:usize,n:nat,sep_tp:bool)
    requires n>0,db_stage(f,q,d,n,sep_tp),
    ensures db_stage(f,db_guard((d+n) as usize,q),d,(n-1) as nat,sep_tp),
{
    let m=(n-1) as nat;
    let j=(d+n) as usize;
    let g=db_guard(j,q);
    reveal_with_fuel(lia_no_target_db,3);
    reveal_with_fuel(int_formula_moduli_valid_spec,3);
    reveal_with_fuel(int_formula_binder_view,3);
    reveal_with_fuel(no_bound_ex_z_tp_view,3);
    if !sep_tp {
        assert forall|m:Seq<bool>| #[trigger] no_bound_ex_z_tp_view(int_formula_binder_view(g),m) by {
            assert(no_bound_ex_z_tp_view(int_formula_binder_view(q),seq![false]+m));
        }
    }
    reveal_with_fuel(linear_in_ex_z_view,3);
    reveal_with_fuel(no_ex_z_view,3);
    reveal_with_fuel(presburger_formula_env_len,3);
    assert(lia_no_target_db(g,(d+m) as usize));
    assert(is_no_ex_z_spec(g));
    assert(int_formula_moduli_valid_spec(g));
    assert forall|mask: Seq<bool>| #[trigger] linear_in_ex_z_view(int_formula_binder_view(g),mask) by {
        assert(linear_in_ex_z_view(int_formula_binder_view(q),seq![false]+mask));
    }
    assert forall|k: nat| k>d implies
        #[trigger] presburger_formula_env_len(k+m,g)<=presburger_formula_env_len(k,f) by {
        assert(presburger_formula_env_len(k+n,q)<=presburger_formula_env_len(k,f));
    }
    assert forall|t: IntIndexedTrace,i:int,env:Seq<int>| db_valid_eval(t,i,sep_tp) implies
        #[trigger] db_eval(f,t,i,env)==db_eval(g,t,i,db_extended(env,d,m)) by {
        let e = db_extended(env,d,m);
        let y = (d+m) as usize;
        assert(presburger_env_at(e,y)==presburger_env_at(env,d));
        assert(seq![presburger_env_at(env,d)]+e =~= db_extended(env,d,n)) by {
            assert forall|a:int| 0<=a<e.len()+1 implies
                (#[trigger] (seq![presburger_env_at(env,d)]+e)[a])==db_extended(env,d,n)[a] by {
                if a>0 {assert((seq![presburger_env_at(env,d)]+e)[a]==e[a-1]);}
            }
        }
        lemma_db_guard(y,q,t,i,e);
    }
}

proof fn lemma_db_stage_done(f:IntFormula,q:IntFormula,d:usize,sep_tp:bool)
    requires db_stage(f,q,d,0,sep_tp),
    ensures db_agrees(f,q,d,sep_tp),
{
    assert forall|k: nat| k>d implies #[trigger] presburger_formula_env_len(k,q) <= presburger_formula_env_len(k,f) by {
        assert(presburger_formula_env_len(k+0nat,q)<=presburger_formula_env_len(k,f));
    }
    assert forall|t: IntIndexedTrace,i:int,env:Seq<int>| db_valid_eval(t,i,sep_tp) implies
        #[trigger] db_eval(q,t,i,env)==#[trigger] db_eval(f,t,i,env) by {
        assert(db_extended(env,d,0) =~= env);
    }
}

proof fn lemma_db_start(f: IntFormula,g:IntFormula,d:usize,n:usize,sep_tp:bool)
    requires f is Rel,g is Rel,f->Rel_rel == g->Rel_rel,
        d+n<=usize::MAX,(f->Rel_args)@.len()==(g->Rel_args)@.len(),
        n>0 ==> (f->Rel_args)@.contains(d),
        forall|j:int| 0<=j<(f->Rel_args)@.len() ==> #[trigger] db_mapped((f->Rel_args)@[j],(g->Rel_args)@[j],d,n),
    ensures db_stage(f,g,d,n as nat,sep_tp),
{
    let rel=f->Rel_rel;
    let x=(f->Rel_args)@;
    let y=(g->Rel_args)@;
    assert forall|j:int| 0<=j<y.len() implies #[trigger] y[j] != d+n by {
        assert(db_mapped(x[j],y[j],d,n));
    }
    assert forall|k:nat| k>d implies
        #[trigger] presburger_formula_env_len(k+n as nat,g)<=presburger_formula_env_len(k,f) by {
        lemma_db_mapped_width(x,y,d,n,k);
    }
    assert forall|t: IntIndexedTrace,i:int,env:Seq<int>| db_valid_eval(t,i,sep_tp) implies
        #[trigger] db_eval(f,t,i,env)==db_eval(g,t,i,db_extended(env,d,n as nat)) by {
        lemma_db_mapped_rel(t.snapshots_spec()[i],rel,x,y,d,n,env);
    }
    if n>0 {
        assert forall|t:IntIndexedTrace,i:int,env:Seq<int>|
            db_valid_eval(t,i,sep_tp) && #[trigger] db_eval(f,t,i,env) implies
            presburger_value_in_window(t,0,t.ts_spec().len() as int,presburger_env_at(env,d)) by {
            lemma_db_active(t,i,rel,x,env,d);
        }
    }
}

spec fn db_count(xs: Seq<usize>,d: usize) -> nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {db_count(xs.drop_last(),d) + if xs.last()==d {1nat} else {0nat}}
}

proof fn lemma_db_count(xs:Seq<usize>,d:usize,k:int)
    requires 0<=k<=xs.len(),
    ensures db_count(xs.take(k),d)<=k, db_count(xs.take(k),d)<=db_count(xs,d),
        db_count(xs,d)>0 ==> xs.contains(d),
    decreases xs.len(),
{
    if xs.len()>0 {
        assert(xs.drop_last().push(xs.last()) =~= xs);
        if k<xs.len() {
            lemma_db_count(xs.drop_last(),d,k);
            assert(xs.drop_last().take(k) =~= xs.take(k));
        } else {
            lemma_db_count(xs.drop_last(),d,k-1);
            assert(xs.take(k) =~= xs);
            assert(xs.drop_last().take(k-1) =~= xs.drop_last());
        }
    }
}

#[allow(non_shorthand_field_patterns)]
fn db_separate_relation(f:&IntFormula,d:usize,_sep_tp:bool) -> (res: Result<IntFormula,LiaPhillyRqcError>)
    requires *f is Rel,
    ensures match res {
        Ok(g)=>db_agrees(*f,g,d,_sep_tp),
        Err(e)=>e==LiaPhillyRqcError::BinderIndexOverflow,
    },
{
    let IntFormula::Rel {rel,args} = f else { unreachable!() };
    let ghost xs = args@;
    let mut n=0usize;
    let mut i=0usize;
    while i<args.len()
        invariant i<=xs.len(), xs==args@, n<=i, n==db_count(xs.take(i as int),d),
        decreases args.len()-i,
    {
        assert(xs.take(i as int+1).drop_last() =~= xs.take(i as int));
        assert(xs.take(i as int+1).last()==xs[i as int]);
        if args[i]==d { n+=1; }
        i+=1;
    }
    assert(xs.take(i as int) =~= xs);
    proof {lemma_db_count(xs,d,i as int);}
    let mut mapped=Vec::with_capacity(args.len());
    let mut rank=0usize;
    let mut j=0usize;
    while j<args.len()
        invariant
            j<=xs.len(), mapped@.len()==j, xs==args@,
            n==db_count(xs,d),rank==db_count(xs.take(j as int),d),
            forall|k:int| 0<=k<j ==> #[trigger] db_mapped(xs[k],mapped@[k],d,n),
        decreases args.len()-j,
    {
        let v=args[j];
        proof {
            lemma_db_count(xs,d,j as int+1);
            assert(xs.take(j as int+1).drop_last() =~= xs.take(j as int));
            assert(xs.take(j as int+1).last()==xs[j as int]);
        }
        let next=if v==d {
            let at=rank;
            rank+=1;
            at
        } else { add_index(v,n)? };
        let ghost prior=mapped@;
        mapped.push(next);
        assert forall|k:int| 0<=k<=j implies #[trigger] db_mapped(xs[k],mapped@[k],d,n) by {
            if k<j { assert(db_mapped(xs[k],prior[k],d,n)); }
        }
        j+=1;
    }
    let mut q=IntFormula::Rel{rel:rel.clone(),args:mapped};
    let mut k=n;
    let mut index=add_index(d,k)?;
    proof { lemma_db_start(*f,q,d,n,_sep_tp); }
    while k>0
        invariant db_stage(*f,q,d,k as nat,_sep_tp), index as int==d+k,
        decreases k,
    {
        proof { lemma_db_wrap(*f,q,d,k as nat,_sep_tp); }
        q=adom_equality(index,q);
        k-=1;
        index-=1;
    }
    proof { lemma_db_stage_done(*f,q,d,_sep_tp); }
    Ok(q)
}

fn db_separate_leaf(f:&IntFormula,d:usize,sep_tp:bool) -> (res: Result<IntFormula,LiaPhillyRqcError>)
    requires *f is Rel || *f is Atom || *f is Tp,
    ensures match res {
        Ok(g)=>db_agrees(*f,g,d,sep_tp),
        Err(e)=>matches!(e,LiaPhillyRqcError::BinderIndexOverflow | LiaPhillyRqcError::UnsupportedBoundIntTp),
    },
{
    use crate::lia_compiler::clone_int_poly;
    match f {
        IntFormula::Rel{..} => db_separate_relation(f,d,sep_tp),
        IntFormula::Tp(v) => {
            if *v!=d { return Ok(IntFormula::Tp(*v)); }
            if !sep_tp { return Err(LiaPhillyRqcError::UnsupportedBoundIntTp); }
            let at=add_index(d,1)?;
            let child=IntFormula::Tp(0);
            proof {
                assert forall|t:IntIndexedTrace,i:int,env:Seq<int>|
                    db_valid_eval(t,i,sep_tp) implies #[trigger] db_eval(*f,t,i,env)
                        == db_eval(child,t,i,db_extended(env,d,1)) by {
                    assert(db_extended(env,d,1)[0]==presburger_env_at(env,d));
                }
                assert forall|t:IntIndexedTrace,i:int,env:Seq<int>|
                    db_valid_eval(t,i,sep_tp) && #[trigger] db_eval(*f,t,i,env) implies
                    presburger_value_in_window(t,0,t.ts_spec().len() as int,presburger_env_at(env,d)) by {
                    assert(int_trace_active_domain_contains_spec(t,t.base_idx_spec() as int+i));
                }
                assert(db_stage(*f,child,d,1,sep_tp));
                lemma_db_wrap(*f,child,d,1,sep_tp);
                lemma_db_stage_done(*f,db_guard(at,child),d,sep_tp);
            }
            Ok(adom_equality(at,child))
        },
        IntFormula::Atom(IntArithAtom::Cmp{op,lhs,rhs}) =>
            Ok(int_cmp(*op,clone_int_poly(lhs),clone_int_poly(rhs))),
        IntFormula::Atom(IntArithAtom::Congr{expr,modulus,rem}) =>
            Ok(int_congr(clone_int_poly(expr),*modulus,rem.clone_int())),
        _ => unreachable!(),
    }
}

spec fn db_children(source: IntFormula, children: Children<IntFormula>, target: usize,
    sep_tp: bool) -> bool {
    match (source, children) {
        (IntFormula::ExAdom(p) | IntFormula::ExZ(p), Children::Unary(q)) => target < usize::MAX
            && db_agrees(*p,q,(target+1) as usize,sep_tp),
        (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
         | IntFormula::Eventually(_,p), Children::Unary(q)) => db_agrees(*p,q,target,sep_tp),
        (IntFormula::Conj(p,r) | IntFormula::Disj(p,r) | IntFormula::Since(_,p,r)
         | IntFormula::Until(_,p,r), Children::Binary(a,b)) =>
            db_agrees(*p,a,target,sep_tp) && db_agrees(*r,b,target,sep_tp),
        _ => false,
    }
}

proof fn lemma_db_same(f:IntFormula,g:IntFormula,d:usize,sep:bool,t:IntIndexedTrace,i:int,env:Seq<int>)
    requires db_valid_eval(t,i,sep), db_agrees(f,g,d,sep),
    ensures lia_same_evaluation(f,g,t,i,0,t.ts_spec().len() as int,env,env),
{
    let hi=t.ts_spec().len() as int;
    assert forall|j:int| 0<=j<hi implies #[trigger] presburger_eval_formula(g,t,j,0,hi,env) ==
        presburger_eval_formula(f,t,j,0,hi,env) by { assert(db_eval(g,t,j,env)==db_eval(f,t,j,env)); }
}

#[verifier::spinoff_prover]
proof fn lemma_db_join_point(f:IntFormula,c:Children<IntFormula>,g:IntFormula,d:usize,sep:bool,
    t:IntIndexedTrace,i:int,env:Seq<int>)
    requires db_valid_eval(t,i,sep), db_children(f,c,d,sep), lia_rebuild_spec(f,c)==Some(g),
    ensures db_eval(g,t,i,env)==db_eval(f,t,i,env),
{
    let hi=t.ts_spec().len() as int;
    match (f,c) {
        (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => {
            assert forall|z:int| #![trigger Seq::<int>::empty().push(z)]
                presburger_eval_formula(q,t,i,0,hi,seq![z]+env) ==
                presburger_eval_formula(*p,t,i,0,hi,seq![z]+env) by {
                assert(db_eval(q,t,i,seq![z]+env)==db_eval(*p,t,i,seq![z]+env));
            }
        },
        (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)
          | IntFormula::Eventually(_,p),Children::Unary(q)) => lemma_db_same(*p,q,d,sep,t,i,env),
        (IntFormula::Conj(p,r)|IntFormula::Disj(p,r)|IntFormula::Since(_,p,r)
          | IntFormula::Until(_,p,r),Children::Binary(a,b)) => {
            lemma_db_same(*p,a,d,sep,t,i,env);
            lemma_db_same(*r,b,d,sep,t,i,env);
        },
        _=>assert(false),
    }
    lemma_lia_scope_point(f,c,g,t,i,0,hi,env,env);
}

#[verifier::spinoff_prover]
proof fn lemma_db_join(f:IntFormula,c:Children<IntFormula>,g:IntFormula,d:usize,sep:bool)
    requires db_children(f,c,d,sep), lia_rebuild_spec(f,c)==Some(g),
    ensures db_agrees(f,g,d,sep),
{
    assert forall|t:IntIndexedTrace,i:int,env:Seq<int>| db_valid_eval(t,i,sep) implies
        #[trigger] db_eval(g,t,i,env)==#[trigger] db_eval(f,t,i,env) by {
        lemma_db_join_point(f,c,g,d,sep,t,i,env);
    }
    assert(lia_no_target_db(g,d));
    assert(is_no_ex_z_spec(f) ==> is_no_ex_z_spec(g));
    assert(int_formula_moduli_valid_spec(f) ==> int_formula_moduli_valid_spec(g));
    assert forall|k:nat| k>d implies #[trigger] presburger_formula_env_len(k,g)<=presburger_formula_env_len(k,f) by {
        match (f,c) {
            (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => { assert(presburger_formula_env_len(k+1,q)<=presburger_formula_env_len(k+1,*p)); },
            (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)
             | IntFormula::Eventually(_,p),Children::Unary(q)) => { assert(presburger_formula_env_len(k,q)<=presburger_formula_env_len(k,*p)); },
            (IntFormula::Conj(p,r)|IntFormula::Disj(p,r)|IntFormula::Since(_,p,r)
             | IntFormula::Until(_,p,r),Children::Binary(a,b)) => {
                assert(presburger_formula_env_len(k,a)<=presburger_formula_env_len(k,*p));
                assert(presburger_formula_env_len(k,b)<=presburger_formula_env_len(k,*r));
            },
            _=>assert(false),
        }
    }
    assert forall|m:Seq<bool>| linear_in_ex_z_view(int_formula_binder_view(f),m)
        implies #[trigger] linear_in_ex_z_view(int_formula_binder_view(g),m) by {
        match (f,c) {
            (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => {
                let ms=seq![matches!(f,IntFormula::ExZ(_))]+m;
                assert(linear_in_ex_z_view(int_formula_binder_view(*p),ms));
                assert(linear_in_ex_z_view(int_formula_binder_view(q),ms));
            },
            (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)
             | IntFormula::Eventually(_,p),Children::Unary(q)) => { assert(linear_in_ex_z_view(int_formula_binder_view(*p),m)); assert(linear_in_ex_z_view(int_formula_binder_view(q),m)); },
            (IntFormula::Conj(p,r)|IntFormula::Disj(p,r)|IntFormula::Since(_,p,r)
             | IntFormula::Until(_,p,r),Children::Binary(a,b)) => {
                assert(linear_in_ex_z_view(int_formula_binder_view(*p),m)); assert(linear_in_ex_z_view(int_formula_binder_view(a),m));
                assert(linear_in_ex_z_view(int_formula_binder_view(*r),m)); assert(linear_in_ex_z_view(int_formula_binder_view(b),m));
            },
            _=>assert(false),
        }
    }
    if !sep {
    assert forall|m:Seq<bool>| no_bound_ex_z_tp_view(int_formula_binder_view(f),m)
        implies #[trigger] no_bound_ex_z_tp_view(int_formula_binder_view(g),m) by {
        match (f,c) {
            (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => {
                let ms=seq![matches!(f,IntFormula::ExZ(_))]+m;
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(*p),ms));
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(q),ms));
            },
            (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)
             | IntFormula::Eventually(_,p),Children::Unary(q)) => { assert(no_bound_ex_z_tp_view(int_formula_binder_view(*p),m)); assert(no_bound_ex_z_tp_view(int_formula_binder_view(q),m)); },
            (IntFormula::Conj(p,r)|IntFormula::Disj(p,r)|IntFormula::Since(_,p,r)
             | IntFormula::Until(_,p,r),Children::Binary(a,b)) => {
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(*p),m)); assert(no_bound_ex_z_tp_view(int_formula_binder_view(a),m));
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(*r),m)); assert(no_bound_ex_z_tp_view(int_formula_binder_view(b),m));
            },
            _=>assert(false),
        }
    }
    }
}

fn db_join(node:&IntFormula, children:Children<IntFormula>, _depth:usize, _sep:bool)
    -> (out: Result<IntFormula,LiaPhillyRqcError>)
    requires db_children(*node,children,_depth,_sep),
    ensures match out { Ok(q)=>db_agrees(*node,q,_depth,_sep),Err(e)=>e==LiaPhillyRqcError::InvalidPlan },
{
    let ghost c=children;
    let q=lia_rebuild_nonleaf(node,children)?;
    proof { lemma_db_join(*node,c,q,_depth,_sep); }
    Ok(q)
}

spec fn db_values_match(values: Seq<IntFormula>, source: Seq<(IntFormula, usize)>, sep_tp: bool) -> bool {
    &&& values.len() == source.len()
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger]
        db_agrees(source[k].0,values[k],source[k].1,sep_tp)
}

proof fn lemma_db_values_push(values: Seq<IntFormula>, source: Seq<(IntFormula, usize)>,
    q: IntFormula, f: (IntFormula,usize), sep_tp: bool)
    requires db_values_match(values,source,sep_tp), db_agrees(f.0,q,f.1,sep_tp),
    ensures db_values_match(values.push(q),source.push(f),sep_tp),
{
}

proof fn lemma_db_values_pop(values: Seq<IntFormula>, source: Seq<(IntFormula, usize)>, sep_tp: bool)
    requires values.len() > 0, db_values_match(values,source,sep_tp),
    ensures
        db_values_match(values.drop_last(),source.drop_last(),sep_tp),
        db_agrees(source.last().0,values.last(),source.last().1,sep_tp),
{
    assert(db_agrees(source[source.len() as int-1].0,values[values.len() as int-1],
        source[source.len() as int-1].1,sep_tp));
    assert forall|k: int| 0 <= k < values.drop_last().len()
        implies #[trigger] db_agrees(source.drop_last()[k].0,values.drop_last()[k],source.drop_last()[k].1,sep_tp) by {
        assert(db_agrees(source[k].0,values[k],source[k].1,sep_tp));
    }
}

#[verifier::spinoff_prover]
fn separate_db(sep_tp: bool, source: &IntFormula)
    -> (out: Result<IntFormula, LiaPhillyRqcError>)
    ensures match out {
        Ok(q)=>db_agrees(*source,q,0,sep_tp),
        Err(e)=>matches!(e,LiaPhillyRqcError::InvalidPlan | LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::UnsupportedBoundIntTp),
    },
{
    let mut work: Vec<LiaSubstituteStep> = Vec::new();
    let mut values: Vec<IntFormula> = Vec::new();
    let ghost mut sources: Seq<(IntFormula,usize)> = Seq::empty();
    proof {
        lemma_lia_substitute_push(work@,sources,LiaSubstituteStep::Visit(source,0));
        assert(sources.push((*source,0usize)) =~= seq![(*source,0usize)]);
    }
    work.push(LiaSubstituteStep::Visit(source,0));
    while work.len() > 0
        invariant
            db_values_match(values@,sources,sep_tp),
            lia_substitute_finish(work@,sources) == Some(seq![(*source,0usize)]),
            lia_substitute_valid_frames(work@),
        decreases lia_substitute_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_vals = values@;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_substitute_push(rest,sources,step);
            assert forall|k: int| 0 <= k < rest.len() implies match #[trigger] rest[k] {
                LiaSubstituteStep::Visit(_,_) => true,
                LiaSubstituteStep::Unary(p,d,c,cd) => lia_substitute_unary_source(*p,*c,d,cd),
                LiaSubstituteStep::Binary(p,d,l,r) => lia_binary_source(*p,*l,*r),
            } by { assert(rest[k] == prior_work[k]); }
        }
        let (_f,_depth,compiled) = match step {
            LiaSubstituteStep::Visit(node,depth) => {
                match node {
                    IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        let out = db_separate_leaf(node,depth,sep_tp);
                        proof {
                            if let Ok(ref q) = out { assert(db_agrees(*node,*q,depth,sep_tp)); }
                        }
                        (node,depth,out)
                    },
                    IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                    | IntFormula::Eventually(_,p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                        let child_depth = if matches!(node, IntFormula::ExAdom(_) | IntFormula::ExZ(_)) {
                            match add_index(depth,1) { Ok(d) => d, Err(error) => return Err(error) }
                        } else { depth };
                        let build = LiaSubstituteStep::Unary(node,depth,&**p,child_depth);
                        let child = LiaSubstituteStep::Visit(&**p,child_depth);
                        proof {
                            lemma_lia_substitute_push(rest,sources.push((**p,child_depth)),build);
                            lemma_lia_substitute_push(rest.push(build),sources,child);
                            assert(sources.push((**p,child_depth)).drop_last() =~= sources);
                            assert(lia_substitute_unary_source(*node,**p,depth,child_depth));
                        }
                        work.push(build);
                        work.push(child);
                        continue;
                    },
                    IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                    | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                        let build = LiaSubstituteStep::Binary(node,depth,&**p,&**q);
                        let left = LiaSubstituteStep::Visit(&**p,depth);
                        let right = LiaSubstituteStep::Visit(&**q,depth);
                        proof {
                            let j = rest.push(build);
                            let r = j.push(right);
                            lemma_lia_substitute_push(rest,sources.push((**p,depth)).push((**q,depth)),build);
                            lemma_lia_substitute_push(j,sources.push((**p,depth)),right);
                            lemma_lia_substitute_push(r,sources,left);
                            assert(sources.push((**p,depth)).push((**q,depth)).drop_last() =~= sources.push((**p,depth)));
                            assert(sources.push((**p,depth)).drop_last() =~= sources);
                            assert(sources.push((**p,depth)).push((**q,depth))[sources.len() as int] == (**p,depth));
                            assert(lia_binary_source(*node,**p,**q));
                        }
                        work.push(build);
                        work.push(right);
                        work.push(left);
                        continue;
                    },
                }
            },
            LiaSubstituteStep::Unary(node,depth,_child,_cd) => {
                let q = values.pop().unwrap();
                proof {
                    lemma_db_values_pop(prior_vals,sources,sep_tp);
                    assert(sources.last() == (*_child,_cd));
                    sources = sources.drop_last();
                    assert(db_children(*node,Children::Unary(q),depth,sep_tp));
                }
                (node,depth,db_join(node,Children::Unary(q),depth,sep_tp))
            },
            LiaSubstituteStep::Binary(node,depth,_left,_right) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                proof {
                    lemma_db_values_pop(prior_vals,sources,sep_tp);
                    lemma_db_values_pop(prior_vals.drop_last(),sources.drop_last(),sep_tp);
                    assert(sources.last() == (*_right,depth) && sources[sources.len() as int-2] == (*_left,depth));
                    sources = sources.drop_last().drop_last();
                    assert(db_children(*node,Children::Binary(a,b),depth,sep_tp));
                }
                (node,depth,db_join(node,Children::Binary(a,b),depth,sep_tp))
            },
        };
        let res = match compiled {
            Ok(q) => q,
            Err(error) => return Err(error),
        };
        proof {
            lemma_db_values_push(values@,sources,res,(*_f,_depth),sep_tp);
            sources = sources.push((*_f,_depth));
        }
        values.push(res);
    }
    assert(work@.len() == 0);
    assert(sources == seq![(*source,0usize)]);
    assert(sources[0] == (*source,0usize));
    assert(values@.len() == 1);
    assert(db_agrees(sources[0].0,values@[0],sources[0].1,sep_tp));
    Ok(values.pop().unwrap())
}

fn lia_substitute_join(node: &IntFormula, children: Children<IntFormula>, _depth: usize, _slots: usize, Ghost(candidate): Ghost<IntPoly>)
    -> (out: Result<IntFormula,LiaPhillyRqcError>)
    requires lia_substitution_children(*node,children,_depth,_slots,candidate),
    ensures
        matches!(out, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        out.is_ok() ==> lia_substitution_agrees(*node,out.unwrap(),_depth,_slots,candidate),
{
    let ghost source = children;
    let out = match lia_rebuild_nonleaf(node,children) {
        Ok(out) => out, Err(error) => return Err(error),
    };
    proof {
        assert(lia_rebuild_spec(*node,source)==Some(out));
        assert forall|dst:Seq<bool>| #[trigger] lia_substitution_mask_at(*node,out,_depth,_slots,candidate,dst) by {
            if lia_rewrite_mask_admissible(LiaPolyRewrite::Substitute(_depth,_slots,&candidate),dst) {
                match (*node,source) {
                    (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => {
                        let active=(*node is ExZ);
                        lemma_lia_substitution_mask_cons(dst,_depth,_slots,candidate,active);
                        let child=(_depth+1) as usize;
                        assert(lia_substitution_mask_at(*p,q,child,_slots,candidate,seq![active]+dst));
                    },
                    (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)|IntFormula::Eventually(_,p),Children::Unary(q)) => {
                        assert(lia_substitution_mask_at(*p,q,_depth,_slots,candidate,dst));
                    },
                    (IntFormula::Conj(p,q)|IntFormula::Disj(p,q)|IntFormula::Since(_,p,q)|IntFormula::Until(_,p,q),Children::Binary(l,r)) => {
                        assert(lia_substitution_mask_at(*p,l,_depth,_slots,candidate,dst));
                        assert(lia_substitution_mask_at(*q,r,_depth,_slots,candidate,dst));
                    },
                    _ => {},
                }
            }
        }
        assert forall|extra:nat| #[trigger] lia_substitution_width_at(*node,out,_depth,_slots,candidate,extra) by {
            let at=extra+_depth as nat+_slots as nat;
            let source_at=extra+_depth as nat+1;
            let cap=presburger_poly_env_len(extra+_slots as nat,candidate);
            match (*node,source) {
                (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => {
                    let child=(_depth+1) as usize;
                    assert(lia_substitution_width_at(*p,q,child,_slots,candidate,extra));
                    assert(presburger_formula_env_len(extra+child as nat+_slots as nat,q)
                        <=presburger_env_max(presburger_formula_env_len(extra+child as nat+1,*p),cap));
                },
                (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)|IntFormula::Eventually(_,p),Children::Unary(q)) => {
                    assert(lia_substitution_width_at(*p,q,_depth,_slots,candidate,extra));
                    assert(presburger_formula_env_len(at,q)
                        <=presburger_env_max(presburger_formula_env_len(source_at,*p),cap));
                },
                (IntFormula::Conj(p,q)|IntFormula::Disj(p,q)|IntFormula::Since(_,p,q)|IntFormula::Until(_,p,q),Children::Binary(l,r)) => {
                    assert(lia_substitution_width_at(*p,l,_depth,_slots,candidate,extra));
                    assert(lia_substitution_width_at(*q,r,_depth,_slots,candidate,extra));
                    assert(presburger_formula_env_len(at,l)
                        <=presburger_env_max(presburger_formula_env_len(source_at,*p),cap));
                    assert(presburger_formula_env_len(at,r)
                        <=presburger_env_max(presburger_formula_env_len(source_at,*q),cap));
                },
                _ => {},
            }
        }
        assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) ==
            presburger_eval_formula(*node,t,i,lo,hi,lia_substitute_environment(env,_depth,_slots,candidate)) by {
            lemma_lia_substitute_point(*node,source,out,_depth,_slots,candidate,t,i,lo,hi,env);
        }
    }
    Ok(out)
}

enum LiaSubstituteStep<'a> {
    Visit(&'a IntFormula, usize),
    Unary(&'a IntFormula, usize, &'a IntFormula, usize),
    Binary(&'a IntFormula, usize, &'a IntFormula, &'a IntFormula),
}

spec fn lia_substitute_finish(work: Seq<LiaSubstituteStep>, sources: Seq<(IntFormula, usize)>) -> Option<Seq<(IntFormula, usize)>>
    decreases work.len(),
{
    if work.len() == 0 { Some(sources) }
    else {
        let rest = work.drop_last();
        match work.last() {
            LiaSubstituteStep::Visit(f,d) => lia_substitute_finish(rest,sources.push((*f,d))),
            LiaSubstituteStep::Unary(parent,d,child,cd) =>
                if sources.len() == 0 || sources.last() != (*child,cd) { None }
                else { lia_substitute_finish(rest,sources.drop_last().push((*parent,d))) },
            LiaSubstituteStep::Binary(parent,d,left,right) =>
                if sources.len() < 2 || sources.last() != (*right,d) || sources[sources.len() as int - 2] != (*left,d) { None }
                else { lia_substitute_finish(rest,sources.drop_last().drop_last().push((*parent,d))) },
        }
    }
}

spec fn lia_substitute_cost(work: Seq<LiaSubstituteStep>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lia_substitute_cost(work.drop_last()) + match work.last() {
            LiaSubstituteStep::Visit(f,d) => 2 * lia_no_ex_z_formula_size(*f),
            _ => 1,
        }
    }
}

proof fn lemma_lia_substitute_push(work: Seq<LiaSubstituteStep>, values: Seq<(IntFormula, usize)>, step: LiaSubstituteStep)
    ensures
        lia_substitute_cost(work.push(step)) == lia_substitute_cost(work) + match step {
            LiaSubstituteStep::Visit(f,d) => 2 * lia_no_ex_z_formula_size(*f),
            _ => 1,
        },
        match step {
            LiaSubstituteStep::Visit(f,d) => lia_substitute_finish(work.push(step),values) == lia_substitute_finish(work,values.push((*f,d))),
            LiaSubstituteStep::Unary(f,d,c,cd) => values.len() >= 1 && values.last() == (*c,cd) ==> lia_substitute_finish(work.push(step),values)
                == lia_substitute_finish(work, values.drop_last().push((*f,d))),
            LiaSubstituteStep::Binary(f,d,l,r) => values.len() >= 2 && values.last() == (*r,d) && values[values.len() as int-2] == (*l,d)
                ==> lia_substitute_finish(work.push(step),values) == lia_substitute_finish(work, values.drop_last().drop_last().push((*f,d))),
        },
{
    assert(work.push(step).drop_last() =~= work);
}

spec fn lia_substitute_values_match(values: Seq<IntFormula>, source: Seq<(IntFormula, usize)>, slots: usize, cp: IntPoly) -> bool {
    &&& values.len() == source.len()
    &&& forall|k: int| 0 <= k < values.len() ==> #[trigger]
        lia_substitution_agrees(source[k].0,values[k],source[k].1,slots,cp)
}

proof fn lemma_lia_substitute_values_push(values: Seq<IntFormula>, source: Seq<(IntFormula, usize)>,
    q: IntFormula, f: (IntFormula,usize), slots: usize, cp: IntPoly)
    requires lia_substitute_values_match(values,source,slots,cp), lia_substitution_agrees(f.0,q,f.1,slots,cp),
    ensures lia_substitute_values_match(values.push(q),source.push(f),slots,cp),
{
}

proof fn lemma_lia_substitute_values_pop(values: Seq<IntFormula>, source: Seq<(IntFormula, usize)>, slots: usize, cp: IntPoly)
    requires values.len() > 0, lia_substitute_values_match(values,source,slots,cp),
    ensures
        lia_substitute_values_match(values.drop_last(),source.drop_last(),slots,cp),
        lia_substitution_agrees(source.last().0,values.last(),source.last().1,slots,cp),
{
    assert(lia_substitution_agrees(source[source.len() as int-1].0,values[values.len() as int-1],
        source[source.len() as int-1].1,slots,cp));
    assert forall|k: int| 0 <= k < values.drop_last().len()
        implies #[trigger] lia_substitution_agrees(source.drop_last()[k].0,values.drop_last()[k],source.drop_last()[k].1,slots,cp) by {
        assert(lia_substitution_agrees(source[k].0,values[k],source[k].1,slots,cp));
    }
}

spec fn lia_substitute_unary_source(parent: IntFormula, child: IntFormula, depth: usize, cd: usize) -> bool {
    match parent {
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
        | IntFormula::Eventually(_,p) => *p == child && depth == cd,
        IntFormula::ExAdom(p) | IntFormula::ExZ(p) => *p == child && cd as int == depth as int+1,
        _ => false,
    }
}

spec fn lia_substitute_valid_frames(work: Seq<LiaSubstituteStep>) -> bool {
    forall|k: int| 0 <= k < work.len() ==> match #[trigger] work[k] {
        LiaSubstituteStep::Visit(_,_) => true,
        LiaSubstituteStep::Unary(p,d,c,cd) => lia_substitute_unary_source(*p,*c,d,cd),
        LiaSubstituteStep::Binary(p,d,l,r) => lia_binary_source(*p,*l,*r),
    }
}

#[verifier::spinoff_prover]
fn substitute_candidate(source: &IntFormula, candidate: &IntPoly, slots: usize)
    -> (out: Result<IntFormula, LiaPhillyRqcError>)
    ensures
        matches!(out, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        out.is_ok() ==> lia_substitution_agrees(*source,out.unwrap(),0,slots,*candidate),
{
    let mut work: Vec<LiaSubstituteStep> = Vec::new();
    let mut values: Vec<IntFormula> = Vec::new();
    let ghost mut sources: Seq<(IntFormula,usize)> = Seq::empty();
    proof {
        lemma_lia_substitute_push(work@,sources,LiaSubstituteStep::Visit(source,0));
        assert(sources.push((*source,0usize)) =~= seq![(*source,0usize)]);
    }
    work.push(LiaSubstituteStep::Visit(source,0));
    while work.len() > 0
        invariant
            lia_substitute_values_match(values@,sources,slots,*candidate),
            lia_substitute_finish(work@,sources) == Some(seq![(*source,0usize)]),
            lia_substitute_valid_frames(work@),
        decreases lia_substitute_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_vals = values@;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_substitute_push(rest,sources,step);
            assert forall|k: int| 0 <= k < rest.len() implies match #[trigger] rest[k] {
                LiaSubstituteStep::Visit(_,_) => true,
                LiaSubstituteStep::Unary(p,d,c,cd) => lia_substitute_unary_source(*p,*c,d,cd),
                LiaSubstituteStep::Binary(p,d,l,r) => lia_binary_source(*p,*l,*r),
            } by { assert(rest[k] == prior_work[k]); }
        }
        let (_f,_depth,compiled) = match step {
            LiaSubstituteStep::Visit(node,depth) => {
                match node {
                    IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        let out = lia_substitute_leaf(node,depth,slots,candidate);
                        proof {
                            if let Ok(ref q) = out { assert(lia_substitution_agrees(*node,*q,depth,slots,*candidate)); }
                        }
                        (node,depth,out)
                    },
                    IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                    | IntFormula::Eventually(_,p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                        let child_depth = if matches!(node, IntFormula::ExAdom(_) | IntFormula::ExZ(_)) {
                            match add_index(depth,1) { Ok(d) => d, Err(error) => return Err(error) }
                        } else { depth };
                        let build = LiaSubstituteStep::Unary(node,depth,&**p,child_depth);
                        let child = LiaSubstituteStep::Visit(&**p,child_depth);
                        proof {
                            lemma_lia_substitute_push(rest,sources.push((**p,child_depth)),build);
                            lemma_lia_substitute_push(rest.push(build),sources,child);
                            assert(sources.push((**p,child_depth)).drop_last() =~= sources);
                            assert(lia_substitute_unary_source(*node,**p,depth,child_depth));
                        }
                        work.push(build);
                        work.push(child);
                        continue;
                    },
                    IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                    | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                        let build = LiaSubstituteStep::Binary(node,depth,&**p,&**q);
                        let left = LiaSubstituteStep::Visit(&**p,depth);
                        let right = LiaSubstituteStep::Visit(&**q,depth);
                        proof {
                            let j = rest.push(build);
                            let r = j.push(right);
                            lemma_lia_substitute_push(rest,sources.push((**p,depth)).push((**q,depth)),build);
                            lemma_lia_substitute_push(j,sources.push((**p,depth)),right);
                            lemma_lia_substitute_push(r,sources,left);
                            assert(sources.push((**p,depth)).push((**q,depth)).drop_last() =~= sources.push((**p,depth)));
                            assert(sources.push((**p,depth)).drop_last() =~= sources);
                            assert(sources.push((**p,depth)).push((**q,depth))[sources.len() as int] == (**p,depth));
                            assert(lia_binary_source(*node,**p,**q));
                        }
                        work.push(build);
                        work.push(right);
                        work.push(left);
                        continue;
                    },
                }
            },
            LiaSubstituteStep::Unary(node,depth,_child,_cd) => {
                let q = values.pop().unwrap();
                proof {
                    lemma_lia_substitute_values_pop(prior_vals,sources,slots,*candidate);
                    assert(sources.last() == (*_child,_cd));
                    sources = sources.drop_last();
                    assert(lia_substitution_children(*node,Children::Unary(q),depth,slots,*candidate));
                }
                (node,depth,lia_substitute_join(node,Children::Unary(q),depth,slots,Ghost(*candidate)))
            },
            LiaSubstituteStep::Binary(node,depth,_left,_right) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                proof {
                    lemma_lia_substitute_values_pop(prior_vals,sources,slots,*candidate);
                    lemma_lia_substitute_values_pop(prior_vals.drop_last(),sources.drop_last(),slots,*candidate);
                    assert(sources.last() == (*_right,depth) && sources[sources.len() as int-2] == (*_left,depth));
                    sources = sources.drop_last().drop_last();
                    assert(lia_substitution_children(*node,Children::Binary(a,b),depth,slots,*candidate));
                }
                (node,depth,lia_substitute_join(node,Children::Binary(a,b),depth,slots,Ghost(*candidate)))
            },
        };
        let res = match compiled {
            Ok(q) => q,
            Err(error) => return Err(error),
        };
        proof {
            lemma_lia_substitute_values_push(values@,sources,res,(*_f,_depth),slots,*candidate);
            sources = sources.push((*_f,_depth));
        }
        values.push(res);
    }
    assert(work@.len() == 0);
    assert(sources == seq![(*source,0usize)]);
    assert(sources[0] == (*source,0usize));
    assert(values@.len() == 1);
    assert(lia_substitution_agrees(sources[0].0,values@[0],sources[0].1,slots,*candidate));
    Ok(values.pop().unwrap())
}

spec fn lia_template_source(node: IntFormula, target: usize) -> Option<IntPoly> {
    match node {
        IntFormula::Atom(IntArithAtom::Cmp {
            lhs: IntPoly::Add(var, rest),
            rhs: IntPoly::Const(z),
            ..
        }) =>
            if *var == IntPoly::Var(target) && z.view_int() == 0 { Some(*rest) }
            else { None },
        _ => None,
    }
}

spec fn lia_template_poly_scope_at(model:(usize,IntPoly), template:IntTemplate,dst:Seq<bool>) -> bool {
    model.0<=dst.len() && int_poly_linear_in(presburger_poly_binder_view(model.1),lia_project_mask(dst,model.0,0))
        ==> int_poly_linear_in(presburger_poly_binder_view(template.expr),dst)
}

fn lia_template_one(node: &IntFormula, target: usize)
    -> (res: Result<Option<IntTemplate>, LiaPhillyRqcError>)
    ensures
        matches!(res, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        match res {
        Ok(Some(template)) => template.slots == target && lia_template_source(*node,target).is_some()
            && (forall|dst:Seq<bool>| #[trigger] lia_template_poly_scope_at((target,lia_template_source(*node,target).unwrap()),template,dst))
            && (forall|extra:nat| #[trigger] presburger_poly_env_len(extra+target as nat,template.expr)
                <=presburger_poly_env_len(extra+target as nat+1,lia_template_source(*node,target).unwrap()))
            && (forall|env:Seq<int>| #[trigger] presburger_eval_poly(template.expr,env)
                == -presburger_eval_poly(lia_template_source(*node,target).unwrap(),
                    lia_project_environment(env,target,0,0))),
        Ok(None) => lia_template_source(*node,target).is_none(),
        Err(_) => true,
    },
{
    if let IntFormula::Atom(IntArithAtom::Cmp {lhs:IntPoly::Add(var,rest),rhs,..}) = node {
        if matches!(&**var,IntPoly::Var(v) if *v == target)
            && matches!(rhs,IntPoly::Const(c) if c.is_zero()) {
            let mode = LiaPolyRewrite::Project(target,0);
            let projected = match lia_rewrite_polynomial(rest,mode) {
                Ok(p) => p, Err(error) => return Err(error),
            };
            let zero = int_const(0);
            let expr = PolyOp::Sub.apply(zero,projected);
            proof {
                assert(lia_template_source(*node,target) == Some(**rest));
                let template=IntTemplate { slots:target,expr };
                assert forall|dst:Seq<bool>| #[trigger] lia_template_poly_scope_at((target,**rest),template,dst) by {
                    assert(lia_rewrite_mask_at(projected,**rest,mode,dst));
                    if target<=dst.len() && int_poly_linear_in(presburger_poly_binder_view(**rest),lia_project_mask(dst,target,0)) {
                        assert(int_poly_linear_in(presburger_poly_binder_view(projected),dst));
                        reveal_with_fuel(presburger_poly_binder_view,3);
                        reveal_with_fuel(int_poly_linear_in,3);
                        assert(int_poly_linear_in(presburger_poly_binder_view(expr),dst));
                    }
                }
                assert forall|extra:nat| #[trigger] presburger_poly_env_len(extra+target as nat,expr)
                    <=presburger_poly_env_len(extra+target as nat+1,**rest) by {
                    assert(lia_rewrite_width_at(projected,**rest,mode,extra));
                    assert(presburger_poly_env_len(extra+target as nat+0nat,projected)
                        <=presburger_poly_env_len(extra+target as nat+1,**rest));
                    assert(presburger_poly_env_len(extra+target as nat,zero)==0);
                }
                assert forall|env:Seq<int>| #[trigger] presburger_eval_poly(expr,env)
                    == -presburger_eval_poly(**rest,lia_project_environment(env,target,0,0)) by {
                    reveal_with_fuel(presburger_eval_poly,2);
                    assert(presburger_eval_poly(zero,env) == 0);
                    assert(presburger_eval_poly(expr,env) == -presburger_eval_poly(projected,env));
                    assert(presburger_eval_poly(projected,env) ==
                        presburger_eval_poly(**rest,lia_rewrite_environment(env,mode)));
                }
            }
            return Ok(Some(IntTemplate { slots:target, expr }));
        }
    }
    Ok(None)
}

spec fn lia_exists_slots(body: IntFormula, n: nat, t: IntIndexedTrace, i:int,lo:int,hi:int,env:Seq<int>) -> bool
    decreases n,
{
    if n == 0 { presburger_eval_formula(body,t,i,lo,hi,env) }
    else {
        exists|a:int| #![trigger Seq::<int>::empty().push(a)] presburger_value_in_window(t,lo,hi,a)
            && lia_exists_slots(body,(n-1) as nat,t,i,lo,hi,seq![a]+env)
    }
}

proof fn lemma_lia_flat_map_contains<A,B>(values: Seq<A>, f: spec_fn(A)->Seq<B>, y:B)
    ensures values.flat_map(f).contains(y) <==>
        exists|i:int| 0 <= i < values.len() && #[trigger] f(values[i]).contains(y),
    decreases values.len(),
{
    if values.len() == 0 {
        assert(values =~= Seq::<A>::empty());
    } else {
        let prior = values.drop_last();
        let value = values.last();
        assert(values =~= prior.push(value));
        prior.lemma_flat_map_push(f,value);
        lemma_lia_flat_map_contains(prior,f,y);
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(prior.flat_map(f),f(value),y);
        if prior.flat_map(f).contains(y) {
            let i = choose|i:int| 0 <= i < prior.len() && #[trigger] f(prior[i]).contains(y);
            assert(values[i] == prior[i]);
        }
        if f(value).contains(y) {
            assert(values[values.len() as int-1] == value);
        }
        if exists|i:int| 0 <= i < values.len() && #[trigger] f(values[i]).contains(y) {
            let i = choose|i:int| 0 <= i < values.len() && #[trigger] f(values[i]).contains(y);
            if i < prior.len() { assert(prior[i] == values[i]); }
        }
    }
}

spec fn lia_tuple_values_fn() -> spec_fn(Vec<ExactInt>) -> Seq<int> {
    |w:Vec<ExactInt>| lia_tuple_values(w)
}

spec fn lia_tuple_values(w: Vec<ExactInt>) -> Seq<int> {
    w@.map_values(|v:ExactInt| v.view_int())
}

spec fn lia_relation_values_fn() -> spec_fn((String,Vec<Vec<ExactInt>>)) -> Seq<int> {
    |r:(String,Vec<Vec<ExactInt>>)| lia_relation_values(r)
}

spec fn lia_relation_values(r: (String,Vec<Vec<ExactInt>>)) -> Seq<int> {
    r.1@.flat_map(lia_tuple_values_fn())
}

spec fn lia_snapshot_values_fn() -> spec_fn(IntSnapshot) -> Seq<int> {
    |s:IntSnapshot| lia_snapshot_values(s)
}

spec fn lia_snapshot_values(s: IntSnapshot) -> Seq<int> {
    s.relations_spec().flat_map(lia_relation_values_fn())
}

spec fn lia_window_values(t:IntIndexedTrace,lo:int,hi:int) -> Seq<int> {
    t.snapshots_spec().subrange(lo,hi).flat_map(lia_snapshot_values_fn())
}

proof fn lemma_lia_snapshot_values(s: IntSnapshot, y: int)
    ensures lia_snapshot_values(s).contains(y) == int_snapshot_contains_spec(s,y),
{
    let rs = s.relations_spec();
    lemma_lia_flat_map_contains(rs,lia_relation_values_fn(),y);
    if lia_snapshot_values(s).contains(y) {
        let r = choose|r:int| 0 <= r < rs.len() && #[trigger] lia_relation_values(rs[r]).contains(y);
        let rows = rs[r].1@;
        lemma_lia_flat_map_contains(rows,lia_tuple_values_fn(),y);
        let row = choose|row:int| 0 <= row < rows.len() && #[trigger] lia_tuple_values(rows[row]).contains(y);
        let cells = lia_tuple_values(rows[row]);
        let col = choose|c:int| 0 <= c < cells.len() && #[trigger] cells[c] == y;
        assert(rows[row]@[col].view_int() == y);
        assert(int_snapshot_contains_spec(s,y));
    }
    if int_snapshot_contains_spec(s,y) {
        let (r,row,col) = choose|r:int,row:int,col:int| 0 <= r < rs.len()
            && 0 <= row < rs[r].1@.len() && 0 <= col < rs[r].1@[row]@.len()
            && #[trigger] rs[r].1@[row]@[col].view_int() == y;
        let cells = lia_tuple_values(rs[r].1@[row]);
        assert(cells[col] == y);
        assert(cells.contains(y));
        assert(lia_tuple_values_fn()(rs[r].1@[row]).contains(y));
        assert(exists|j:int| 0 <= j < rs[r].1@.len() && #[trigger] lia_tuple_values_fn()(rs[r].1@[j]).contains(y));
        lemma_lia_flat_map_contains(rs[r].1@,lia_tuple_values_fn(),y);
        assert(exists|j:int| 0 <= j < rs[r].1@.len() && #[trigger] lia_tuple_values(rs[r].1@[j]).contains(y));
        assert(lia_relation_values(rs[r]).contains(y));
        assert(lia_relation_values_fn()(rs[r]).contains(y));
        assert(exists|j:int| 0 <= j < rs.len() && #[trigger] lia_relation_values_fn()(rs[j]).contains(y));
        assert(exists|i:int| 0 <= i < rs.len() && #[trigger] lia_relation_values(rs[i]).contains(y));
        assert(lia_snapshot_values(s).contains(y));
    }
}

proof fn lemma_lia_window_values(t: IntIndexedTrace, lo:int,hi:int,y:int)
    requires 0 <= lo <= hi <= t.snapshots_spec().len(),
    ensures lia_window_values(t,lo,hi).contains(y) == presburger_value_in_window(t,lo,hi,y),
{
    let snaps = t.snapshots_spec().subrange(lo,hi);
    lemma_lia_flat_map_contains(snaps,lia_snapshot_values_fn(),y);
    if lia_window_values(t,lo,hi).contains(y) {
        let i = choose|i:int| 0 <= i < snaps.len() && #[trigger] lia_snapshot_values(snaps[i]).contains(y);
        assert(snaps[i] == t.snapshots_spec()[lo+i]);
        lemma_lia_snapshot_values(snaps[i],y);
    }
    if presburger_value_in_window(t,lo,hi,y) {
        let i = choose|i:int| lo <= i < hi && #[trigger] int_snapshot_contains_spec(t.snapshots_spec()[i],y);
        assert(snaps[i-lo] == t.snapshots_spec()[i]);
        lemma_lia_snapshot_values(snaps[i-lo],y);
        assert(lia_snapshot_values(snaps[i-lo]).contains(y));
        assert(lia_snapshot_values_fn()(snaps[i-lo]).contains(y));
        assert(exists|j:int| 0 <= j < snaps.len() && #[trigger] lia_snapshot_values_fn()(snaps[j]).contains(y));
        assert(exists|j:int| 0 <= j < snaps.len() && #[trigger] lia_snapshot_values(snaps[j]).contains(y));
        assert(lia_window_values(t,lo,hi).contains(y));
    }
}

spec fn lia_realized_template_cuts(domain: Seq<int>, values: Seq<int>, slots: nat, env: Seq<int>, expr: IntPoly) -> Seq<int>
    decreases slots, values.len(),
{
    if slots == 0 { seq![presburger_eval_poly(expr,env)] }
    else if values.len() == 0 { Seq::empty() }
    else { lia_realized_template_cuts(domain,domain,(slots-1) as nat,seq![values[0]]+env,expr)
        + lia_realized_template_cuts(domain,values.drop_first(),slots,env,expr) }
}

spec fn lia_slot_realized_cut(domain:Seq<int>, slots:nat, env:Seq<int>, expr:IntPoly, y:int) -> bool
    decreases slots,
{
    if slots == 0 { presburger_eval_poly(expr,env) == y }
    else {
        exists|v:int| #![trigger Seq::<int>::empty().push(v)] domain.contains(v)
                && lia_slot_realized_cut(domain,(slots-1) as nat,seq![v]+env,expr,y)
    }
}

proof fn lemma_lia_realized_template_cuts(domain:Seq<int>,values:Seq<int>,slots:nat,env:Seq<int>,expr:IntPoly,y:int)
    ensures lia_realized_template_cuts(domain,values,slots,env,expr).contains(y) ==
        if slots == 0 { presburger_eval_poly(expr,env) == y } else {
            exists|v:int| #![trigger Seq::<int>::empty().push(v)]
                values.contains(v) && lia_slot_realized_cut(domain,(slots-1) as nat,seq![v]+env,expr,y)
        },
    decreases slots, values.len(),
{
    if slots == 0 {
        let q = seq![presburger_eval_poly(expr,env)];
        assert(q.len() == 1);
        assert(q[0] == presburger_eval_poly(expr,env));
        assert(q.contains(y) == (presburger_eval_poly(expr,env) == y));
        assert(lia_realized_template_cuts(domain,values,slots,env,expr) == q);
    } else if values.len() == 0 {
        assert(values =~= Seq::<int>::empty());
        assert(lia_realized_template_cuts(domain,values,slots,env,expr).len() == 0);
    } else {
        let v0 = values[0];
        let tail = values.drop_first();
        let other = lia_realized_template_cuts(domain,tail,slots,env,expr);
        let head = lia_realized_template_cuts(domain,domain,(slots-1) as nat,seq![v0]+env,expr);
        lemma_lia_realized_template_cuts(domain,domain,(slots-1) as nat,seq![v0]+env,expr,y);
        lemma_lia_realized_template_cuts(domain,tail,slots,env,expr,y);
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(head,other,y);
        assert(lia_realized_template_cuts(domain,values,slots,env,expr) == head+other);
        assert(head.contains(y) == lia_slot_realized_cut(domain,(slots-1) as nat,seq![v0]+env,expr,y));
        assert(values =~= seq![v0]+tail);
        if other.contains(y) {
            let v = choose|v:int| #![trigger Seq::<int>::empty().push(v)]
                tail.contains(v) && lia_slot_realized_cut(domain,(slots-1) as nat,seq![v]+env,expr,y);
            vstd::seq_lib::lemma_seq_concat_contains_all_elements(seq![v0],tail,v);
            assert(values.contains(v));
            assert(exists|w:int| #![trigger Seq::<int>::empty().push(w)] values.contains(w)
                && lia_slot_realized_cut(domain,(slots-1) as nat,seq![w]+env,expr,y));
        }
        if head.contains(y) {
            assert(values.contains(v0));
            assert(lia_slot_realized_cut(domain,(slots-1) as nat,seq![v0]+env,expr,y));
            assert(exists|w:int| #![trigger Seq::<int>::empty().push(w)] values.contains(w)
                && lia_slot_realized_cut(domain,(slots-1) as nat,seq![w]+env,expr,y));
        }
        if exists|v:int| #![trigger Seq::<int>::empty().push(v)]
            values.contains(v) && lia_slot_realized_cut(domain,(slots-1) as nat,seq![v]+env,expr,y)
        {
            let v = choose|v:int| #![trigger Seq::<int>::empty().push(v)]
                values.contains(v) && lia_slot_realized_cut(domain,(slots-1) as nat,seq![v]+env,expr,y);
            if v == v0 { assert(head.contains(y)); }
            else {
                vstd::seq_lib::lemma_seq_concat_contains_all_elements(seq![v0],tail,v);
                assert(!seq![v0].contains(v));
                assert(tail.contains(v));
                assert(other.contains(y));
            }
            assert(lia_realized_template_cuts(domain,values,slots,env,expr).contains(y));
        }
    }
}

proof fn lemma_lia_window_realized_matches(t:IntIndexedTrace,lo:int,hi:int,slots:nat,env:Seq<int>,expr:IntPoly,y:int)
    requires 0 <= lo <= hi <= t.snapshots_spec().len(),
    ensures
        lia_realized_template_cuts(lia_window_values(t,lo,hi),lia_window_values(t,lo,hi),slots,env,expr).contains(y)
        == lia_slot_realized_cut(lia_window_values(t,lo,hi),slots,env,expr,y),
{
    let domain = lia_window_values(t,lo,hi);
    lemma_lia_realized_template_cuts(domain,domain,slots,env,expr,y);
}

fn lia_wrap_adom(mut body: IntFormula, slots: usize) -> (out: IntFormula)
    ensures
        lia_candidate_forms_preserved(body,out),
        forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_scope_property(out,mask,check)
            ==lia_scope_property(body,lia_inert_slots(slots as nat)+mask,check),
        forall|d:nat| #[trigger] presburger_formula_env_len(d,out)==presburger_formula_env_len(d+slots as nat,body),
        forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        #[trigger] presburger_eval_formula(out,t,i,lo,hi,env)
            == lia_exists_slots(body,slots as nat,t,i,lo,hi,env),
{
    let ghost source = body;
    let mut depth = 0usize;
    assert(lia_inert_slots(0) =~= Seq::<bool>::empty());
    while depth < slots
        invariant depth <= slots,
            lia_candidate_forms_preserved(source,body),
            forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_scope_property(body,mask,check)
                ==lia_scope_property(source,lia_inert_slots(depth as nat)+mask,check),
            forall|d:nat| #[trigger] presburger_formula_env_len(d,body)==presburger_formula_env_len(d+depth as nat,source),
            forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                #[trigger] presburger_eval_formula(body,t,i,lo,hi,env)
                    == lia_exists_slots(source,depth as nat,t,i,lo,hi,env),
        decreases slots-depth,
    {
        let ghost prior = body;
        body = IntFormula::ExAdom(Box::new(body));
        proof {
            assert forall|mask:Seq<bool>,check:LiaScopeCheck| #[trigger] lia_scope_property(body,mask,check)
                ==lia_scope_property(source,lia_inert_slots(depth as nat+1)+mask,check) by {
                lemma_lia_scope_decompose(body,mask,check);
                let child=seq![false]+mask;
                assert(lia_scope_property(prior,child,check)==lia_scope_property(source,lia_inert_slots(depth as nat)+child,check));
                assert(lia_inert_slots(depth as nat).push(false) =~= lia_inert_slots(depth as nat+1));
                assert(lia_inert_slots(depth as nat)+child =~= lia_inert_slots(depth as nat+1)+mask);
            }
            assert forall|d:nat| #[trigger] presburger_formula_env_len(d,body)==presburger_formula_env_len(d+depth as nat+1,source) by {
                assert(presburger_formula_env_len(d+1,prior)==presburger_formula_env_len(d+1+depth as nat,source));
            }
            assert forall|t: IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                #[trigger] presburger_eval_formula(body,t,i,lo,hi,env)
                    == lia_exists_slots(source,depth as nat+1,t,i,lo,hi,env) by {
                assert forall|a:int| #![trigger Seq::<int>::empty().push(a)]
                    presburger_eval_formula(prior,t,i,lo,hi,seq![a]+env)
                        == lia_exists_slots(source,depth as nat,t,i,lo,hi,seq![a]+env) by {};
            }
        }
        depth += 1;
    }
    body
}

fn lia_disjoin_enumerated(values: Vec<IntFormula>, Ghost(source): Ghost<IntFormula>,
    Ghost(expr): Ghost<Option<IntPoly>>, Ghost(slots): Ghost<usize>, Ghost(first): Ghost<int>, Ghost(end): Ghost<int>)
    -> (out: IntFormula)
    requires lia_candidate_vector(values@,source,expr,slots,first,end),
    ensures
        lia_candidate_forms_preserved(source,out),
        forall|outer:Seq<bool>| #[trigger] lia_candidate_scope_at(source,out,expr,slots,outer),
        forall|d:nat| #[trigger] lia_candidate_width_at(source,out,expr,slots,d),
        forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        slots <= env.len() ==> #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) ==
            (exists|k:int| #[trigger] presburger_int_range(k,first,end) &&
                presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,k,env)]+env.skip(slots as int))),
{
    let ghost branches = values@;
    assert forall|i:int| 0<=i<values@.len() implies
        lia_candidate_forms_preserved(source,#[trigger] values@[i]) by {
        assert(lia_candidate_branch(values@[i],source,expr,slots,first+i));
    }
    let out = disjoin_int(values);
    proof {
        assert forall|outer:Seq<bool>| #[trigger] lia_candidate_scope_at(source,out,expr,slots,outer) by {
            if lia_candidate_mask_valid(expr,slots as nat,outer) {
                let old=seq![true]+outer;
                let dst=lia_inert_slots(slots as nat)+outer;
                assert forall|check:LiaScopeCheck| #[trigger] lia_scope_property(out,dst,check) || !lia_scope_property(source,old,check) by {
                    if lia_scope_property(source,old,check) {
                        assert forall|i:int| 0<=i<branches.len() implies #[trigger] lia_scope_property(branches[i],dst,check) by {
                            assert(lia_candidate_branch(branches[i],source,expr,slots,first+i));
                            assert(lia_candidate_scope_at(source,branches[i],expr,slots,outer));
                            reveal(lia_scope_property);
                        }
                        assert(lia_batch_scope_preserved(branches,out,dst,check));
                    }
                }
                reveal(lia_scope_property);
                if linear_in_ex_z_view(int_formula_binder_view(source),old) {
                    assert(lia_scope_property(source,old,LiaScopeCheck::Linearity));
                    assert(lia_scope_property(out,dst,LiaScopeCheck::Linearity));
                }
                if no_bound_ex_z_tp_view(int_formula_binder_view(source),old) {
                    assert(lia_scope_property(source,old,LiaScopeCheck::Timepoint));
                    assert(lia_scope_property(out,dst,LiaScopeCheck::Timepoint));
                }
                assert(lia_formula_masks_preserved(source,out,old,dst));
            }
        }
        assert forall|d:nat| #[trigger] lia_candidate_width_at(source,out,expr,slots,d) by {
            let at=d+slots as nat;
            let cap=presburger_env_max(presburger_formula_env_len(d+1,source),
                crate::lia_compiler::presburger_slope_env_len(at,expr));
            assert forall|i:int| 0<=i<branches.len() implies presburger_formula_env_len(at,#[trigger] branches[i])<=cap by {
                assert(lia_candidate_branch(branches[i],source,expr,slots,first+i));
                assert(lia_candidate_width_at(source,branches[i],expr,slots,d));
            }
            lemma_lia_batch_width(branches,at,cap);
            assert(presburger_formula_env_len(at,out)<=lia_batch_env_width(branches,at));
        }
        assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            slots <= env.len() implies #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) ==
                (exists|k:int| #[trigger] presburger_int_range(k,first,end) &&
                    presburger_eval_formula(source,t,i,lo,hi,seq![lia_candidate_value(expr,k,env)]+env.skip(slots as int))) by {
            lemma_lia_offset_candidates(branches,source,expr,slots,first,end,t,i,lo,hi,env);
        }
    }
    out
}

spec fn lia_template_branch_holds(source:IntFormula, expr:IntPoly, remaining:nat, slots:usize, period:int,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>) -> bool
    decreases remaining,
{
    if remaining == 0 {
        exists|k:int| #[trigger] presburger_int_range(k,-period,period+1) &&
            presburger_eval_formula(source,t,i,lo,hi,seq![presburger_eval_poly(expr,env)+k]+env.skip(slots as int))
    } else {
        exists|v:int| #![trigger Seq::<int>::empty().push(v)] presburger_value_in_window(t,lo,hi,v) &&
            lia_template_branch_holds(source,expr,(remaining-1) as nat,slots,period,t,i,lo,hi,seq![v]+env)
    }
}

spec fn lia_cut_matches(source:IntFormula, cutoff:int,period:int,t:IntIndexedTrace,i:int,lo:int,hi:int,base:Seq<int>) -> bool {
    exists|k:int| #[trigger] presburger_int_range(k,-period,period+1) &&
        presburger_eval_formula(source,t,i,lo,hi,seq![cutoff+k]+base)
}

proof fn lemma_lia_template_branch_by_cuts(
    source:IntFormula,expr:IntPoly,remaining:nat,used:nat,slots:usize,period:int,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>,base:Seq<int>,
)
    requires 0 <= lo <= hi <= t.snapshots_spec().len(), slots as nat == used+remaining,
        used <= env.len(), env.skip(used as int) == base,
    ensures lia_template_branch_holds(source,expr,remaining,slots,period,t,i,lo,hi,env) ==
        (exists|cut:int| #[trigger] lia_slot_realized_cut(lia_window_values(t,lo,hi),remaining,env,expr,cut)
            && lia_cut_matches(source,cut,period,t,i,lo,hi,base)),
    decreases remaining,
{
    let domain = lia_window_values(t,lo,hi);
    if remaining == 0 {
        let c = presburger_eval_poly(expr,env);
        assert(env.skip(slots as int) == base);
        assert(lia_slot_realized_cut(domain,0,env,expr,c));
        if exists|cut:int| #[trigger] lia_slot_realized_cut(domain,0,env,expr,cut)
            && lia_cut_matches(source,cut,period,t,i,lo,hi,base)
        {
            let cut = choose|cut:int| #[trigger] lia_slot_realized_cut(domain,0,env,expr,cut)
                && lia_cut_matches(source,cut,period,t,i,lo,hi,base);
            assert(cut == c);
        }
    } else {
        let more = (remaining-1) as nat;
        let branch = lia_template_branch_holds(source,expr,remaining,slots,period,t,i,lo,hi,env);
        if branch {
            let v = choose|v:int| #![trigger Seq::<int>::empty().push(v)] presburger_value_in_window(t,lo,hi,v)
                && lia_template_branch_holds(source,expr,more,slots,period,t,i,lo,hi,seq![v]+env);
            let next = seq![v]+env;
            assert(next.skip(used as int+1) =~= base) by {
                assert forall|k:int| 0 <= k < base.len() implies #[trigger] next.skip(used as int+1)[k] == base[k] by {
                    assert(next[k+used as int+1] == env[k+used as int]);
                }
            }
            lemma_lia_window_values(t,lo,hi,v);
            lemma_lia_template_branch_by_cuts(source,expr,more,used+1,slots,period,t,i,lo,hi,next,base);
            let cut = choose|cut:int| #[trigger] lia_slot_realized_cut(domain,more,next,expr,cut)
                && lia_cut_matches(source,cut,period,t,i,lo,hi,base);
            assert(lia_slot_realized_cut(domain,remaining,env,expr,cut));
        }
        if exists|cut:int| #[trigger] lia_slot_realized_cut(domain,remaining,env,expr,cut)
            && lia_cut_matches(source,cut,period,t,i,lo,hi,base)
        {
            let cut = choose|cut:int| #[trigger] lia_slot_realized_cut(domain,remaining,env,expr,cut)
                && lia_cut_matches(source,cut,period,t,i,lo,hi,base);
            let v = choose|v:int| #![trigger Seq::<int>::empty().push(v)]
                domain.contains(v) && lia_slot_realized_cut(domain,more,seq![v]+env,expr,cut);
            let next = seq![v]+env;
            assert(next.skip(used as int+1) =~= base) by {
                assert forall|k:int| 0 <= k < base.len() implies #[trigger] next.skip(used as int+1)[k] == base[k] by {
                    assert(next[k+used as int+1] == env[k+used as int]);
                }
            }
            lemma_lia_window_values(t,lo,hi,v);
            lemma_lia_template_branch_by_cuts(source,expr,more,used+1,slots,period,t,i,lo,hi,next,base);
            assert(lia_template_branch_holds(source,expr,more,slots,period,t,i,lo,hi,next));
            assert(branch);
        }
    }
}

spec fn lia_template_cut_sequence(domain:Seq<int>,templates:Seq<IntTemplate>,base:Seq<int>) -> Seq<int>
    decreases templates.len(),
{
    if templates.len() == 0 { Seq::empty() } else {
        let template = templates[0];
        lia_realized_template_cuts(domain,domain,template.slots as nat,base,template.expr)
            + lia_template_cut_sequence(domain,templates.drop_first(),base)
    }
}

proof fn lemma_lia_all_realized_cuts(domain:Seq<int>,templates:Seq<IntTemplate>,base:Seq<int>,cut:int)
    ensures lia_template_cut_sequence(domain,templates,base).contains(cut) ==
        (exists|j:int| 0 <= j < templates.len() && #[trigger]
            lia_slot_realized_cut(domain,templates[j].slots as nat,base,templates[j].expr,cut)),
    decreases templates.len(),
{
    if templates.len() > 0 {
        let hd = templates[0];
        let tail = templates.drop_first();
        let p = lia_realized_template_cuts(domain,domain,hd.slots as nat,base,hd.expr);
        let q = lia_template_cut_sequence(domain,tail,base);
        lemma_lia_realized_template_cuts(domain,domain,hd.slots as nat,base,hd.expr,cut);
        lemma_lia_all_realized_cuts(domain,tail,base,cut);
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(p,q,cut);
        assert(p.contains(cut) == lia_slot_realized_cut(domain,hd.slots as nat,base,hd.expr,cut));
        if q.contains(cut) {
            let j = choose|j:int| 0 <= j < tail.len() && #[trigger]
                lia_slot_realized_cut(domain,tail[j].slots as nat,base,tail[j].expr,cut);
            assert(templates[j+1] == tail[j]);
        }
        if p.contains(cut) {
            assert(lia_slot_realized_cut(domain,templates[0].slots as nat,base,templates[0].expr,cut));
        }
        if exists|j:int| 0 <= j < templates.len() && #[trigger]
            lia_slot_realized_cut(domain,templates[j].slots as nat,base,templates[j].expr,cut)
        {
            let j = choose|j:int| 0 <= j < templates.len() && #[trigger]
                lia_slot_realized_cut(domain,templates[j].slots as nat,base,templates[j].expr,cut);
            if j == 0 { assert(p.contains(cut)); }
            else {
                assert(tail[j-1] == templates[j]);
                assert(lia_slot_realized_cut(domain,tail[j-1].slots as nat,base,tail[j-1].expr,cut));
                assert(q.contains(cut));
            }
        }
    }
}

spec fn lia_template_candidate_prediction(source:IntFormula,templates:Seq<IntTemplate>,period:int,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>) -> bool {
    (exists|z:int| #[trigger] presburger_int_range(z,0,period)
        && presburger_eval_formula(source,t,i,lo,hi,seq![z]+env))
    || (exists|j:int| 0 <= j < templates.len() && #[trigger]
        lia_template_branch_holds(source,templates[j].expr,templates[j].slots as nat,
           templates[j].slots,period,t,i,lo,hi,env))
}

/// Characterize the formula emitted by the candidate fold when all realized cuts preserve truth.
proof fn lemma_lia_candidates_complete(source:IntFormula,templates:Seq<IntTemplate>,period:int,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>)
    requires 0 < period, 0 <= lo <= hi <= t.snapshots_spec().len(),
        forall|x:int,y:int| #![trigger seq![x], seq![y]]
            x % period == y % period && lia_agrees_on_cuts(lia_template_cut_sequence(
                lia_window_values(t,lo,hi),templates,env),x,y)
                ==> presburger_eval_formula(source,t,i,lo,hi,seq![x]+env) ==
                    presburger_eval_formula(source,t,i,lo,hi,seq![y]+env),
    ensures lia_template_candidate_prediction(source,templates,period,t,i,lo,hi,env) ==
        (exists|z:int| #![trigger seq![z]] presburger_eval_formula(source,t,i,lo,hi,seq![z]+env)),
{
    let domain = lia_window_values(t,lo,hi);
    let cuts = lia_template_cut_sequence(domain,templates,env);
    if lia_template_candidate_prediction(source,templates,period,t,i,lo,hi,env) {
        if exists|q:int| #[trigger] presburger_int_range(q,0,period)
            && presburger_eval_formula(source,t,i,lo,hi,seq![q]+env)
        {
            let q = choose|q:int| #[trigger] presburger_int_range(q,0,period)
                && presburger_eval_formula(source,t,i,lo,hi,seq![q]+env);
            assert(presburger_eval_formula(source,t,i,lo,hi,seq![q]+env));
        } else {
            let j = choose|j:int| 0 <= j < templates.len() && #[trigger]
                lia_template_branch_holds(source,templates[j].expr,templates[j].slots as nat,
                    templates[j].slots,period,t,i,lo,hi,env);
            let e = templates[j].expr;
            let n = templates[j].slots;
            assert(env.skip(0) =~= env);
            lemma_lia_template_branch_by_cuts(source,e,n as nat,0,n,period,t,i,lo,hi,env,env);
            let c = choose|cut:int| #[trigger] lia_slot_realized_cut(domain,n as nat,env,e,cut)
                && lia_cut_matches(source,cut,period,t,i,lo,hi,env);
            let k = choose|k:int| #[trigger] presburger_int_range(k,-period,period+1) &&
                presburger_eval_formula(source,t,i,lo,hi,seq![c+k]+env);
            assert(presburger_eval_formula(source,t,i,lo,hi,seq![c+k]+env));
        }
    }
    if exists|z:int| #![trigger seq![z]] presburger_eval_formula(source,t,i,lo,hi,seq![z]+env) {
        let x = choose|z:int| #![trigger seq![z]] presburger_eval_formula(source,t,i,lo,hi,seq![z]+env);
        let y = lemma_lia_candidate_cut_coverage(cuts,period,x);
        assert(presburger_eval_formula(source,t,i,lo,hi,seq![y]+env));
        if 0 <= y < period {
            assert(presburger_int_range(y,0,period));
        } else {
            let j = choose|j:int| 0 <= j < cuts.len() && -period <= y-#[trigger] cuts[j] <= period;
            let c = cuts[j];
            assert(cuts.contains(c));
            let k = y-c;
            assert(presburger_int_range(k,-period,period+1));
            assert(lia_cut_matches(source,c,period,t,i,lo,hi,env));
            lemma_lia_all_realized_cuts(domain,templates,env,c);
            let j = choose|j:int| 0 <= j < templates.len() && #[trigger]
                lia_slot_realized_cut(domain,templates[j].slots as nat,env,templates[j].expr,c);
            let e = templates[j].expr;
            let n = templates[j].slots;
            assert(env.skip(0) =~= env);
            lemma_lia_template_branch_by_cuts(source,e,n as nat,0,n,period,t,i,lo,hi,env,env);
            assert(lia_template_branch_holds(source,e,n as nat,n,period,t,i,lo,hi,env));
        }
    }
}

proof fn lemma_lia_adom_enumerated(body:IntFormula,source:IntFormula,expr:IntPoly,remaining:nat,slots:usize,period:int,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>)
    requires
        slots <= remaining+env.len(),
        forall|g:Seq<int>| slots <= g.len() ==> #[trigger] presburger_eval_formula(body,t,i,lo,hi,g) ==
            lia_template_branch_holds(source,expr,0,slots,period,t,i,lo,hi,g),
    ensures lia_exists_slots(body,remaining,t,i,lo,hi,env) ==
        lia_template_branch_holds(source,expr,remaining,slots,period,t,i,lo,hi,env),
    decreases remaining,
{
    if remaining > 0 {
        assert forall|v:int| #![trigger Seq::<int>::empty().push(v)]
            lia_exists_slots(body,(remaining-1) as nat,t,i,lo,hi,seq![v]+env) ==
                lia_template_branch_holds(source,expr,(remaining-1) as nat,slots,period,t,i,lo,hi,seq![v]+env) by {
            lemma_lia_adom_enumerated(body,source,expr,(remaining-1) as nat,slots,period,t,i,lo,hi,seq![v]+env);
        }
    }
}

spec fn lia_template_scope_at(source:IntFormula,branch:IntFormula,expr:IntPoly,slots:usize,outer:Seq<bool>) -> bool {
    lia_candidate_mask_valid(Some(expr),slots as nat,outer)
        ==> lia_formula_masks_preserved(source,branch,seq![true]+outer,outer)
}

fn lia_enumerate_template_branch(source:&IntFormula,expr:&IntPoly,slots:usize,period:i128)
    -> (out: Result<IntFormula,LiaPhillyRqcError>)
    requires 0 <= period < i128::MAX,
    ensures
        matches!(out, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        out.is_ok() ==> lia_candidate_forms_preserved(*source,out.unwrap()),
        out.is_ok() ==> forall|outer:Seq<bool>| #[trigger] lia_template_scope_at(*source,out.unwrap(),*expr,slots,outer),
        out.is_ok() ==> forall|d:nat| #[trigger] presburger_formula_env_len(d,out.unwrap())
            <=presburger_env_max(presburger_formula_env_len(d+1,*source),presburger_poly_env_len(d+slots as nat,*expr)),
        out.is_ok() ==> forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        #[trigger] presburger_eval_formula(out.unwrap(),t,i,lo,hi,env) ==
            lia_template_branch_holds(*source,*expr,slots as nat,slots,period as int,t,i,lo,hi,env),
{
    let offsets = match lia_enumerate_candidates(source,Some(expr),slots,-period,period+1) {
        Ok(values) => values, Err(error) => return Err(error),
    };
    let body = lia_disjoin_enumerated(offsets,Ghost(*source),Ghost(Some(*expr)),Ghost(slots),
        Ghost(-(period as int)),Ghost(period as int+1));
    let out = lia_wrap_adom(body,slots);
    proof {
        assert forall|outer:Seq<bool>| #[trigger] lia_template_scope_at(*source,out,*expr,slots,outer) by {
            if lia_candidate_mask_valid(Some(*expr),slots as nat,outer) {
                let dst=lia_inert_slots(slots as nat)+outer;
                assert(lia_candidate_scope_at(*source,body,Some(*expr),slots,outer));
                assert(lia_scope_property(out,outer,LiaScopeCheck::Linearity)==lia_scope_property(body,dst,LiaScopeCheck::Linearity));
                assert(lia_scope_property(out,outer,LiaScopeCheck::Timepoint)==lia_scope_property(body,dst,LiaScopeCheck::Timepoint));
                reveal(lia_scope_property);
            }
        }
        assert forall|d:nat| #[trigger] presburger_formula_env_len(d,out)
            <=presburger_env_max(presburger_formula_env_len(d+1,*source),presburger_poly_env_len(d+slots as nat,*expr)) by {
            assert(lia_candidate_width_at(*source,body,Some(*expr),slots,d));
            assert(presburger_formula_env_len(d,out)==presburger_formula_env_len(d+slots as nat,body));
        }
        assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) ==
            lia_template_branch_holds(*source,*expr,slots as nat,slots,period as int,t,i,lo,hi,env) by {
            assert forall|g:Seq<int>| slots <= g.len() implies #[trigger] presburger_eval_formula(body,t,i,lo,hi,g) ==
                lia_template_branch_holds(*source,*expr,0,slots,period as int,t,i,lo,hi,g) by {
                assert(presburger_eval_formula(body,t,i,lo,hi,g) ==
                    (exists|k:int| #[trigger] presburger_int_range(k,-(period as int),period as int+1) &&
                        presburger_eval_formula(*source,t,i,lo,hi,seq![lia_candidate_value(Some(*expr),k,g)]+g.skip(slots as int))));
            }
            lemma_lia_adom_enumerated(body,*source,*expr,slots as nat,slots,period as int,t,i,lo,hi,env);
        }
    }
    Ok(out)
}

spec fn lia_template_output(branch:IntFormula,source:IntFormula,template:IntTemplate,period:int) -> bool {
    &&& (forall|outer:Seq<bool>| #[trigger] lia_template_scope_at(source,branch,template.expr,template.slots,outer))
    &&& (forall|d:nat| #[trigger] presburger_formula_env_len(d,branch)
        <=presburger_env_max(presburger_formula_env_len(d+1,source),presburger_poly_env_len(d+template.slots as nat,template.expr)))
    &&& lia_candidate_forms_preserved(source,branch)
    &&&     forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        #[trigger] presburger_eval_formula(branch,t,i,lo,hi,env) ==
            lia_template_branch_holds(source,template.expr,template.slots as nat,template.slots,period,t,i,lo,hi,env)
}

spec fn lia_template_vector(values: Seq<IntFormula>,source: IntFormula,templates: Seq<IntTemplate>,period:int) -> bool {
    &&& values.len() == period+templates.len()
    &&& lia_candidate_vector(values.take(period),source,None,0,0,period)
    &&& forall|j:int| 0 <= j < templates.len() ==> #[trigger]
        lia_template_output(values[period+j],source,templates[j],period)
}

proof fn lemma_lia_all_candidates(values:Seq<IntFormula>,source:IntFormula,templates:Seq<IntTemplate>,period:int,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>)
    requires 0 <= period, lia_template_vector(values,source,templates,period),
    ensures lia_any_formula(values,t,i,lo,hi,env) ==
        ((exists|z:int| #[trigger] presburger_int_range(z,0,period)
            && presburger_eval_formula(source,t,i,lo,hi,seq![z]+env))
        || (exists|j:int| 0 <= j < templates.len() && #[trigger]
            lia_template_branch_holds(source,templates[j].expr,templates[j].slots as nat,templates[j].slots,period,t,i,lo,hi,env))),
{
    let base = values.take(period);
    let tail = values.skip(period);
    assert(values =~= base+tail);
    if lia_any_formula(values,t,i,lo,hi,env) {
        let j = choose|j:int| 0 <= j < values.len() && #[trigger] presburger_eval_formula(values[j],t,i,lo,hi,env);
        if j < period {
            assert(values[j] == base[j]);
            assert(lia_any_formula(base,t,i,lo,hi,env));
        } else {
            assert(values[j] == tail[j-period]);
            assert(lia_any_formula(tail,t,i,lo,hi,env));
        }
    }
    if lia_any_formula(base,t,i,lo,hi,env) {
        let j = choose|j:int| 0 <= j < base.len() && #[trigger] presburger_eval_formula(base[j],t,i,lo,hi,env);
        assert(values[j] == base[j]);
        assert(lia_any_formula(values,t,i,lo,hi,env));
    }
    if lia_any_formula(tail,t,i,lo,hi,env) {
        let j = choose|j:int| 0 <= j < tail.len() && #[trigger] presburger_eval_formula(tail[j],t,i,lo,hi,env);
        assert(values[period+j] == tail[j]);
        assert(lia_any_formula(values,t,i,lo,hi,env));
    }
    assert(env.skip(0) =~= env);
    lemma_lia_offset_candidates(base,source,None,0,0,period,t,i,lo,hi,env);
    assert(lia_any_formula(base,t,i,lo,hi,env) ==
        (exists|z:int| #[trigger] presburger_int_range(z,0,period)
            && presburger_eval_formula(source,t,i,lo,hi,seq![z]+env)));
    if lia_any_formula(tail,t,i,lo,hi,env) {
        let j = choose|j:int| 0 <= j < tail.len() && #[trigger] presburger_eval_formula(tail[j],t,i,lo,hi,env);
        assert(tail[j] == values[period+j]);
        assert(lia_template_output(values[period+j],source,templates[j],period));
        assert(lia_template_branch_holds(source,templates[j].expr,templates[j].slots as nat,templates[j].slots,period,t,i,lo,hi,env));
    }
    if exists|j:int| 0 <= j < templates.len() && #[trigger]
        lia_template_branch_holds(source,templates[j].expr,templates[j].slots as nat,templates[j].slots,period,t,i,lo,hi,env)
    {
        let j = choose|j:int| 0 <= j < templates.len() && #[trigger]
            lia_template_branch_holds(source,templates[j].expr,templates[j].slots as nat,templates[j].slots,period,t,i,lo,hi,env);
        assert(tail[j] == values[period+j]);
        assert(lia_template_output(values[period+j],source,templates[j],period));
        assert(presburger_eval_formula(tail[j],t,i,lo,hi,env));
        assert(lia_any_formula(tail,t,i,lo,hi,env));
    }
}

spec fn lia_elimination_masks_at(source:IntFormula,out:IntFormula,outer:Seq<bool>) -> bool {
    linear_in_ex_z_view(int_formula_binder_view(source),seq![true]+outer)
        ==> lia_formula_masks_preserved(source,out,seq![true]+outer,outer)
}

#[verifier::spinoff_prover]
fn lia_build_candidate_disjunction(source: &IntFormula, templates: Vec<IntTemplate>, period: usize)
    -> (out: Result<IntFormula,LiaPhillyRqcError>)
    ensures
        matches!(out, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        out.is_ok() ==> lia_candidate_forms_preserved(*source,out.unwrap()),
        out.is_ok() && is_no_ex_z_spec(*source)
            && lia_template_sources_match(lia_formula_template_sources(*source,0),templates@)
            ==> forall|outer:Seq<bool>| #[trigger] lia_elimination_masks_at(*source,out.unwrap(),outer),
        out.is_ok() && lia_template_sources_match(lia_formula_template_sources(*source,0),templates@)
            ==> forall|d:nat| #[trigger] presburger_formula_env_len(d,out.unwrap())<=presburger_formula_env_len(d+1,*source),
        out.is_ok() ==> forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        #[trigger] presburger_eval_formula(out.unwrap(),t,i,lo,hi,env) ==
            ((exists|z:int| #[trigger] presburger_int_range(z,0,period as int)
                && presburger_eval_formula(*source,t,i,lo,hi,seq![z]+env))
            || (exists|j:int| 0 <= j < templates@.len() && #[trigger]
                lia_template_branch_holds(*source,templates@[j].expr,templates@[j].slots as nat,
                    templates@[j].slots,period as int,t,i,lo,hi,env))),
        out.is_ok() && 0 < period && lia_unit_formula_ready(*source,0,period as int)
            && lia_template_sources_match(lia_formula_template_sources(*source,0),templates@)
        ==> forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            0 <= lo <= hi <= t.snapshots_spec().len() ==> #[trigger]
                presburger_eval_formula(out.unwrap(),t,i,lo,hi,env) ==
                    (exists|z:int| #![trigger seq![z]]
                        presburger_eval_formula(*source,t,i,lo,hi,seq![z]+env)),

{
    let bounded_period = period as i128;
    let mut candidates = match lia_enumerate_candidates(source,None,0,0,bounded_period) {
        Ok(values) => values, Err(error) => return Err(error),
    };
    let mut pos = 0usize;
    assert(candidates@.take(period as int) =~= candidates@);
    while pos < templates.len()
        invariant pos <= templates@.len(), bounded_period == period as i128,
            lia_template_vector(candidates@,*source,templates@.take(pos as int),period as int),
        decreases templates@.len()-pos,
    {
        let template = &templates[pos];
        let branch = match lia_enumerate_template_branch(source,&template.expr,template.slots,bounded_period) {
            Ok(branch) => branch, Err(error) => return Err(error),
        };
        proof {
            let ghost old = candidates@;
            let ghost new = old.push(branch);
            assert(new.take(period as int) =~= old.take(period as int));
            assert(lia_template_output(branch,*source,*template,period as int));
            assert forall|k:int| 0 <= k < pos as int+1 implies #[trigger]
                lia_template_output(new[period as int+k],*source,templates@.take(pos as int+1)[k],period as int) by {
                assert(templates@.take(pos as int+1)[k] == templates@[k]);
                if k < pos {
                    assert(new[period as int+k] == old[period as int+k]);
                    assert(templates@.take(pos as int)[k] == templates@[k]);
                    assert(lia_template_output(old[period as int+k],*source,templates@.take(pos as int)[k],period as int));
                } else {
                    assert(new[period as int+k] == branch);
                    assert(templates@[k] == *template);
                }
            }
        }
        candidates.push(branch);
        pos += 1;
    }
    assert(templates@.take(pos as int) =~= templates@);
    let ghost forms = candidates@;
    assert forall|i:int| 0<=i<candidates@.len() implies
        lia_candidate_forms_preserved(*source,#[trigger] candidates@[i]) by {
        if i<period {
            let residues=candidates@.take(period as int);
            assert(residues[i]==candidates@[i]);
            assert(lia_template_vector(candidates@,*source,templates@,period as int));
            assert(lia_candidate_vector(residues,*source,None,0,0,period as int));
            assert(i==0int+i);
            assert(lia_candidate_branch(residues[i],*source,None,0,0int+i));
        } else {
            let j=i-period as int;
            assert(lia_template_vector(candidates@,*source,templates@,period as int));
            assert(0<=j<templates@.len());
            assert(candidates@[i]==candidates@[period as int+j]);
            assert(lia_template_output(candidates@[period as int+j],*source,templates@[j],period as int));
        }
    }
    let out = disjoin_int(candidates);
    proof {
        if lia_template_sources_match(lia_formula_template_sources(*source,0),templates@) {
            if is_no_ex_z_spec(*source) {
                assert forall|outer:Seq<bool>| #[trigger] lia_elimination_masks_at(*source,out,outer) by {
                    let old=seq![true]+outer;
                    if linear_in_ex_z_view(int_formula_binder_view(*source),old) {
                        let residues=forms.take(period as int);
                        assert(lia_inert_slots(0) =~= Seq::<bool>::empty());
                        assert(lia_inert_slots(0)+outer =~= outer);
                        assert forall|check:LiaScopeCheck| #[trigger] lia_scope_property(out,outer,check) || !lia_scope_property(*source,old,check) by {
                            if lia_scope_property(*source,old,check) {
                                assert forall|i:int| 0<=i<forms.len() implies #[trigger] lia_scope_property(forms[i],outer,check) by {
                                    if i<period {
                                        assert(residues[i]==forms[i]);
                                        assert(lia_candidate_branch(residues[i],*source,None,0,0int+i));
                                        assert(lia_candidate_scope_at(*source,residues[i],None,0,outer));
                                    } else {
                                        let j=i-period as int;
                                        assert(forms[i]==forms[period as int+j]);
                                        let tpl=templates@[j];
                                        assert(lia_template_output(forms[period as int+j],*source,tpl,period as int));
                                        lemma_lia_collected_template_mask(*source,templates@,j,outer);
                                        assert(lia_template_scope_at(*source,forms[i],tpl.expr,tpl.slots,outer));
                                    }
                                    reveal(lia_scope_property);
                                }
                                assert(lia_batch_scope_preserved(forms,out,outer,check));
                            }
                        }
                        reveal(lia_scope_property);
                        assert(lia_scope_property(*source,old,LiaScopeCheck::Linearity));
                        assert(lia_scope_property(out,outer,LiaScopeCheck::Linearity));
                        if no_bound_ex_z_tp_view(int_formula_binder_view(*source),old) {
                            assert(lia_scope_property(*source,old,LiaScopeCheck::Timepoint));
                            assert(lia_scope_property(out,outer,LiaScopeCheck::Timepoint));
                        }
                        assert(lia_formula_masks_preserved(*source,out,old,outer));
                    }
                }
            }
            assert forall|d:nat| #[trigger] presburger_formula_env_len(d,out)<=presburger_formula_env_len(d+1,*source) by {
                let cap=presburger_formula_env_len(d+1,*source);
                let residues=forms.take(period as int);
                assert forall|i:int| 0<=i<forms.len() implies presburger_formula_env_len(d,#[trigger] forms[i])<=cap by {
                    if i<period {
                        assert(residues[i]==forms[i]);
                        assert(lia_candidate_branch(residues[i],*source,None,0,0int+i));
                        assert(lia_candidate_width_at(*source,residues[i],None,0,d));
                    } else {
                        let j=i-period as int;
                        assert(forms[i]==forms[period as int+j]);
                        assert(lia_template_output(forms[period as int+j],*source,templates@[j],period as int));
                        lemma_lia_collected_template_width(*source,templates@,j,d);
                    }
                }
                lemma_lia_batch_width(forms,d,cap);
                assert(presburger_formula_env_len(d,out)<=lia_batch_env_width(forms,d));
            }
        }
        assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
            #[trigger] presburger_eval_formula(out,t,i,lo,hi,env) ==
                ((exists|z:int| #[trigger] presburger_int_range(z,0,period as int)
                    && presburger_eval_formula(*source,t,i,lo,hi,seq![z]+env))
                || (exists|j:int| 0 <= j < templates@.len() && #[trigger]
                    lia_template_branch_holds(*source,templates@[j].expr,templates@[j].slots as nat,
                        templates@[j].slots,period as int,t,i,lo,hi,env))) by {
            lemma_lia_all_candidates(forms,*source,templates@,period as int,t,i,lo,hi,env);
        }
    }
    proof {
        if 0 < period && lia_unit_formula_ready(*source,0,period as int)
            && lia_template_sources_match(lia_formula_template_sources(*source,0),templates@)
        {
            assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
                0 <= lo <= hi <= t.snapshots_spec().len() implies #[trigger]
                    presburger_eval_formula(out,t,i,lo,hi,env) ==
                    (exists|z:int| #![trigger seq![z]] presburger_eval_formula(*source,t,i,lo,hi,seq![z]+env)) by {
                let cuts = lia_template_cut_sequence(lia_window_values(t,lo,hi),templates@,env);
                assert forall|x:int,y:int| #![trigger seq![x], seq![y]]
                    x % (period as int) == y % (period as int) && lia_agrees_on_cuts(cuts,x,y) implies
                        presburger_eval_formula(*source,t,i,lo,hi,seq![x]+env) ==
                            presburger_eval_formula(*source,t,i,lo,hi,seq![y]+env) by {
                    lemma_lia_formula_periodic(*source,period as int,t,i,lo,hi,env,templates@,x,y);
                }
                lemma_lia_candidates_complete(*source,templates@,period as int,t,i,lo,hi,env);
            }
        }
    }
    Ok(out)
}

spec fn lia_formula_template_sources(f:IntFormula, depth:usize) -> Seq<(usize,IntPoly)>
    decreases f,
{
    match f {
        IntFormula::Atom(_) => match lia_template_source(f,depth) {
            Some(p) => seq![(depth,p)], None => Seq::empty(),
        },
        IntFormula::Rel { .. } | IntFormula::Tp(_) => Seq::empty(),
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
        | IntFormula::Eventually(_,p) => lia_formula_template_sources(*p,depth),
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => if depth < usize::MAX {
            lia_formula_template_sources(*p,(depth as int+1) as usize)
        } else { Seq::empty() },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            lia_formula_template_sources(*p,depth)+lia_formula_template_sources(*q,depth),
    }
}

spec fn lia_pending_template_sources(work: Seq<(&IntFormula,usize)>) -> Seq<(usize,IntPoly)>
    decreases work.len(),
{
    if work.len() == 0 { Seq::empty() } else {
        lia_formula_template_sources(*work.last().0,work.last().1)+lia_pending_template_sources(work.drop_last())
    }
}

spec fn lia_template_source_matches(model: (usize, IntPoly), template: IntTemplate) -> bool {
    &&& template.slots == model.0
    &&& (forall|dst:Seq<bool>| #[trigger] lia_template_poly_scope_at(model,template,dst))
    &&& forall|extra:nat| #[trigger] presburger_poly_env_len(extra+model.0 as nat,template.expr)
        <=presburger_poly_env_len(extra+model.0 as nat+1,model.1)
    &&& forall|env:Seq<int>| #[trigger] presburger_eval_poly(template.expr,env)
        == -presburger_eval_poly(model.1,lia_project_environment(env,model.0,0,0))
}

spec fn lia_template_sources_match(models: Seq<(usize,IntPoly)>,templates:Seq<IntTemplate>) -> bool {
    &&& models.len() == templates.len()
    &&& forall|k:int| 0 <= k < models.len() ==> #[trigger] lia_template_source_matches(models[k],templates[k])
}

proof fn lemma_lia_templates_push(
    models:Seq<(usize,IntPoly)>, templates:Seq<IntTemplate>, model:(usize,IntPoly), template:IntTemplate,
)
    requires lia_template_sources_match(models,templates), lia_template_source_matches(model,template),
    ensures lia_template_sources_match(models.push(model),templates.push(template)),
{
}

proof fn lemma_lia_template_pending_push(work: Seq<(&IntFormula,usize)>, node:&IntFormula, depth:usize)
    ensures
        lia_pending_template_sources(work.push((node,depth))) ==
            lia_formula_template_sources(*node,depth)+lia_pending_template_sources(work),
        lia_coefficient_work(work.push((node,depth))) == lia_no_ex_z_formula_size(*node)+lia_coefficient_work(work),
{
    assert(work.push((node,depth)).drop_last() =~= work);
}

#[verifier::spinoff_prover]
fn collect_int_templates(source:&IntFormula) -> (out: Result<Vec<IntTemplate>,LiaPhillyRqcError>)
    ensures
        matches!(out, Ok(_) | Err(LiaPhillyRqcError::BinderIndexOverflow
            | LiaPhillyRqcError::BinderIndexUnderflow | LiaPhillyRqcError::InvalidPlan)),
        out.is_ok() ==> lia_template_sources_match(lia_formula_template_sources(*source,0),out.unwrap()@),
{
    let mut work: Vec<(&IntFormula,usize)> = Vec::new();
    let mut templates = Vec::new();
    let ghost mut collected: Seq<(usize,IntPoly)> = Seq::empty();
    proof {
        lemma_lia_template_pending_push(work@,source,0);
        assert(lia_formula_template_sources(*source,0)+Seq::empty() =~= lia_formula_template_sources(*source,0));
    }
    work.push((source,0));
    while work.len() > 0
        invariant
            lia_template_sources_match(collected,templates@),
            collected+lia_pending_template_sources(work@) == lia_formula_template_sources(*source,0),
        decreases lia_coefficient_work(work@),
    {
        let ghost prior = work@;
        let (node,depth) = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior =~= rest.push((node,depth)));
            lemma_lia_template_pending_push(rest,node,depth);
        }
        match node {
            IntFormula::Atom(_) => {
                match lia_template_one(node,depth) {
                    Ok(Some(template)) => {
                        proof {
                            let p = lia_template_source(*node,depth).unwrap();
                            assert(lia_formula_template_sources(*node,depth) =~= seq![(depth,p)]);
                            assert(lia_template_source_matches((depth,p),template));
                            lemma_lia_templates_push(collected,templates@,(depth,p),template);
                            vstd::seq_lib::lemma_concat_associative(collected,seq![(depth,p)],lia_pending_template_sources(rest));
                            assert(collected.push((depth,p)) =~= collected+seq![(depth,p)]);
                            collected = collected.push((depth,p));
                        }
                        templates.push(template);
                    },
                    Ok(None) => (),
                    Err(error) => return Err(error),
                }
            },
            IntFormula::Rel { .. } | IntFormula::Tp(_) => (),
            IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                | IntFormula::Eventually(_,p) => {
                proof { lemma_lia_template_pending_push(rest,&**p,depth); }
                work.push((&**p,depth));
            },
            IntFormula::ExZ(p) | IntFormula::ExAdom(p) => {
                let child = match add_index(depth,1) { Ok(d) => d, Err(error) => return Err(error) };
                proof { lemma_lia_template_pending_push(rest,&**p,child); }
                work.push((&**p,child));
            },
            IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                proof {
                    lemma_lia_template_pending_push(rest,&**q,depth);
                    lemma_lia_template_pending_push(rest.push((&**q,depth)),&**p,depth);
                    vstd::seq_lib::lemma_concat_associative(lia_formula_template_sources(**p,depth),
                        lia_formula_template_sources(**q,depth),lia_pending_template_sources(rest));
                }
                work.push((&**q,depth));
                work.push((&**p,depth));
            },
        }
    }
    assert(collected =~= lia_formula_template_sources(*source,0));
    Ok(templates)
}

spec fn lia_unit_formula_ready(f:IntFormula, depth:usize, period:int) -> bool
    decreases f,
{
    match f {
        IntFormula::Atom(a) => lia_unit_atom_ready(a,depth,period),
        IntFormula::Rel { args,.. } => !args@.contains(depth),
        IntFormula::Tp(v) => v != depth,
        IntFormula::ExZ(_) => false,
        IntFormula::ExAdom(p) => depth < usize::MAX
            && lia_unit_formula_ready(*p,(depth as int+1) as usize,period),
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p) => lia_unit_formula_ready(*p,depth,period),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            lia_unit_formula_ready(*p,depth,period) && lia_unit_formula_ready(*q,depth,period),
    }
}

spec fn lia_template_model_subset(child:Seq<(usize,IntPoly)>, parent:Seq<(usize,IntPoly)>) -> bool {
    forall|j:int| 0 <= j < child.len() ==> #[trigger] parent.contains(child[j])
}

proof fn lemma_lia_template_subsets(parent:Seq<(usize,IntPoly)>,a:Seq<(usize,IntPoly)>, b:Seq<(usize,IntPoly)>)
    requires lia_template_model_subset(a+b,parent),
    ensures lia_template_model_subset(a,parent), lia_template_model_subset(b,parent),
{
    assert forall|j:int| 0 <= j < a.len() implies #[trigger] parent.contains(a[j]) by {
        assert((a+b)[j] == a[j]);
    }
    assert forall|j:int| 0 <= j < b.len() implies #[trigger] parent.contains(b[j]) by {
        assert((a+b)[a.len() as int+j] == b[j]);
    }
}

spec fn lia_assignment_in_domain(prefix:Seq<int>,domain:Seq<int>) -> bool {
    forall|j:int| 0 <= j < prefix.len() ==> #[trigger] domain.contains(prefix[j])
}

proof fn lemma_lia_prefix_realizes(prefix:Seq<int>,domain:Seq<int>,base:Seq<int>,expr:IntPoly)
    requires lia_assignment_in_domain(prefix,domain),
    ensures lia_slot_realized_cut(domain,prefix.len(),base,expr,presburger_eval_poly(expr,prefix+base)),
    decreases prefix.len(),
{
    if prefix.len() == 0 { assert(prefix+base =~= base); } else {
        let v = prefix.last();
        let older = prefix.drop_last();
        assert(prefix =~= older.push(v));
        assert(prefix =~= older+seq![v]);
        vstd::seq_lib::lemma_concat_associative(older,seq![v],base);
        assert forall|j:int| 0 <= j < older.len() implies #[trigger] domain.contains(older[j]) by {
            assert(prefix[j] == older[j]);
        }
        assert(prefix[prefix.len() as int-1] == v);
        assert(domain.contains(v));
        lemma_lia_prefix_realizes(older,domain,seq![v]+base,expr);
    }
}

proof fn lemma_lia_project_prefix(prefix:Seq<int>,base:Seq<int>,target:usize)
    requires prefix.len() == target,
    ensures lia_project_environment(prefix+base,target,0,0) =~= prefix+seq![0int]+base,
{
    let env = prefix+base;
    let inserted = prefix+seq![0int]+base;
    let projected = lia_project_environment(env,target,0,0);
    assert(inserted.len() == projected.len());
    assert forall|j:int| 0 <= j < inserted.len() implies #[trigger] inserted[j] == projected[j] by {
        if j < target {
            assert(inserted[j] == prefix[j] && env[j] == prefix[j]);
        } else if j == target {
            assert(inserted[j] == 0);
        } else {
            assert(inserted[j] == base[j-target as int-1]);
            assert(env[j-1] == base[j-target as int-1]);
        }
    }
}

proof fn lemma_lia_prefix_substitutions(prefix:Seq<int>,base:Seq<int>,target:usize,x:int)
    requires prefix.len() == target,
    ensures (prefix+seq![0int]+base).update(target as int,x) =~= prefix+seq![x]+base,
{
    let a = (prefix+seq![0int]+base).update(target as int,x);
    let b = prefix+seq![x]+base;
    assert(a.len() == b.len());
    assert forall|j:int| 0 <= j < a.len() implies a[j] == b[j] by {
        if j < target {
            assert(a[j] == prefix[j] && b[j] == prefix[j]);
        } else if j > target {
            assert(a[j] == base[j-target as int-1] && b[j] == base[j-target as int-1]);
        }
    }
}

proof fn lemma_lia_realizes_model_cut(
    domain:Seq<int>,prefix:Seq<int>,base:Seq<int>,models:Seq<(usize,IntPoly)>,templates:Seq<IntTemplate>,
    depth:usize,rest:IntPoly,
)
    requires prefix.len() == depth, lia_assignment_in_domain(prefix,domain),
        models.contains((depth,rest)), lia_template_sources_match(models,templates),
    ensures lia_template_cut_sequence(domain,templates,base).contains(
        -presburger_eval_poly(rest,prefix+seq![0int]+base)),
{
    let j = choose|j:int| 0 <= j < models.len() && #[trigger] models[j] == (depth,rest);
    let template = templates[j];
    assert(lia_template_source_matches(models[j],template));
    let g = prefix+base;
    lemma_lia_project_prefix(prefix,base,depth);
    let cut = presburger_eval_poly(template.expr,g);
    assert(cut == -presburger_eval_poly(rest,prefix+seq![0int]+base));
    lemma_lia_prefix_realizes(prefix,domain,base,template.expr);
    lemma_lia_all_realized_cuts(domain,templates,base,cut);
}

proof fn lemma_lia_periodic_relation(s:IntSnapshot,rel:String,args:Seq<usize>,depth:usize,env:Seq<int>,x:int,y:int)
    requires depth < env.len(), !args.contains(depth),
    ensures presburger_formula_rel_holds(s,rel,args,env.update(depth as int,x)) ==
            presburger_formula_rel_holds(s,rel,args,env.update(depth as int,y)),
{
    let l = env.update(depth as int,x);
    let r = env.update(depth as int,y);
    let rows = presburger_rows_for(s.relations_spec(),rel);
    assert forall|k:int| 0 <= k < args.len() implies #[trigger] presburger_env_at(l,args[k]) ==
        presburger_env_at(r,args[k]) by {
        assert(args[k] != depth);
        if args[k] < env.len() {
            assert(l[args[k] as int] == env[args[k] as int]);
            assert(r[args[k] as int] == env[args[k] as int]);
        }
    }
    assert forall|row:int,k:int| #![trigger rows[row]@[k]]
        0 <= row < rows.len() && 0 <= k < args.len() implies
        (rows[row]@[k].view_int() == presburger_env_at(l,args[k])) ==
        (rows[row]@[k].view_int() == presburger_env_at(r,args[k])) by {
        assert(presburger_env_at(l,args[k]) == presburger_env_at(r,args[k]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_formula_periodic_under_prefix(
    f:IntFormula, depth:usize, period:int, t:IntIndexedTrace,i:int,lo:int,hi:int,
    prefix:Seq<int>,base:Seq<int>,models:Seq<(usize,IntPoly)>,templates:Seq<IntTemplate>,x:int,y:int,
)
    requires
        0 <= lo <= hi <= t.snapshots_spec().len(), prefix.len() == depth, 0 < period,
        lia_assignment_in_domain(prefix,lia_window_values(t,lo,hi)),
        x % period == y % period,
        lia_unit_formula_ready(f,depth,period),
        lia_template_model_subset(lia_formula_template_sources(f,depth),models),
        lia_template_sources_match(models,templates),
        lia_agrees_on_cuts(lia_template_cut_sequence(lia_window_values(t,lo,hi),templates,base),x,y),
    ensures
        presburger_eval_formula(f,t,i,lo,hi,prefix+seq![x]+base) ==
            presburger_eval_formula(f,t,i,lo,hi,prefix+seq![y]+base),
    decreases f,
{
    let domain = lia_window_values(t,lo,hi);
    let ex = prefix+seq![x]+base;
    let ey = prefix+seq![y]+base;
    let env = prefix+seq![0int]+base;
    let cuts = lia_template_cut_sequence(domain,templates,base);
    lemma_lia_prefix_substitutions(prefix,base,depth,x);
    lemma_lia_prefix_substitutions(prefix,base,depth,y);
    match f {
        IntFormula::Atom(a) => {
            if let Some(cut) = lia_atom_cut(a,depth,env) {
                let lhs = a->Cmp_lhs;
                let rest = lia_unit_atom_rest(lhs,depth).unwrap();
                assert(lia_mentions_target(lhs,depth)) by { reveal_with_fuel(lia_mentions_target,2); }
                assert(lia_template_source(f,depth) == Some(rest));
                let sources = lia_formula_template_sources(f,depth);
                assert(sources[0] == (depth,rest));
                assert(models.contains(sources[0]));
                lemma_lia_realizes_model_cut(domain,prefix,base,models,templates,depth,rest);
                let j = choose|j:int| 0 <= j < cuts.len() && #[trigger] cuts[j] == cut;
                assert((x < cuts[j]) == (y < cuts[j]) && (x == cuts[j]) == (y == cuts[j]));
            }
            lemma_lia_atom_periodic(a,depth,period,env,x,y);
        },
        IntFormula::Rel { rel,args } => {
            lemma_lia_periodic_relation(t.snapshots_spec()[i],rel,args@,depth,env,x,y);
        },
        IntFormula::Tp(v) => {
            if v < env.len() {
                assert(ex[v as int] == env[v as int] && ey[v as int] == env[v as int]);
            }
        },
        IntFormula::ExZ(_) => assert(false),
        IntFormula::ExAdom(p) => {
            let children = Children::Unary(*p);
            let d = (depth as int+1) as usize;
            assert forall|a:int| #![trigger Seq::<int>::empty().push(a)]
                presburger_value_in_window(t,lo,hi,a) implies
                    presburger_eval_formula(*p,t,i,lo,hi,seq![a]+ey) ==
                        presburger_eval_formula(*p,t,i,lo,hi,seq![a]+ex) by {
                let next = seq![a]+prefix;
                lemma_lia_window_values(t,lo,hi,a);
                assert forall|j:int| 0 <= j < next.len() implies #[trigger] domain.contains(next[j]) by {
                    if j == 0 { assert(next[j] == a); }
                    else { assert(next[j] == prefix[j-1]); }
                }
                vstd::seq_lib::lemma_concat_associative(seq![a],prefix,seq![x]);
                vstd::seq_lib::lemma_concat_associative(seq![a],prefix+seq![x],base);
                vstd::seq_lib::lemma_concat_associative(seq![a],prefix,seq![y]);
                vstd::seq_lib::lemma_concat_associative(seq![a],prefix+seq![y],base);
                assert(lia_formula_template_sources(*p,d) == lia_formula_template_sources(f,depth));
                lemma_lia_formula_periodic_under_prefix(*p,d,period,t,i,lo,hi,next,base,models,templates,x,y);
            }
            lemma_lia_scope_point(f,children,f,t,i,lo,hi,ex,ey);
        },
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p) => {
            assert(lia_formula_template_sources(*p,depth) == lia_formula_template_sources(f,depth));
            assert forall|j:int| #[trigger] presburger_eval_formula(*p,t,j,lo,hi,ey)
                == presburger_eval_formula(*p,t,j,lo,hi,ex) by {
                lemma_lia_formula_periodic_under_prefix(*p,depth,period,t,j,lo,hi,prefix,base,models,templates,x,y);
            }
            lemma_lia_scope_point(f,Children::Unary(*p),f,t,i,lo,hi,ex,ey);
        },
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_lia_template_subsets(models,lia_formula_template_sources(*p,depth),lia_formula_template_sources(*q,depth));
            assert forall|j:int| #[trigger] presburger_eval_formula(*p,t,j,lo,hi,ey)
                == presburger_eval_formula(*p,t,j,lo,hi,ex) by {
                lemma_lia_formula_periodic_under_prefix(*p,depth,period,t,j,lo,hi,prefix,base,models,templates,x,y);
            }
            assert forall|j:int| #[trigger] presburger_eval_formula(*q,t,j,lo,hi,ey)
                == presburger_eval_formula(*q,t,j,lo,hi,ex) by {
                lemma_lia_formula_periodic_under_prefix(*q,depth,period,t,j,lo,hi,prefix,base,models,templates,x,y);
            }
            lemma_lia_scope_point(f,Children::Binary(*p,*q),f,t,i,lo,hi,ex,ey);
        },
    }
}

proof fn lemma_lia_formula_periodic(f:IntFormula,period:int,t:IntIndexedTrace,i:int,lo:int,hi:int,
    env:Seq<int>,templates:Seq<IntTemplate>,x:int,y:int)
    requires 0 <= lo <= hi <= t.snapshots_spec().len(), 0 < period, x % period == y % period,
        lia_unit_formula_ready(f,0,period), lia_template_sources_match(lia_formula_template_sources(f,0),templates),
        lia_agrees_on_cuts(lia_template_cut_sequence(lia_window_values(t,lo,hi),templates,env),x,y),
    ensures presburger_eval_formula(f,t,i,lo,hi,seq![x]+env) ==
        presburger_eval_formula(f,t,i,lo,hi,seq![y]+env),
{
    let prefix = Seq::<int>::empty();
    let models = lia_formula_template_sources(f,0);
    assert forall|j:int| 0 <= j < models.len() implies #[trigger] models.contains(models[j]) by {};
    assert(prefix+seq![x]+env =~= seq![x]+env);
    assert(prefix+seq![y]+env =~= seq![y]+env);
    lemma_lia_formula_periodic_under_prefix(f,0,period,t,i,lo,hi,prefix,env,models,templates,x,y);
}

spec fn lia_no_target_db(f: IntFormula, target: usize) -> bool
    decreases f,
{
    match f {
        IntFormula::Rel { args, .. } => !args@.contains(target),
        IntFormula::Tp(v) => v != target,
        IntFormula::Atom(_) => true,
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
        | IntFormula::Eventually(_,p) => lia_no_target_db(*p,target),
        IntFormula::ExZ(p) | IntFormula::ExAdom(p) => target < usize::MAX
            && lia_no_target_db(*p,(target as int+1) as usize),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
        | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) =>
            lia_no_target_db(*p,target) && lia_no_target_db(*q,target),
    }
}

spec fn lia_scale_environment(env:Seq<int>,depth:usize,lcm:usize) -> Seq<int> {
    env.update(depth as int,(lcm as int)*presburger_env_at(env,depth))
}

proof fn lemma_lia_scale_environment_binder(env:Seq<int>,a:int,depth:usize,child:usize,lcm:usize)
    requires depth < env.len(), child as int == depth as int+1,
    ensures lia_scale_environment(seq![a]+env,child,lcm) =~= seq![a]+lia_scale_environment(env,depth,lcm),
{
    let inner = seq![a]+env;
    let old = lia_scale_environment(env,depth,lcm);
    let next = lia_scale_environment(inner,child,lcm);
    let target = seq![a]+old;
    assert(inner[child as int] == env[depth as int]);
    assert forall|k:int| 0 <= k < target.len() implies #[trigger] target[k] == next[k] by {
        if k == 0 { assert(inner[k] == a); }
        else {
            assert(target[k] == old[k-1]);
            assert(inner[k] == env[k-1]);
        }
    }
}

spec fn lia_scale_semantic_admission(source:IntFormula,target:usize,lcm:usize) -> bool {
    lcm > 0 && lia_coefficients_divide(source,target,lcm as int) &&
        int_formula_moduli_valid_spec(source) && lia_no_target_db(source,target)
}

spec fn lia_scale_tree_agrees(source:IntFormula,out:IntFormula,depth:usize,lcm:usize,period:usize) -> bool {
    &&& (forall|mask:Seq<bool>| no_bound_ex_z_tp_view(int_formula_binder_view(source),mask)
        ==> #[trigger] no_bound_ex_z_tp_view(int_formula_binder_view(out),mask))
    &&& (int_formula_moduli_valid_spec(source) ==> int_formula_moduli_valid_spec(out))
    &&& (forall|d:nat| #[trigger] presburger_formula_env_len(d,out) <= presburger_formula_env_len(d,source))
    &&& (forall|mask:Seq<bool>| linear_in_ex_z_view(int_formula_binder_view(source),mask) ==>
         #[trigger] linear_in_ex_z_view(int_formula_binder_view(out),mask))
    &&& (is_no_ex_z_spec(source) && lia_no_target_db(source,depth) ==> lia_unit_formula_ready(out,depth,period as int))
    &&& (lia_scale_semantic_admission(source,depth,lcm) ==> forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>|
        depth < env.len() ==> #[trigger] presburger_eval_formula(out,t,i,lo,hi,lia_scale_environment(env,depth,lcm)) ==
            presburger_eval_formula(source,t,i,lo,hi,env))
}

proof fn lemma_lia_period_divides_trans(a:int,b:int,c:int)
    requires a > 0, b > 0, c > 0, b % a == 0, c % b == 0,
    ensures c % a == 0,
{
    let p = b/a;
    lemma_fundamental_div_mod(b,a);
    assert(b == a*p);
    assert(p > 0) by (nonlinear_arith) requires a > 0, b > 0, b == a*p;
    lemma_period_multiple_mod_invariant(c,0,a,b,p);
}

proof fn lemma_lia_unit_formula_period_extend(f:IntFormula, target:usize, old:int,new:int)
    requires old > 0, new > 0, new % old == 0, lia_unit_formula_ready(f,target,old),
    ensures lia_unit_formula_ready(f,target,new),
    decreases f,
{
    match f {
        IntFormula::Atom(a) => {
            if let IntArithAtom::Congr {expr,modulus,..} = a {
                if lia_mentions_target(expr,target) {
                    lemma_lia_period_divides_trans(modulus as int,old,new);
                }
            }
        },
        IntFormula::Rel { .. } | IntFormula::Tp(_) => {},
        IntFormula::ExZ(_) => assert(false),
        IntFormula::ExAdom(p) => lemma_lia_unit_formula_period_extend(*p,(target as int+1) as usize,old,new),
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p) => lemma_lia_unit_formula_period_extend(*p,target,old,new),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_lia_unit_formula_period_extend(*p,target,old,new);
            lemma_lia_unit_formula_period_extend(*q,target,old,new);
        },
    }
}

proof fn lemma_lia_scale_tree_period_extend(source:IntFormula,out:IntFormula,target:usize,lcm:usize,old:usize,new:usize)
    requires old > 0, new > 0, new as int % old as int == 0, lia_scale_tree_agrees(source,out,target,lcm,old),
    ensures lia_scale_tree_agrees(source,out,target,lcm,new),
{
    if is_no_ex_z_spec(source) && lia_no_target_db(source,target) {
        lemma_lia_unit_formula_period_extend(out,target,old as int,new as int);
    }
}

spec fn lia_scale_tree_children(source:IntFormula,children:Children<IntFormula>,depth:usize,lcm:usize,period:usize) -> bool {
    match (source,children) {
        (IntFormula::ExAdom(p) | IntFormula::ExZ(p),Children::Unary(q)) =>
            depth < usize::MAX && lia_scale_tree_agrees(*p,q,(depth as int+1) as usize,lcm,period),
        (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p),Children::Unary(q)) => lia_scale_tree_agrees(*p,q,depth,lcm,period),
        (IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
            | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q),Children::Binary(r,s)) =>
            lia_scale_tree_agrees(*p,r,depth,lcm,period) && lia_scale_tree_agrees(*q,s,depth,lcm,period),
        _ => false,
    }
}

proof fn lemma_lia_scale_child_semantics(source:IntFormula,children:Children<IntFormula>,result:IntFormula,
    depth:usize,lcm:usize,period:usize,t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>)
    requires lia_scale_tree_children(source,children,depth,lcm,period), lia_rebuild_spec(source,children) == Some(result),
        depth < env.len(), lia_scale_semantic_admission(source,depth,lcm),
    ensures presburger_eval_formula(result,t,i,lo,hi,lia_scale_environment(env,depth,lcm)) ==
        presburger_eval_formula(source,t,i,lo,hi,env),
{
    let next = lia_scale_environment(env,depth,lcm);
    match (source,children) {
        (IntFormula::ExAdom(p) | IntFormula::ExZ(p),Children::Unary(q)) => {
            let child = (depth as int+1) as usize;
            assert(lia_scale_semantic_admission(*p,child,lcm));
            assert forall|a:int| #![trigger Seq::<int>::empty().push(a)]
                presburger_eval_formula(q,t,i,lo,hi,seq![a]+next) ==
                    presburger_eval_formula(*p,t,i,lo,hi,seq![a]+env) by {
                lemma_lia_scale_environment_binder(env,a,depth,child,lcm);
                assert(presburger_eval_formula(q,t,i,lo,hi,lia_scale_environment(seq![a]+env,child,lcm)) ==
                    presburger_eval_formula(*p,t,i,lo,hi,seq![a]+env));
            }
        },
        (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p),Children::Unary(q)) => {
            assert(lia_scale_semantic_admission(*p,depth,lcm));
        },
        (IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
            | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q),Children::Binary(r,s)) => {
            assert(lia_scale_semantic_admission(*p,depth,lcm));
            assert(lia_scale_semantic_admission(*q,depth,lcm));
        },
        _ => assert(false),
    }
    lemma_lia_scope_point(source,children,result,t,i,lo,hi,env,next);
}

fn lia_scale_join(node:&IntFormula,children:Children<IntFormula>,_depth:usize,_lcm:usize,_period:usize)
    -> (out: Result<IntFormula,LiaPhillyRqcError>)
    requires lia_scale_tree_children(*node,children,_depth,_lcm,_period),
    ensures out.is_ok() ==> lia_scale_tree_agrees(*node,out.unwrap(),_depth,_lcm,_period),
        out.is_err() ==> out == Err(LiaPhillyRqcError::InvalidPlan),
{
    let ghost inputs = children;
    let out = match lia_rebuild_nonleaf(node,children) { Ok(out) => out, Err(error) => return Err(error) };
    proof {
        assert(lia_scale_semantic_admission(*node,_depth,_lcm) ==>
            forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>| _depth < env.len() ==> #[trigger]
                presburger_eval_formula(out,t,i,lo,hi,lia_scale_environment(env,_depth,_lcm)) ==
                    presburger_eval_formula(*node,t,i,lo,hi,env)) by {
            if lia_scale_semantic_admission(*node,_depth,_lcm) {
                assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>| _depth < env.len() implies #[trigger]
                    presburger_eval_formula(out,t,i,lo,hi,lia_scale_environment(env,_depth,_lcm)) ==
                    presburger_eval_formula(*node,t,i,lo,hi,env) by {
                    lemma_lia_scale_child_semantics(*node,inputs,out,_depth,_lcm,_period,t,i,lo,hi,env);
                }
            }
        }
        let ghost f=*node;
        let ghost g=out;
        let ghost c=inputs;
    assert forall|m:Seq<bool>| no_bound_ex_z_tp_view(int_formula_binder_view(f),m)
        implies #[trigger] no_bound_ex_z_tp_view(int_formula_binder_view(g),m) by {
        match (f,c) {
            (IntFormula::ExAdom(p)|IntFormula::ExZ(p),Children::Unary(q)) => {
                let ms=seq![matches!(f,IntFormula::ExZ(_))]+m;
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(*p),ms));
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(q),ms));
            },
            (IntFormula::Neg(p)|IntFormula::Prev(_,p)|IntFormula::Next(_,p)|IntFormula::Once(_,p)
             | IntFormula::Eventually(_,p),Children::Unary(q)) => { assert(no_bound_ex_z_tp_view(int_formula_binder_view(*p),m)); assert(no_bound_ex_z_tp_view(int_formula_binder_view(q),m)); },
            (IntFormula::Conj(p,r)|IntFormula::Disj(p,r)|IntFormula::Since(_,p,r)
             | IntFormula::Until(_,p,r),Children::Binary(a,b)) => {
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(*p),m)); assert(no_bound_ex_z_tp_view(int_formula_binder_view(a),m));
                assert(no_bound_ex_z_tp_view(int_formula_binder_view(*r),m)); assert(no_bound_ex_z_tp_view(int_formula_binder_view(b),m));
            },
            _=>assert(false),
        }
    }
        assert forall|d:nat| #[trigger] presburger_formula_env_len(d,out) <= presburger_formula_env_len(d,*node) by {
            match (*node,inputs) {
                (IntFormula::ExAdom(p) | IntFormula::ExZ(p),Children::Unary(q)) =>
                    assert(presburger_formula_env_len(d+1,q) <= presburger_formula_env_len(d+1,*p)),
                (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                    | IntFormula::Eventually(_,p),Children::Unary(q)) =>
                    assert(presburger_formula_env_len(d,q) <= presburger_formula_env_len(d,*p)),
                (IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q)
                    | IntFormula::Until(_,p,q),Children::Binary(r,s)) => {
                    assert(presburger_formula_env_len(d,r) <= presburger_formula_env_len(d,*p));
                    assert(presburger_formula_env_len(d,s) <= presburger_formula_env_len(d,*q));
                },
                _ => assert(false),
            }
        }
        assert forall|mask:Seq<bool>| linear_in_ex_z_view(int_formula_binder_view(*node),mask) implies
            #[trigger] linear_in_ex_z_view(int_formula_binder_view(out),mask) by {
            reveal_with_fuel(int_formula_binder_view,2);
            match (*node,inputs) {
                (IntFormula::ExAdom(p),Children::Unary(q)) => {
                    assert(linear_in_ex_z_view(int_formula_binder_view(*p),seq![false]+mask));
                    assert(linear_in_ex_z_view(int_formula_binder_view(q),seq![false]+mask));
                },
                (IntFormula::ExZ(p),Children::Unary(q)) => {
                    assert(linear_in_ex_z_view(int_formula_binder_view(*p),seq![true]+mask));
                    assert(linear_in_ex_z_view(int_formula_binder_view(q),seq![true]+mask));
                },
                (IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                    | IntFormula::Eventually(_,p),Children::Unary(q)) => {
                    assert(linear_in_ex_z_view(int_formula_binder_view(*p),mask));
                    assert(linear_in_ex_z_view(int_formula_binder_view(q),mask));
                },
                (IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q)
                    | IntFormula::Until(_,p,q),Children::Binary(r,s)) => {
                    assert(linear_in_ex_z_view(int_formula_binder_view(*p),mask));
                    assert(linear_in_ex_z_view(int_formula_binder_view(*q),mask));
                    assert(linear_in_ex_z_view(int_formula_binder_view(r),mask));
                    assert(linear_in_ex_z_view(int_formula_binder_view(s),mask));
                },
                _ => assert(false),
            }
        }
        assert(lia_scale_tree_agrees(*node,out,_depth,_lcm,_period));
    }
    Ok(out)
}

fn lia_scale_leaf(node:&IntFormula,depth:usize,lcm:usize,period:usize)
    -> (out: Result<(IntFormula,usize),LiaPhillyRqcError>)
    requires *node is Tp || *node is Rel || *node is Atom,
    ensures out.is_ok() ==> lia_scale_tree_agrees(*node,out.unwrap().0,depth,lcm,out.unwrap().1)
        && (period > 0 ==> out.unwrap().1 > 0 && out.unwrap().1 as int % period as int == 0)
        && (period_within_budget_spec(period) ==> period_within_budget_spec(out.unwrap().1)),
        match out {
            Err(error) => error != LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain
                && (error == LiaPhillyRqcError::NonLinearExZTarget ==> !lia_formula_target_linear(*node,depth)),
            _ => true,
        },
{
    let (result,joint) = match node {
        IntFormula::Atom(a) => match lia_scale_target_atom(a,depth,lcm,period) {
            Ok(out) => out, Err(error) => return Err(error),
        },
        IntFormula::Tp(v) => (IntFormula::Tp(*v),period),
        IntFormula::Rel {rel,args} => (IntFormula::Rel {rel:rel.clone(),args:args.clone()},period),
        _ => return Err(LiaPhillyRqcError::InvalidPlan),
    };
    proof {
        if period > 0 && joint == period { lemma_mod_self_0(period as int); }
        assert(lia_scale_semantic_admission(*node,depth,lcm) ==>
            forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>| depth < env.len() ==> #[trigger]
                presburger_eval_formula(result,t,i,lo,hi,lia_scale_environment(env,depth,lcm)) ==
                    presburger_eval_formula(*node,t,i,lo,hi,env)) by {
            if lia_scale_semantic_admission(*node,depth,lcm) {
                assert forall|t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>| depth < env.len() implies #[trigger]
                    presburger_eval_formula(result,t,i,lo,hi,lia_scale_environment(env,depth,lcm)) ==
                    presburger_eval_formula(*node,t,i,lo,hi,env) by {
                    let scaled = lia_scale_environment(env,depth,lcm);
                    let x = presburger_env_at(env,depth);
                    let y = (lcm as int)*x;
                    assert(env.update(depth as int,x) =~= env);
                    match *node {
                        IntFormula::Atom(atom) => {
                            assert(lia_atom_scaling_admitted(atom,depth,lcm));
                            assert(presburger_eval_atom(result->Atom_0,scaled) == presburger_eval_atom(atom,env));
                        },
                        IntFormula::Rel {rel,args} => {
                            lemma_lia_periodic_relation(t.snapshots_spec()[i],rel,args@,depth,env,x,y);
                        },
                        IntFormula::Tp(v) => {
                            if v < env.len() { assert(scaled[v as int] == env[v as int]); }
                            assert(presburger_env_at(scaled,v) == presburger_env_at(env,v));
                        },
                        _ => assert(false),
                    }
                }
            }
        }
        assert forall|d:nat| #[trigger] presburger_formula_env_len(d,result) <= presburger_formula_env_len(d,*node) by {
            if let IntFormula::Atom(a) = *node {
                assert(presburger_atom_env_len(d,result->Atom_0) <= presburger_atom_env_len(d,a));
            }
        }
        assert forall|mask:Seq<bool>| linear_in_ex_z_view(int_formula_binder_view(*node),mask) implies
            #[trigger] linear_in_ex_z_view(int_formula_binder_view(result),mask) by {
            if let IntFormula::Atom(a) = *node {
                assert(linear_in_ex_z_view(presburger_atom_binder_view(a),mask));
                assert(linear_in_ex_z_view(presburger_atom_binder_view(result->Atom_0),mask));
            }
        }
        assert(lia_scale_tree_agrees(*node,result,depth,lcm,joint));
    }
    Ok((result,joint))
}

spec fn lia_scale_values_match(values:Seq<IntFormula>,source:Seq<(IntFormula,usize)>,lcm:usize,period:usize) -> bool {
    &&& values.len() == source.len()
    &&& forall|k:int| 0 <= k < values.len() ==> #[trigger] lia_scale_tree_agrees(source[k].0,values[k],source[k].1,lcm,period)
}

proof fn lemma_lia_scale_values_extend(values:Seq<IntFormula>,source:Seq<(IntFormula,usize)>,lcm:usize,old:usize,new:usize)
    requires old > 0, new > 0, new as int % old as int == 0, lia_scale_values_match(values,source,lcm,old),
    ensures lia_scale_values_match(values,source,lcm,new),
{
    assert forall|k:int| 0 <= k < values.len() implies #[trigger] lia_scale_tree_agrees(source[k].0,values[k],source[k].1,lcm,new) by {
        assert(lia_scale_tree_agrees(source[k].0,values[k],source[k].1,lcm,old));
        lemma_lia_scale_tree_period_extend(source[k].0,values[k],source[k].1,lcm,old,new);
    }
}

proof fn lemma_lia_scale_values_push(values:Seq<IntFormula>,source:Seq<(IntFormula,usize)>,
    out:IntFormula,model:(IntFormula,usize),lcm:usize,period:usize)
    requires lia_scale_values_match(values,source,lcm,period), lia_scale_tree_agrees(model.0,out,model.1,lcm,period),
    ensures lia_scale_values_match(values.push(out),source.push(model),lcm,period),
{
}

proof fn lemma_lia_scale_values_pop(values:Seq<IntFormula>,source:Seq<(IntFormula,usize)>,lcm:usize,period:usize)
    requires values.len() > 0, lia_scale_values_match(values,source,lcm,period),
    ensures lia_scale_values_match(values.drop_last(),source.drop_last(),lcm,period),
        lia_scale_tree_agrees(source.last().0,values.last(),source.last().1,lcm,period),
{
    assert(lia_scale_tree_agrees(source[source.len() as int-1].0,values[values.len() as int-1],
        source[source.len() as int-1].1,lcm,period));
    assert forall|k:int| 0 <= k < values.drop_last().len()
        implies #[trigger] lia_scale_tree_agrees(source.drop_last()[k].0,values.drop_last()[k],source.drop_last()[k].1,lcm,period) by {
        assert(lia_scale_tree_agrees(source[k].0,values[k],source[k].1,lcm,period));
    }
}

spec fn lia_scale_visit_linear(step:LiaSubstituteStep) -> bool {
    match step {
        LiaSubstituteStep::Visit(f,d) => lia_formula_target_linear(*f,d),
        _ => true,
    }
}

spec fn lia_scale_pending_linear(work:Seq<LiaSubstituteStep>) -> bool {
    forall|j:int| 0 <= j < work.len() ==> #[trigger] lia_scale_visit_linear(work[j])
}

proof fn lemma_lia_scale_pending_push(work:Seq<LiaSubstituteStep>,item:LiaSubstituteStep)
    requires lia_scale_pending_linear(work), lia_scale_visit_linear(item),
    ensures lia_scale_pending_linear(work.push(item)),
{
}

#[verifier::spinoff_prover]
fn scale_formula(source:&IntFormula,lcm:usize)
    -> (out: Result<(IntFormula,usize),LiaPhillyRqcError>)
    requires period_within_budget_spec(lcm),
    ensures out.is_ok() ==> lia_scale_tree_agrees(*source,out.unwrap().0,0,lcm,out.unwrap().1)
        && period_within_budget_spec(out.unwrap().1) && out.unwrap().1 as int % lcm as int == 0,
        match out {
            Err(error) => error != LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain
                && (error == LiaPhillyRqcError::NonLinearExZTarget ==> !lia_formula_target_linear(*source,0)),
            _ => true,
        },

{
    let mut work: Vec<LiaSubstituteStep> = Vec::new();
    let mut values: Vec<IntFormula> = Vec::new();
    let mut period = lcm;
    proof { lemma_mod_self_0(lcm as int); }
    let ghost linear = lia_formula_target_linear(*source,0);
    let ghost mut sources: Seq<(IntFormula,usize)> = Seq::empty();
    proof {
        lemma_lia_substitute_push(work@,sources,LiaSubstituteStep::Visit(source,0));
        if linear { lemma_lia_scale_pending_push(work@,LiaSubstituteStep::Visit(source,0)); }
        assert(sources.push((*source,0usize)) =~= seq![(*source,0usize)]);
    }
    work.push(LiaSubstituteStep::Visit(source,0));
    while work.len() > 0
        invariant
            lia_scale_values_match(values@,sources,lcm,period),
            linear == lia_formula_target_linear(*source,0),
            linear ==> lia_scale_pending_linear(work@),
            period_within_budget_spec(lcm), period_within_budget_spec(period), period as int % lcm as int == 0,
            lia_substitute_finish(work@,sources) == Some(seq![(*source,0usize)]),
            lia_substitute_valid_frames(work@),
        decreases lia_substitute_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_vals = values@;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_substitute_push(rest,sources,step);
            if linear {
                assert(lia_scale_visit_linear(prior_work[prior_work.len() as int-1]));
                assert(lia_scale_visit_linear(step));
                assert forall|j:int| 0 <= j < rest.len() implies #[trigger] lia_scale_visit_linear(rest[j]) by {
                    assert(rest[j] == prior_work[j]);
                }
            }
            assert forall|k: int| 0 <= k < rest.len() implies match #[trigger] rest[k] {
                LiaSubstituteStep::Visit(_,_) => true,
                LiaSubstituteStep::Unary(p,d,c,cd) => lia_substitute_unary_source(*p,*c,d,cd),
                LiaSubstituteStep::Binary(p,d,l,r) => lia_binary_source(*p,*l,*r),
            } by { assert(rest[k] == prior_work[k]); }
        }
        let (_f,_depth,compiled) = match step {
            LiaSubstituteStep::Visit(node,depth) => {
                match node {
                    IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        let (out,next) = match lia_scale_leaf(node,depth,lcm,period) {
                            Ok(pair) => pair,
                            Err(error) => {
                                assert(error == LiaPhillyRqcError::NonLinearExZTarget ==> !linear);
                                return Err(error);
                            },
                        };
                        proof {
                            lemma_lia_scale_values_extend(values@,sources,lcm,period,next);
                            lemma_lia_period_divides_trans(lcm as int,period as int,next as int);
                        }
                        period = next;
                        (node,depth,Ok(out))
                    },
                    IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
                    | IntFormula::Eventually(_,p) | IntFormula::ExAdom(p) | IntFormula::ExZ(p) => {
                        let child_depth = if matches!(node, IntFormula::ExAdom(_) | IntFormula::ExZ(_)) {
                            match add_index(depth,1) { Ok(d) => d, Err(error) => return Err(error) }
                        } else { depth };
                        let build = LiaSubstituteStep::Unary(node,depth,&**p,child_depth);
                        let child = LiaSubstituteStep::Visit(&**p,child_depth);
                        proof {
                            lemma_lia_substitute_push(rest,sources.push((**p,child_depth)),build);
                            lemma_lia_substitute_push(rest.push(build),sources,child);
                            assert(sources.push((**p,child_depth)).drop_last() =~= sources);
                            assert(lia_substitute_unary_source(*node,**p,depth,child_depth));
                            if linear {
                                assert(lia_formula_target_linear(*node,depth));
                                assert(lia_formula_target_linear(**p,child_depth));
                                lemma_lia_scale_pending_push(rest,build);
                                lemma_lia_scale_pending_push(rest.push(build),child);
                            }
                        }
                        work.push(build);
                        work.push(child);
                        continue;
                    },
                    IntFormula::Conj(p,q) | IntFormula::Disj(p,q)
                    | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
                        let build = LiaSubstituteStep::Binary(node,depth,&**p,&**q);
                        let left = LiaSubstituteStep::Visit(&**p,depth);
                        let right = LiaSubstituteStep::Visit(&**q,depth);
                        proof {
                            let j = rest.push(build);
                            let r = j.push(right);
                            lemma_lia_substitute_push(rest,sources.push((**p,depth)).push((**q,depth)),build);
                            lemma_lia_substitute_push(j,sources.push((**p,depth)),right);
                            lemma_lia_substitute_push(r,sources,left);
                            assert(sources.push((**p,depth)).push((**q,depth)).drop_last() =~= sources.push((**p,depth)));
                            assert(sources.push((**p,depth)).drop_last() =~= sources);
                            assert(sources.push((**p,depth)).push((**q,depth))[sources.len() as int] == (**p,depth));
                            assert(lia_binary_source(*node,**p,**q));
                            if linear {
                                assert(lia_formula_target_linear(*node,depth));
                                assert(lia_formula_target_linear(**p,depth) && lia_formula_target_linear(**q,depth));
                                lemma_lia_scale_pending_push(rest,build);
                                lemma_lia_scale_pending_push(j,right);
                                lemma_lia_scale_pending_push(r,left);
                            }
                        }
                        work.push(build);
                        work.push(right);
                        work.push(left);
                        continue;
                    },
                }
            },
            LiaSubstituteStep::Unary(node,depth,_child,_cd) => {
                let q = values.pop().unwrap();
                proof {
                    lemma_lia_scale_values_pop(prior_vals,sources,lcm,period);
                    assert(sources.last() == (*_child,_cd));
                    sources = sources.drop_last();
                    assert(lia_scale_tree_children(*node,Children::Unary(q),depth,lcm,period));
                }
                (node,depth,lia_scale_join(node,Children::Unary(q),depth,lcm,period))
            },
            LiaSubstituteStep::Binary(node,depth,_left,_right) => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                proof {
                    lemma_lia_scale_values_pop(prior_vals,sources,lcm,period);
                    lemma_lia_scale_values_pop(prior_vals.drop_last(),sources.drop_last(),lcm,period);
                    assert(sources.last() == (*_right,depth) && sources[sources.len() as int-2] == (*_left,depth));
                    sources = sources.drop_last().drop_last();
                    assert(lia_scale_tree_children(*node,Children::Binary(a,b),depth,lcm,period));
                }
                (node,depth,lia_scale_join(node,Children::Binary(a,b),depth,lcm,period))
            },
        };
        let res = match compiled {
            Ok(q) => q,
            Err(error) => return Err(error),
        };
        proof {
            lemma_lia_scale_values_push(values@,sources,res,(*_f,_depth),lcm,period);
            sources = sources.push((*_f,_depth));
        }
        values.push(res);
    }
    assert(work@.len() == 0);
    assert(sources == seq![(*source,0usize)]);
    assert(sources[0] == (*source,0usize));
    assert(values@.len() == 1);
    assert(lia_scale_tree_agrees(sources[0].0,values@[0],sources[0].1,lcm,period));
    Ok((values.pop().unwrap(),period))
}

spec fn lia_collapse_eval_inputs(sep_tp: bool, t: IntIndexedTrace, i: int) -> bool {
    t.wf_spec() && 0 <= i < t.ts_spec().len()
        && (sep_tp ==> int_times_in_data_domain_spec(t))
}

spec fn lia_collapse_source_valid(sep_tp: bool, f: IntFormula, mask: Seq<bool>) -> bool {
    int_formula_moduli_valid_spec(f)
        && linear_in_ex_z_view(int_formula_binder_view(f), mask)
        && (!sep_tp ==> no_bound_ex_z_tp_view(int_formula_binder_view(f), mask))
}

spec fn lia_elimination_valid(sep_tp: bool, body: IntFormula, outer: Seq<bool>) -> bool {
    is_no_ex_z_spec(body) && lia_collapse_source_valid(sep_tp, body, seq![true] + outer)
}

spec fn lia_collapse_semantics(sep_tp: bool, source: IntFormula, output: IntFormula) -> bool {
    forall|t: IntIndexedTrace, i: int, env: Seq<int>|
        lia_collapse_eval_inputs(sep_tp, t, i)
            ==> #[trigger] presburger_eval_formula(output, t, i, 0, t.ts_spec().len() as int, env)
                == presburger_eval_formula(source, t, i, 0, t.ts_spec().len() as int, env)
}

spec fn lia_collapse_value_ok(sep_tp: bool, source: IntFormula, output: IntFormula, mask: Seq<bool>) -> bool {
    is_no_ex_z_spec(output)
        && lia_collapse_source_valid(sep_tp, output, mask)
        && (forall|d: nat| #[trigger] presburger_formula_env_len(d, output) <= presburger_formula_env_len(d, source))
        && lia_collapse_semantics(sep_tp, source, output)
}

spec fn lia_elimination_result(
    sep_tp: bool, body: IntFormula, output: IntFormula, outer: Seq<bool>,
) -> bool {
    lia_collapse_value_ok(sep_tp, IntFormula::ExZ(Box::new(body)), output, outer)
}

spec fn lia_elimination_return_ok(
    sep_tp: bool, body: IntFormula, res: Result<IntFormula, LiaPhillyRqcError>, outer: Seq<bool>,
) -> bool {
    match res {
        Ok(output) => lia_elimination_result(sep_tp, body, output, outer),
        Err(e) => e != LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain
            && e != LiaPhillyRqcError::NonLinearExZTarget,
    }
}

spec fn lia_collapse_child_mask(node: IntFormula, mask: Seq<bool>) -> Seq<bool> {
    match node {
        IntFormula::ExAdom(_) => seq![false] + mask,
        IntFormula::ExZ(_) => seq![true] + mask,
        _ => mask,
    }
}

proof fn lemma_lia_collapse_leaf(
    sep_tp: bool, f: IntFormula, mask: Seq<bool>,
)
    requires
        match f { IntFormula::Rel { .. } | IntFormula::Tp(_) | IntFormula::Atom(_) => true, _ => false },
        lia_collapse_source_valid(sep_tp, f, mask),
    ensures lia_collapse_value_ok(sep_tp, f, f, mask),
{
    match f { IntFormula::Atom(a) => { match a { IntArithAtom::Cmp { .. } | IntArithAtom::Congr { .. } => {} } }, _ => {} }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_collapse_rebuild_unary(
    sep_tp: bool, node: IntFormula, p: IntFormula, q: IntFormula, out: IntFormula, mask: Seq<bool>,
)
    requires
        match node {
            IntFormula::Neg(x) | IntFormula::ExAdom(x) | IntFormula::Prev(_, x) | IntFormula::Next(_, x)
                | IntFormula::Once(_, x) | IntFormula::Eventually(_, x) => *x == p,
            _ => false,
        },
        lia_rebuild_spec(node, Children::Unary(q)) == Some(out),
        lia_collapse_value_ok(sep_tp, p, q, lia_collapse_child_mask(node, mask)),
    ensures lia_collapse_value_ok(sep_tp, node, out, mask),
{
    assert forall|d: nat| #[trigger] presburger_formula_env_len(d, out)
        <= presburger_formula_env_len(d, node) by {
        let k = if node is ExAdom { d + 1 } else { d };
        assert(presburger_formula_env_len(k, q) <= presburger_formula_env_len(k, p));
        match node {
            IntFormula::Neg(_) | IntFormula::ExAdom(_) | IntFormula::Prev(_, _) | IntFormula::Next(_, _)
                | IntFormula::Once(_, _) | IntFormula::Eventually(_, _) => {},
            _ => {},
        }
    }
    assert forall|t: IntIndexedTrace, i: int, env: Seq<int>|
        lia_collapse_eval_inputs(sep_tp, t, i) implies
            #[trigger] presburger_eval_formula(out, t, i, 0, t.ts_spec().len() as int, env)
                == presburger_eval_formula(node, t, i, 0, t.ts_spec().len() as int, env) by {
        let lo = 0int;
        let hi = t.ts_spec().len() as int;
        match node {
            IntFormula::Neg(_) => {
                assert(presburger_eval_formula(q, t, i, lo, hi, env) == presburger_eval_formula(p, t, i, lo, hi, env));
            },
            IntFormula::Prev(_, _) => {
                if lo < i {
                    assert(presburger_eval_formula(q, t, i - 1, lo, hi, env) == presburger_eval_formula(p, t, i - 1, lo, hi, env));
                }
            },
            IntFormula::Next(_, _) => {
                if i + 1 < hi {
                    assert(presburger_eval_formula(q, t, i + 1, lo, hi, env) == presburger_eval_formula(p, t, i + 1, lo, hi, env));
                }
            },
            IntFormula::Once(_, _) | IntFormula::Eventually(_, _) => {
                assert forall|j: int| #[trigger] presburger_int_range(j, lo, hi) implies
                    presburger_eval_formula(q, t, j, lo, hi, env) == presburger_eval_formula(p, t, j, lo, hi, env) by {}
            },
            IntFormula::ExAdom(_) => {
                assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
                    presburger_eval_formula(q, t, i, lo, hi, seq![a] + env)
                        == presburger_eval_formula(p, t, i, lo, hi, seq![a] + env) by {}
            },
            _ => {},
        }
    }
    match node {
        IntFormula::Neg(_) | IntFormula::ExAdom(_) | IntFormula::Prev(_, _) | IntFormula::Next(_, _)
            | IntFormula::Once(_, _) | IntFormula::Eventually(_, _) => {},
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_collapse_rebuild_binary(
    sep_tp: bool, node: IntFormula, p: IntFormula, q: IntFormula,
    a: IntFormula, b: IntFormula, out: IntFormula, mask: Seq<bool>,
)
    requires
        match node {
            IntFormula::Conj(x, y) | IntFormula::Disj(x, y)
                | IntFormula::Since(_, x, y) | IntFormula::Until(_, x, y) => *x == p && *y == q,
            _ => false,
        },
        lia_rebuild_spec(node, Children::Binary(a, b)) == Some(out),
        lia_collapse_value_ok(sep_tp, p, a, mask),
        lia_collapse_value_ok(sep_tp, q, b, mask),
    ensures lia_collapse_value_ok(sep_tp, node, out, mask),
{
    assert forall|d: nat| #[trigger] presburger_formula_env_len(d, out)
        <= presburger_formula_env_len(d, node) by {
        assert(presburger_formula_env_len(d, a) <= presburger_formula_env_len(d, p));
        assert(presburger_formula_env_len(d, b) <= presburger_formula_env_len(d, q));
        match node {
            IntFormula::Conj(_, _) | IntFormula::Disj(_, _) | IntFormula::Since(_, _, _) | IntFormula::Until(_, _, _) => {},
            _ => {},
        }
    }
    assert forall|t: IntIndexedTrace, i: int, env: Seq<int>|
        lia_collapse_eval_inputs(sep_tp, t, i) implies
            #[trigger] presburger_eval_formula(out, t, i, 0, t.ts_spec().len() as int, env)
                == presburger_eval_formula(node, t, i, 0, t.ts_spec().len() as int, env) by {
        let lo = 0int;
        let hi = t.ts_spec().len() as int;
        match node {
            IntFormula::Conj(_, _) | IntFormula::Disj(_, _) => {
                assert(presburger_eval_formula(a, t, i, lo, hi, env) == presburger_eval_formula(p, t, i, lo, hi, env));
                assert(presburger_eval_formula(b, t, i, lo, hi, env) == presburger_eval_formula(q, t, i, lo, hi, env));
            },
            IntFormula::Since(_, _, _) | IntFormula::Until(_, _, _) => {
                assert forall|j: int| #[trigger] presburger_int_range(j, lo, hi) implies
                    presburger_eval_formula(a, t, j, lo, hi, env) == presburger_eval_formula(p, t, j, lo, hi, env) by {}
                assert forall|j: int| #[trigger] presburger_int_range(j, lo, hi) implies
                    presburger_eval_formula(b, t, j, lo, hi, env) == presburger_eval_formula(q, t, j, lo, hi, env) by {}
            },
            _ => {},
        }
    }
    match node {
        IntFormula::Conj(_, _) | IntFormula::Disj(_, _) | IntFormula::Since(_, _, _) | IntFormula::Until(_, _, _) => {},
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_collapse_integer_binder(
    sep_tp: bool, node: IntFormula, p: IntFormula, child: IntFormula, out: IntFormula, mask: Seq<bool>,
)
    requires
        node == IntFormula::ExZ(Box::new(p)),
        lia_collapse_value_ok(sep_tp, p, child, seq![true] + mask),
        lia_elimination_result(sep_tp, child, out, mask),
    ensures lia_collapse_value_ok(sep_tp, node, out, mask),
{
    let inner = IntFormula::ExZ(Box::new(child));
    assert forall|d: nat| #[trigger] presburger_formula_env_len(d, out)
        <= presburger_formula_env_len(d, node) by {
        assert(presburger_formula_env_len(d, out) <= presburger_formula_env_len(d, inner));
        assert(presburger_formula_env_len(d + 1, child) <= presburger_formula_env_len(d + 1, p));
    }
    assert forall|t: IntIndexedTrace, i: int, env: Seq<int>|
        lia_collapse_eval_inputs(sep_tp, t, i) implies
            #[trigger] presburger_eval_formula(out, t, i, 0, t.ts_spec().len() as int, env)
                == presburger_eval_formula(node, t, i, 0, t.ts_spec().len() as int, env) by {
        let lo = 0int;
        let hi = t.ts_spec().len() as int;
        assert(presburger_eval_formula(out, t, i, lo, hi, env)
            == presburger_eval_formula(inner, t, i, lo, hi, env));
        assert forall|a: int| #![trigger Seq::<int>::empty().push(a)]
            presburger_eval_formula(child, t, i, lo, hi, seq![a] + env)
                == presburger_eval_formula(p, t, i, lo, hi, seq![a] + env) by {}
    }
}



#[derive(Clone, Copy)]
enum LiaCollapseAction {
    Visit,
    Unary,
    Binary,
}

struct LiaCollapseStep<'a> {
    action: LiaCollapseAction,
    source: &'a IntFormula,
    depth: usize,
    _mask: Ghost<Seq<bool>>,
}

#[cfg(verus_keep_ghost)]
type LiaCollapseShape = (IntFormula, Seq<bool>);

spec fn lia_collapse_dec_shape(node: IntFormula, mask: Seq<bool>) -> Children<LiaCollapseShape> {
    match node {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => Children::Leaf,
        IntFormula::ExAdom(p) | IntFormula::ExZ(p) | IntFormula::Neg(p) | IntFormula::Prev(_, p)
            | IntFormula::Once(_, p) | IntFormula::Next(_, p) | IntFormula::Eventually(_, p) =>
            Children::Unary((*p, lia_collapse_child_mask(node, mask))),
        IntFormula::Conj(p, q) | IntFormula::Disj(p, q) | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) =>
            Children::Binary((*p, mask), (*q, mask)),
    }
}

spec fn lia_collapse_step_shapes(
    step: LiaCollapseStep<'_>, vals: Seq<LiaCollapseShape>,
) -> Option<Seq<LiaCollapseShape>> {
    let source = (*step.source, step._mask@);
    let kind = lia_collapse_dec_shape(source.0, source.1);
    match step.action {
        LiaCollapseAction::Visit => Some(vals.push(source)),
        LiaCollapseAction::Unary => match kind {
            Children::Unary(child) if vals.len() > 0 && vals.last() == child
                => Some(vals.drop_last().push(source)),
            _ => None,
        },
        LiaCollapseAction::Binary => match kind {
            Children::Binary(left, right) if vals.len() >= 2 && vals.last() == right
                && vals[vals.len() as int - 2] == left
                => Some(vals.drop_last().drop_last().push(source)),
            _ => None,
        },
    }
}

spec fn lia_collapse_finish_shapes(
    work: Seq<LiaCollapseStep<'_>>, vals: Seq<LiaCollapseShape>,
) -> Option<Seq<LiaCollapseShape>>
    decreases work.len(),
{
    if work.len() == 0 { Some(vals) }
    else {
        match lia_collapse_step_shapes(work.last(), vals) {
            Some(more) => lia_collapse_finish_shapes(work.drop_last(), more),
            None => None,
        }
    }
}

spec fn lia_collapse_stack_ready(sep_tp: bool, work: Seq<LiaCollapseStep<'_>>) -> bool {
    forall|j: int| 0 <= j < work.len() ==> {
        let step = #[trigger] work[j];
        step.depth as nat == step._mask@.len()
            && lia_collapse_source_valid(sep_tp, *step.source, step._mask@)
    }
}

spec fn lia_collapse_stack_values(sep_tp: bool, vals: Seq<IntFormula>, shapes: Seq<LiaCollapseShape>) -> bool {
    vals.len() == shapes.len()
        && forall|j: int| 0 <= j < vals.len() ==>
            lia_collapse_value_ok(sep_tp, (#[trigger] shapes[j]).0, #[trigger] vals[j], shapes[j].1)
}

spec fn lia_collapse_cost(work: Seq<LiaCollapseStep<'_>>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else {
        lia_collapse_cost(work.drop_last()) + match work.last().action {
            LiaCollapseAction::Visit => 2 * lia_no_ex_z_formula_size(*work.last().source),
            _ => 1,
        }
    }
}

proof fn lemma_lia_collapse_step_push(
    sep_tp: bool, work: Seq<LiaCollapseStep<'_>>, vals: Seq<LiaCollapseShape>, step: LiaCollapseStep<'_>,
)
    ensures
        lia_collapse_finish_shapes(work.push(step), vals)
            == match lia_collapse_step_shapes(step, vals) {
                Some(more) => lia_collapse_finish_shapes(work, more),
                None => None,
            },
        lia_collapse_stack_ready(sep_tp, work.push(step)) == (
            lia_collapse_stack_ready(sep_tp, work)
                && step.depth as nat == step._mask@.len()
                && lia_collapse_source_valid(sep_tp, *step.source, step._mask@)
        ),
        lia_collapse_cost(work.push(step)) == lia_collapse_cost(work) + match step.action {
            LiaCollapseAction::Visit => 2 * lia_no_ex_z_formula_size(*step.source),
            _ => 1,
        },
{
    assert(work.push(step).drop_last() =~= work);
    if lia_collapse_stack_ready(sep_tp, work.push(step)) {
        assert(work.push(step)[work.len() as int] == step);
        assert forall|j: int| 0 <= j < work.len() implies {
            let frame = #[trigger] work[j];
            frame.depth as nat == frame._mask@.len()
                && lia_collapse_source_valid(sep_tp, *frame.source, frame._mask@)
        } by {
            assert(work[j] == work.push(step)[j]);
        }
    }
}

proof fn lemma_lia_collapse_value_push(
    sep_tp: bool, vals: Seq<IntFormula>, shapes: Seq<LiaCollapseShape>, val: IntFormula, shape: LiaCollapseShape,
)
    ensures lia_collapse_stack_values(sep_tp, vals.push(val), shapes.push(shape)) ==
        (lia_collapse_stack_values(sep_tp, vals, shapes) && lia_collapse_value_ok(sep_tp, shape.0, val, shape.1)),
{
    if lia_collapse_stack_values(sep_tp, vals.push(val), shapes.push(shape)) {
        assert(vals.push(val)[vals.len() as int] == val);
        assert(shapes.push(shape)[shapes.len() as int] == shape);
        assert forall|i: int| 0 <= i < vals.len() implies
            lia_collapse_value_ok(sep_tp, (#[trigger] shapes[i]).0, #[trigger] vals[i], shapes[i].1) by {
            assert(vals.push(val)[i] == vals[i]);
            assert(shapes.push(shape)[i] == shapes[i]);
        }
    }
}

proof fn lemma_lia_collapse_source_decompose(sep_tp: bool, f: IntFormula, mask: Seq<bool>)
    requires lia_collapse_source_valid(sep_tp, f, mask),
    ensures match lia_collapse_dec_shape(f, mask) {
        Children::Leaf => true,
        Children::Unary(x) => lia_collapse_source_valid(sep_tp, x.0, x.1),
        Children::Binary(x, y) => lia_collapse_source_valid(sep_tp, x.0, x.1)
            && lia_collapse_source_valid(sep_tp, y.0, y.1),
    },
{
    match f {
        IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {},
        IntFormula::ExAdom(_) | IntFormula::ExZ(_) | IntFormula::Neg(_) | IntFormula::Prev(_, _)
            | IntFormula::Once(_, _) | IntFormula::Next(_, _) | IntFormula::Eventually(_, _) => {},
        IntFormula::Conj(_, _) | IntFormula::Disj(_, _) | IntFormula::Since(_, _, _) | IntFormula::Until(_, _, _) => {},
    }
}

proof fn lemma_lia_collapse_step_visit(
    sep_tp: bool, base: Seq<LiaCollapseStep<'_>>, vals: Seq<LiaCollapseShape>,
    enter: LiaCollapseStep<'_>, build: LiaCollapseStep<'_>, left: LiaCollapseStep<'_>,
    right: Option<LiaCollapseStep<'_>>,
)
    requires
        enter.action is Visit,
        build.source == enter.source, build._mask == enter._mask, build.depth == enter.depth,
        left.action is Visit,
        match right {
            None => build.action is Unary
                && lia_collapse_dec_shape(*enter.source, enter._mask@)
                    == Children::Unary((*left.source, left._mask@)),
            Some(r) => build.action is Binary && r.action is Visit
                && lia_collapse_dec_shape(*enter.source, enter._mask@)
                    == Children::Binary((*left.source, left._mask@), (*r.source, r._mask@)),
        },
    ensures
        lia_collapse_finish_shapes(base.push(enter), vals) == lia_collapse_finish_shapes(
            if let Some(r) = right { base.push(build).push(r).push(left) }
            else { base.push(build).push(left) }, vals),
        lia_collapse_cost(if let Some(r) = right { base.push(build).push(r).push(left) }
            else { base.push(build).push(left) }) < lia_collapse_cost(base.push(enter)),
{
    let l = (*left.source, left._mask@);
    lemma_lia_collapse_step_push(sep_tp, base, vals, enter);
    match right {
        None => {
            lemma_lia_collapse_step_push(sep_tp, base, vals.push(l), build);
            lemma_lia_collapse_step_push(sep_tp, base.push(build), vals, left);
            assert(vals.push(l).drop_last() =~= vals);
            assert(lia_no_ex_z_formula_size(*enter.source) == 1 + lia_no_ex_z_formula_size(*left.source));
        },
        Some(r) => {
            let y = (*r.source, r._mask@);
            lemma_lia_collapse_step_push(sep_tp, base, vals.push(l).push(y), build);
            lemma_lia_collapse_step_push(sep_tp, base.push(build), vals.push(l), r);
            lemma_lia_collapse_step_push(sep_tp, base.push(build).push(r), vals, left);
            assert(vals.push(l).push(y).drop_last() =~= vals.push(l));
            assert(vals.push(l).drop_last() =~= vals);
            assert(vals.push(l).push(y)[vals.len() as int] == l);
            assert(lia_no_ex_z_formula_size(*enter.source) ==
                1 + lia_no_ex_z_formula_size(*left.source) + lia_no_ex_z_formula_size(*r.source));
        },
    }
}

fn lia_collapse_clone_leaf(_sep_tp: bool, node: &IntFormula, Ghost(mask): Ghost<Seq<bool>>) -> (out: IntFormula)
    requires node is Atom || node is Rel || node is Tp, lia_collapse_source_valid(_sep_tp, *node, mask),
    ensures lia_collapse_value_ok(_sep_tp, *node, out, mask),
{
    let out = match node {
        IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }) => IntFormula::Atom(IntArithAtom::Cmp {
            op: *op, lhs: crate::lia_compiler::clone_int_poly(lhs), rhs: crate::lia_compiler::clone_int_poly(rhs),
        }),
        IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem }) => IntFormula::Atom(IntArithAtom::Congr {
            expr: crate::lia_compiler::clone_int_poly(expr), modulus: *modulus, rem: rem.clone_int(),
        }),
        IntFormula::Rel { rel, args } => {
            let r = rel.clone();
            let a = args.clone();
            assert(r == *rel && a@ =~= args@);
            IntFormula::Rel { rel: r, args: a }
        },
        IntFormula::Tp(v) => IntFormula::Tp(*v),
        _ => unreachable!(),
    };
    proof {
        match node {
            IntFormula::Rel { .. } => {
                assert forall|t: IntIndexedTrace, i: int, env: Seq<int>|
                    lia_collapse_eval_inputs(_sep_tp, t, i) implies
                        #[trigger] presburger_eval_formula(out, t, i, 0, t.ts_spec().len() as int, env)
                            == presburger_eval_formula(*node, t, i, 0, t.ts_spec().len() as int, env) by {}
                assert forall|d: nat| #[trigger] presburger_formula_env_len(d, out)
                    <= presburger_formula_env_len(d, *node) by {}
            },
            _ => {
                assert(out == *node);
                lemma_lia_collapse_leaf(_sep_tp, *node, mask);
            },
        }
    }
    out
}

#[verifier::spinoff_prover]
fn lia_collapse_postorder(
    sep_tp: bool, f: &IntFormula,
) -> (res: Result<IntFormula, LiaPhillyRqcError>)
    requires
        lia_collapse_source_valid(sep_tp, *f, Seq::empty()),
    ensures
        match res {
            Ok(out) => lia_collapse_value_ok(sep_tp, *f, out, Seq::empty()),
            Err(e) => e != LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain
                && e != LiaPhillyRqcError::NonLinearExZTarget,
        },
{
    let ghost root = (*f, Seq::<bool>::empty());
    let mut work = Vec::new();
    let mut values = Vec::new();
    let ghost mut shapes: Seq<LiaCollapseShape> = Seq::empty();
    let enter = LiaCollapseStep { action: LiaCollapseAction::Visit, source: f, depth: 0, _mask: Ghost(Seq::empty()) };
    proof {
        lemma_lia_collapse_step_push(sep_tp, work@, shapes, enter);
        assert(shapes.push(root) =~= seq![root]);
    }
    work.push(enter);
    while work.len() > 0
        invariant
            lia_collapse_finish_shapes(work@, shapes) == Some(seq![root]),
            lia_collapse_stack_ready(sep_tp, work@),
            lia_collapse_stack_values(sep_tp, values@, shapes),
        decreases lia_collapse_cost(work@),
    {
        let ghost prior_work = work@;
        let ghost prior_vals = values@;
        let ghost prior_shapes = shapes;
        let step = work.pop().unwrap();
        let ghost rest = work@;
        let node = step.source;
        let depth = step.depth;
        let ghost mask = step._mask@;
        let ghost shape = (*node, mask);
        proof {
            assert(prior_work =~= rest.push(step));
            lemma_lia_collapse_step_push(sep_tp, rest, shapes, step);
        }
        let out = match step.action {
            LiaCollapseAction::Visit => {
                match node {
                    IntFormula::Atom(_) | IntFormula::Rel { .. } | IntFormula::Tp(_) => {
                        lia_collapse_clone_leaf(sep_tp, node, Ghost(mask))
                    },
                    IntFormula::ExAdom(p) | IntFormula::ExZ(p) | IntFormula::Neg(p)
                        | IntFormula::Prev(_, p) | IntFormula::Next(_, p)
                        | IntFormula::Once(_, p) | IntFormula::Eventually(_, p) => {
                        let ghost submask = lia_collapse_child_mask(*node, mask);
                        let subdepth = if matches!(node, IntFormula::ExAdom(_) | IntFormula::ExZ(_)) { add_index(depth, 1)? } else { depth };
                        let build = LiaCollapseStep { action: LiaCollapseAction::Unary, source: node, depth, _mask: Ghost(mask) };
                        let child = LiaCollapseStep { action: LiaCollapseAction::Visit, source: &**p, depth: subdepth, _mask: Ghost(submask) };
                        proof {
                            lemma_lia_collapse_source_decompose(sep_tp, *node, mask);
                            lemma_lia_collapse_step_visit(sep_tp, rest, shapes, step, build, child, None);
                            lemma_lia_collapse_step_push(sep_tp, rest, shapes, build);
                            lemma_lia_collapse_step_push(sep_tp, rest.push(build), shapes, child);
                        }
                        work.push(build);
                        work.push(child);
                        continue;
                    },
                    IntFormula::Conj(p, q) | IntFormula::Disj(p, q) | IntFormula::Since(_, p, q) | IntFormula::Until(_, p, q) => {
                        let build = LiaCollapseStep { action: LiaCollapseAction::Binary, source: node, depth, _mask: Ghost(mask) };
                        let left = LiaCollapseStep { action: LiaCollapseAction::Visit, source: &**p, depth, _mask: Ghost(mask) };
                        let right = LiaCollapseStep { action: LiaCollapseAction::Visit, source: &**q, depth, _mask: Ghost(mask) };
                        proof {
                            lemma_lia_collapse_source_decompose(sep_tp, *node, mask);
                            lemma_lia_collapse_step_visit(sep_tp, rest, shapes, step, build, left, Some(right));
                            lemma_lia_collapse_step_push(sep_tp, rest, shapes, build);
                            lemma_lia_collapse_step_push(sep_tp, rest.push(build), shapes, right);
                            lemma_lia_collapse_step_push(sep_tp, rest.push(build).push(right), shapes, left);
                        }
                        work.push(build);
                        work.push(right);
                        work.push(left);
                        continue;
                    },
                }
            },
            LiaCollapseAction::Unary => {
                let body = values.pop().unwrap();
                let ghost p = shapes.last().0;
                let ghost submask = lia_collapse_child_mask(*node, mask);
                proof {
                    assert(lia_collapse_value_ok(sep_tp, p, body, submask));
                    lemma_lia_collapse_value_push(sep_tp, values@, shapes.drop_last(), body, shapes.last());
                    assert(values@.push(body) =~= prior_vals);
                    assert(shapes.drop_last().push(shapes.last()) =~= prior_shapes);
                    shapes = shapes.drop_last();
                }
                if let IntFormula::ExZ(_child) = node {
                    assert(**_child == p);
                    assert(lia_elimination_valid(sep_tp, body, mask));
                    let ret = eliminate_ex_z(sep_tp,&body, Ghost(mask));
                    proof {
                        assert(lia_elimination_return_ok(sep_tp, body, ret, mask));
                    }
                    let out = ret?;
                    proof { lemma_lia_collapse_integer_binder(sep_tp, *node, p, body, out, mask); }
                    out
                } else {
                    let child = Children::Unary(body);
                    let out = lia_rebuild_nonleaf(node, child)?;
                    proof { lemma_lia_collapse_rebuild_unary(sep_tp, *node, p, body, out, mask); }
                    out
                }
            },
            LiaCollapseAction::Binary => {
                let right = values.pop().unwrap();
                let left = values.pop().unwrap();
                let ghost p = shapes[shapes.len() as int - 2].0;
                let ghost q = shapes.last().0;
                proof {
                    let left_shape = shapes[shapes.len() as int - 2];
                    let right_shape = shapes.last();
                    let before_left = shapes.drop_last().drop_last();
                    let mid = values@.push(left);
                    assert(lia_collapse_value_ok(sep_tp, p, left, mask));
                    assert(lia_collapse_value_ok(sep_tp, q, right, mask));
                    assert(mid.push(right) =~= prior_vals);
                    assert(before_left.push(left_shape) =~= shapes.drop_last());
                    assert(shapes.drop_last().push(right_shape) =~= prior_shapes);
                    lemma_lia_collapse_value_push(sep_tp, mid, shapes.drop_last(), right, right_shape);
                    lemma_lia_collapse_value_push(sep_tp, values@, before_left, left, left_shape);
                    shapes = before_left;
                }
                let out = lia_rebuild_nonleaf(node, Children::Binary(left, right))?;
                proof { lemma_lia_collapse_rebuild_binary(sep_tp, *node, p, q, left, right, out, mask); }
                out
            },
        };
        proof {
            assert(lia_collapse_stack_values(sep_tp, values@, shapes));
            assert(lia_collapse_value_ok(sep_tp, *node, out, mask));
            lemma_lia_collapse_value_push(sep_tp, values@, shapes, out, shape);
            shapes = shapes.push(shape);
        }
        values.push(out);
    }
    assert(values@.len() == 1 && shapes[0] == root);
    Ok(values.pop().unwrap())
}

spec fn lia_scale_integral_guard(f:IntFormula,lcm:usize) -> bool {
    match f {
        IntFormula::Atom(IntArithAtom::Congr {expr,modulus,rem}) =>
            expr == IntPoly::Var(0) && modulus == lcm && rem.view_int() == 0,
        _ => false,
    }
}

proof fn lemma_lia_integral_guard_unit(f:IntFormula,lcm:usize,period:usize)
    requires lia_scale_integral_guard(f,lcm), lcm > 0, period as int % lcm as int == 0,
    ensures lia_unit_formula_ready(f,0,period as int), lia_formula_template_sources(f,0).len() == 0,
{
}

proof fn lemma_lia_integral_guard_point(f:IntFormula,lcm:usize,t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>,x:int)
    requires lia_scale_integral_guard(f,lcm), lcm > 0,
    ensures presburger_eval_formula(f,t,i,lo,hi,seq![x]+env) == (x % lcm as int == 0),
{
    let e = seq![x]+env;
    assert(e[0] == x);
    assert(presburger_env_at(e,0) == x);
    assert(presburger_eval_poly(IntPoly::Var(0),e) == x);
    vstd::arithmetic::div_mod::lemma_mod_bound(0,lcm as int);
    lemma_fundamental_div_mod_converse_mod(0,lcm as int,0,0);
}

proof fn lemma_lia_scaled_point(source:IntFormula,scaled:IntFormula,lcm:usize,period:usize,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>,x:int)
    requires lia_scale_semantic_admission(source,0,lcm), lia_scale_tree_agrees(source,scaled,0,lcm,period),
    ensures presburger_eval_formula(scaled,t,i,lo,hi,seq![lcm as int*x]+env) ==
        presburger_eval_formula(source,t,i,lo,hi,seq![x]+env),
{
    let e = seq![x]+env;
    assert(e[0] == x && e.len() > 0);
    assert(presburger_env_at(e,0) == x);
    assert(lia_scale_environment(e,0,lcm) =~= seq![lcm as int*x]+env) by {
        assert forall|k:int| 0 < k < e.len() implies #[trigger] e[k] == env[k-1] by {};
    }
}

proof fn lemma_lia_integer_scaling_elimination(source:IntFormula,scaled:IntFormula,guard:IntFormula,lcm:usize,period:usize,
    t:IntIndexedTrace,i:int,lo:int,hi:int,env:Seq<int>)
    requires
        lia_scale_semantic_admission(source,0,lcm), lia_scale_tree_agrees(source,scaled,0,lcm,period),
        lia_scale_integral_guard(guard,lcm),
    ensures
        (exists|z:int| #![trigger seq![z]]
            presburger_eval_formula(IntFormula::Conj(Box::new(guard),Box::new(scaled)),t,i,lo,hi,seq![z]+env)) ==
        (exists|z:int| #![trigger seq![z]] presburger_eval_formula(source,t,i,lo,hi,seq![z]+env)),
{
    let full = IntFormula::Conj(Box::new(guard),Box::new(scaled));
    let m = lcm as int;
    if exists|z:int| #![trigger seq![z]] presburger_eval_formula(full,t,i,lo,hi,seq![z]+env) {
        let v = choose|z:int| #![trigger seq![z]] presburger_eval_formula(full,t,i,lo,hi,seq![z]+env);
        lemma_lia_integral_guard_point(guard,lcm,t,i,lo,hi,env,v);
        let x = v/m;
        lemma_fundamental_div_mod(v,m);
        assert(v == m*x);
        lemma_lia_scaled_point(source,scaled,lcm,period,t,i,lo,hi,env,x);
        assert(presburger_eval_formula(source,t,i,lo,hi,seq![x]+env));
    }
    if exists|z:int| #![trigger seq![z]] presburger_eval_formula(source,t,i,lo,hi,seq![z]+env) {
        let x = choose|z:int| #![trigger seq![z]] presburger_eval_formula(source,t,i,lo,hi,seq![z]+env);
        let v = m*x;
        lemma_fundamental_div_mod_converse_mod(v,m,x,0);
        lemma_lia_integral_guard_point(guard,lcm,t,i,lo,hi,env,v);
        lemma_lia_scaled_point(source,scaled,lcm,period,t,i,lo,hi,env,x);
        assert(presburger_eval_formula(full,t,i,lo,hi,seq![v]+env));
    }
}

proof fn lemma_lia_unit_no_ex(f:IntFormula,d:usize,period:int)
    requires lia_unit_formula_ready(f,d,period),
    ensures is_no_ex_z_spec(f),
    decreases f,
{
    match f {
        IntFormula::ExAdom(p) => lemma_lia_unit_no_ex(*p,(d+1) as usize,period),
        IntFormula::Neg(p) | IntFormula::Prev(_,p) | IntFormula::Once(_,p) | IntFormula::Next(_,p)
            | IntFormula::Eventually(_,p) => lemma_lia_unit_no_ex(*p,d,period),
        IntFormula::Conj(p,q) | IntFormula::Disj(p,q) | IntFormula::Since(_,p,q) | IntFormula::Until(_,p,q) => {
            lemma_lia_unit_no_ex(*p,d,period);
            lemma_lia_unit_no_ex(*q,d,period);
        },
        _=>{},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lia_elimination_point(sep_tp:bool,root:IntFormula,source:IntFormula,
    scaled:IntFormula,guard:IntFormula,lcm:usize,period:usize,
    t:IntIndexedTrace,i:int,env:Seq<int>)
    requires
        db_valid_eval(t,i,sep_tp), db_agrees(root,source,0,sep_tp),
        lia_scale_semantic_admission(source,0,lcm), lia_scale_tree_agrees(source,scaled,0,lcm,period),
        lia_scale_integral_guard(guard,lcm),
    ensures
        (exists|z:int| #![trigger seq![z]]
            presburger_eval_formula(IntFormula::Conj(Box::new(guard),Box::new(scaled)),t,i,0,t.ts_spec().len() as int,seq![z]+env)) ==
        db_eval(IntFormula::ExZ(Box::new(root)),t,i,env),
{
    let h=t.ts_spec().len() as int;
    lemma_lia_integer_scaling_elimination(source,scaled,guard,lcm,period,t,i,0,h,env);
    assert forall|z:int| #![trigger seq![z]]
        presburger_eval_formula(source,t,i,0,h,seq![z]+env) ==
        presburger_eval_formula(root,t,i,0,h,seq![z]+env) by {
        assert(db_eval(source,t,i,seq![z]+env)==db_eval(root,t,i,seq![z]+env));
    }
}

#[verifier::spinoff_prover]
fn eliminate_ex_z(sep_tp: bool, root: &IntFormula, Ghost(outer): Ghost<Seq<bool>>)
    -> (res: Result<IntFormula,LiaPhillyRqcError>)
    requires lia_elimination_valid(sep_tp,*root,outer),
    ensures lia_elimination_return_ok(sep_tp,*root,res,outer),
{
    let separated = separate_db(sep_tp,root)?;
    let ghost mask=seq![true]+outer;
    assert(lia_collapse_source_valid(sep_tp,separated,mask));
    proof { lemma_lia_formula_target_linear_from_mask(separated,0,mask); }
    let lcm = match target_coeff_lcm(&separated) {
        Ok(v) => v, Err(e) => { assert(lia_elimination_return_ok(sep_tp,*root,Err(e),outer)); return Err(e); },
    };
    let (scaled,period) = match scale_formula(&separated,lcm) {
        Ok(pair) => pair, Err(e) => { assert(lia_elimination_return_ok(sep_tp,*root,Err(e),outer)); return Err(e); },
    };
    let templates = collect_int_templates(&scaled)?;
    let guard = int_congr(IntPoly::Var(0),lcm,ExactInt::zero());
    let ghost div=guard;
    let ghost part=scaled;
    let full = IntFormula::Conj(Box::new(guard),Box::new(scaled));
    proof {
        lemma_lia_unit_no_ex(part,0,period as int);
        assert(is_no_ex_z_spec(part));
        assert(lia_collapse_source_valid(sep_tp,part,mask));
        assert(lia_collapse_source_valid(sep_tp,div,mask));
        assert(lia_collapse_source_valid(sep_tp,full,mask));
        lemma_lia_integral_guard_unit(div,lcm,period);
        assert(lia_formula_template_sources(full,0) =~= lia_formula_template_sources(part,0));
        assert(lia_template_sources_match(lia_formula_template_sources(full,0),templates@));
        assert(lia_unit_formula_ready(full,0,period as int));
        lemma_lia_unit_no_ex(full,0,period as int);
    }
    let out = lia_build_candidate_disjunction(&full,templates,period)?;
    proof {
        assert(is_no_ex_z_spec(out));
        assert(int_formula_moduli_valid_spec(out));
        assert(lia_elimination_masks_at(full,out,outer));
        assert(lia_collapse_source_valid(sep_tp,out,outer));
        assert forall|k:nat| #[trigger] presburger_formula_env_len(k,out)<=presburger_formula_env_len(k+1,*root) by {
            assert(presburger_formula_env_len(k,out)<=presburger_formula_env_len(k+1,full));
            assert(presburger_formula_env_len(k+1,div)==0);
            assert(presburger_formula_env_len(k+1,part)<=presburger_formula_env_len(k+1,separated));
            assert(presburger_formula_env_len(k+1,separated)<=presburger_formula_env_len(k+1,*root));
        }
        assert forall|t:IntIndexedTrace,i:int,env:Seq<int>| lia_collapse_eval_inputs(sep_tp,t,i)
            implies #[trigger] presburger_eval_formula(out,t,i,0,t.ts_spec().len() as int,env)
                == presburger_eval_formula(IntFormula::ExZ(Box::new(*root)),t,i,0,t.ts_spec().len() as int,env) by {
            lemma_lia_elimination_point(sep_tp,*root,separated,part,div,lcm,period,t,i,env);
        }
    }
    Ok(out)
}

} // verus!

impl LiaPhillyCollapsedPlan {
    pub fn is_wf(&self) -> bool {
        lia_philly_plan_is_wf(self)
    }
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
    fn checked_arithmetic_lowering_preserves_canonical_form_and_overflow() {
        let v = |i| IntPoly::Var(i);
        let coeff = |a, b| IntPoly::Mul(Box::new(int_const(a)), Box::new(v(b)));
        let cancellation = coeff(17, 7).sub(coeff(17, 7));
        let ordered = coeff(2, 4)
            .add(v(1))
            .add(cancellation)
            .sub(int_const(13));
        let nonlinear = IntPoly::Mul(Box::new(v(0)), Box::new(v(1)));
        let cases = [
            IntArithAtom::cmp(CmpOp::Lt, ordered.clone(), v(2)),
            IntArithAtom::congr(ordered, 7, ExactInt::from_i64(-3)),
            IntArithAtom::congr(v(0), 0, ExactInt::zero()),
            IntArithAtom::cmp(CmpOp::Ge, coeff(i128::MIN, 0), int_const(0)),
            IntArithAtom::cmp(CmpOp::Eq, coeff(i128::MAX, 0), int_const(0)),
            IntArithAtom::cmp(CmpOp::Eq,
                IntPoly::Mul(Box::new(int_const(0)), Box::new(nonlinear)),
                int_const(0),
            ),
        ];
        for atom in cases {
            let expected = ConstIntAtom::from_int_atom(&atom)
                .and_then(|result| result.ok_or(LiaCompileError::NonAffineProduct))
                .map(LiaQueryPlan::Atom)
                .map_err(LiaPhillyRqcError::Compile);
            assert_eq!(lia_lower_arithmetic_atom(&atom), expected);
        }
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
