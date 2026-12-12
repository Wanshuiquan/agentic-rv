//! Certified unbounded 1D NRA interval filter (`IntervalBool3`, `NraFilterVerdict`,
//! Cauchy tail evaluation, and exact `nra_decide_1` fallback resolution)
//! corresponding to `CrvBlock6/CertifiedIntervalFilter.lean`.
//!
//! Exact rational interval filtering with verified Kleene operations and fallback.

use vstd::prelude::*;

use crate::compiler::{CompileError, NraEvalError};
use crate::nra_rqc::{BoolNRA, Sign3, UniPolyRat, cmp_holds_sign, nra_decide_1};
#[cfg(verus_keep_ghost)]
use crate::nra_rqc::{bool_nra_wf_spec, cmp_holds_sign_spec, neg_sign_spec, nra_decide_1_spec, sign_of_rat_spec};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_le, rat_zero};
use crate::rqc::CmpOp;
use crate::trace::exact_rat_is_wf;

/// Default uniform Cauchy-box grid resolution for software/GPU interval filtering.
pub const DEFAULT_NRA_FILTER_GRID_CELLS: usize = 64;

verus! {

/// C-ABI-compatible 3-valued result of certified unbounded 1D interval filtering
/// (`CRV.FilterVerdict`).
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NraFilterVerdict {
    DefiniteFalse = 0,
    Unknown = 1,
    DefiniteTrue = 2,
}

/// Kleene 3-valued truth verdict for outward-interval atom/formula evaluation
/// (`CRV.IntervalBool3`).
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntervalBool3 {
    CertFalse = 0,
    Unknown = 1,
    CertTrue = 2,
}

pub open spec fn not3_spec(a: IntervalBool3) -> IntervalBool3 {
    match a {
        IntervalBool3::CertFalse => IntervalBool3::CertTrue,
        IntervalBool3::Unknown => IntervalBool3::Unknown,
        IntervalBool3::CertTrue => IntervalBool3::CertFalse,
    }
}

pub open spec fn and3_spec(a: IntervalBool3, b: IntervalBool3) -> IntervalBool3 {
    match (a, b) {
        (IntervalBool3::CertFalse, IntervalBool3::CertFalse) => IntervalBool3::CertFalse,
        (IntervalBool3::CertFalse, IntervalBool3::Unknown) => IntervalBool3::CertFalse,
        (IntervalBool3::CertFalse, IntervalBool3::CertTrue) => IntervalBool3::CertFalse,
        (IntervalBool3::Unknown, IntervalBool3::CertFalse) => IntervalBool3::CertFalse,
        (IntervalBool3::Unknown, IntervalBool3::Unknown) => IntervalBool3::Unknown,
        (IntervalBool3::Unknown, IntervalBool3::CertTrue) => IntervalBool3::Unknown,
        (IntervalBool3::CertTrue, IntervalBool3::CertFalse) => IntervalBool3::CertFalse,
        (IntervalBool3::CertTrue, IntervalBool3::Unknown) => IntervalBool3::Unknown,
        (IntervalBool3::CertTrue, IntervalBool3::CertTrue) => IntervalBool3::CertTrue,
    }
}

pub open spec fn or3_spec(a: IntervalBool3, b: IntervalBool3) -> IntervalBool3 {
    match (a, b) {
        (IntervalBool3::CertFalse, IntervalBool3::CertFalse) => IntervalBool3::CertFalse,
        (IntervalBool3::CertFalse, IntervalBool3::Unknown) => IntervalBool3::Unknown,
        (IntervalBool3::CertFalse, IntervalBool3::CertTrue) => IntervalBool3::CertTrue,
        (IntervalBool3::Unknown, IntervalBool3::CertFalse) => IntervalBool3::Unknown,
        (IntervalBool3::Unknown, IntervalBool3::Unknown) => IntervalBool3::Unknown,
        (IntervalBool3::Unknown, IntervalBool3::CertTrue) => IntervalBool3::CertTrue,
        (IntervalBool3::CertTrue, IntervalBool3::CertFalse) => IntervalBool3::CertTrue,
        (IntervalBool3::CertTrue, IntervalBool3::Unknown) => IntervalBool3::CertTrue,
        (IntervalBool3::CertTrue, IntervalBool3::CertTrue) => IntervalBool3::CertTrue,
    }
}

pub open spec fn info_le3_spec(a: IntervalBool3, b: IntervalBool3) -> bool {
    match (a, b) {
        (IntervalBool3::CertFalse, IntervalBool3::CertFalse) => true,
        (IntervalBool3::CertFalse, IntervalBool3::Unknown) => false,
        (IntervalBool3::CertFalse, IntervalBool3::CertTrue) => false,
        (IntervalBool3::Unknown, IntervalBool3::CertFalse) => true,
        (IntervalBool3::Unknown, IntervalBool3::Unknown) => true,
        (IntervalBool3::Unknown, IntervalBool3::CertTrue) => true,
        (IntervalBool3::CertTrue, IntervalBool3::CertFalse) => false,
        (IntervalBool3::CertTrue, IntervalBool3::Unknown) => false,
        (IntervalBool3::CertTrue, IntervalBool3::CertTrue) => true,
    }
}

pub open spec fn kleene3_consistent_spec(v: IntervalBool3, truth: bool) -> bool {
    match (v, truth) {
        (IntervalBool3::CertFalse, false) => true,
        (IntervalBool3::CertFalse, true) => false,
        (IntervalBool3::Unknown, false) => true,
        (IntervalBool3::Unknown, true) => true,
        (IntervalBool3::CertTrue, false) => false,
        (IntervalBool3::CertTrue, true) => true,
    }
}

/// `CRV.evalTailSignPos` when `positive_inf` is true and `CRV.evalTailSignNeg` otherwise.
pub open spec fn nra_trim_coeffs_spec(coeffs: Seq<ExactRat>) -> Seq<ExactRat>
    decreases coeffs.len(),
{
    if coeffs.len() == 0 {
        coeffs
    } else {
        let tail = nra_trim_coeffs_spec(coeffs.drop_first());
        if tail.len() == 0 && rat_eq(coeffs[0].view_rat(), rat_zero()) {
            tail
        } else {
            seq![coeffs[0]] + tail
        }
    }
}

pub open spec fn nra_tail_sign_poly_spec(coeffs: Seq<ExactRat>, positive_inf: bool) -> Sign3 {
    let trimmed = nra_trim_coeffs_spec(coeffs);
    if trimmed.len() == 0 {
        Sign3::Zero
    } else {
        let leading = sign_of_rat_spec(trimmed.last().view_rat());
        if positive_inf || (trimmed.len() - 1) % 2 == 0 {
            leading
        } else {
            neg_sign_spec(leading)
        }
    }
}

pub open spec fn tail_sign_spec(phi: BoolNRA, positive_inf: bool) -> bool
    decreases phi,
{
    match phi {
        BoolNRA::Guard(b) => b,
        BoolNRA::Atom { poly, op } => cmp_holds_sign_spec(op, nra_tail_sign_poly_spec(poly.coeffs@, positive_inf)),
        BoolNRA::Neg(p) => !tail_sign_spec(*p, positive_inf),
        BoolNRA::Conj(p, q) => tail_sign_spec(*p, positive_inf) && tail_sign_spec(*q, positive_inf),
        BoolNRA::Disj(p, q) => tail_sign_spec(*p, positive_inf) || tail_sign_spec(*q, positive_inf),
    }
}

/// `CRV.tail_sign_pos_sound` and `CRV.tail_sign_neg_sound` provide witnesses for
/// `CRV.nraDecide1_sound` at the corresponding Cauchy bounds.
pub open spec fn tail_sign_implies_exists_spec(phi: BoolNRA, positive_inf: bool) -> bool {
    tail_sign_spec(phi, positive_inf) ==> nra_decide_1_spec(phi)
}

/// `CRV.filter_definiteTrue_sound` and `CRV.filter_definiteFalse_sound`,
/// expressed via `CRV.nraDecide1_sound`.
pub open spec fn filter_verdict_sound_spec(phi: BoolNRA, v: NraFilterVerdict) -> bool {
    match v {
        NraFilterVerdict::DefiniteTrue => nra_decide_1_spec(phi),
        NraFilterVerdict::DefiniteFalse => !nra_decide_1_spec(phi),
        NraFilterVerdict::Unknown => true,
    }
}

pub open spec fn grid_intervals_wf_spec(grid: Seq<(ExactRat, ExactRat)>) -> bool {
    forall|i: int| 0 <= i < grid.len() ==> {
        let (lo, hi) = #[trigger] grid[i];
        lo.wf() && hi.wf() && rat_le(lo.view_rat(), hi.view_rat())
    }
}

pub proof fn lemma_not3_sound(a: IntervalBool3, truth: bool)
    requires
        kleene3_consistent_spec(a, truth),
    ensures
        kleene3_consistent_spec(not3_spec(a), !truth),
{
}

pub proof fn lemma_and3_sound(a: IntervalBool3, b: IntervalBool3, a_truth: bool, b_truth: bool)
    requires
        kleene3_consistent_spec(a, a_truth),
        kleene3_consistent_spec(b, b_truth),
    ensures
        kleene3_consistent_spec(and3_spec(a, b), a_truth && b_truth),
{
}

pub proof fn lemma_or3_sound(a: IntervalBool3, b: IntervalBool3, a_truth: bool, b_truth: bool)
    requires
        kleene3_consistent_spec(a, a_truth),
        kleene3_consistent_spec(b, b_truth),
    ensures
        kleene3_consistent_spec(or3_spec(a, b), a_truth || b_truth),
{
}

pub proof fn lemma_not3_monotone(a: IntervalBool3, a_refined: IntervalBool3)
    requires
        info_le3_spec(a, a_refined),
    ensures
        info_le3_spec(not3_spec(a), not3_spec(a_refined)),
{
}

pub proof fn lemma_and3_monotone(
    a: IntervalBool3, b: IntervalBool3, a_refined: IntervalBool3, b_refined: IntervalBool3,
)
    requires
        info_le3_spec(a, a_refined),
        info_le3_spec(b, b_refined),
    ensures
        info_le3_spec(and3_spec(a, b), and3_spec(a_refined, b_refined)),
{
}

pub proof fn lemma_or3_monotone(
    a: IntervalBool3, b: IntervalBool3, a_refined: IntervalBool3, b_refined: IntervalBool3,
)
    requires
        info_le3_spec(a, a_refined),
        info_le3_spec(b, b_refined),
    ensures
        info_le3_spec(or3_spec(a, b), or3_spec(a_refined, b_refined)),
{
}

pub proof fn lemma_filter_sound_fallback_eq_decide(phi: BoolNRA, v: NraFilterVerdict)
    requires
        filter_verdict_sound_spec(phi, v),
    ensures
        (match v {
            NraFilterVerdict::DefiniteTrue => true,
            NraFilterVerdict::DefiniteFalse => false,
            NraFilterVerdict::Unknown => nra_decide_1_spec(phi),
        }) == nra_decide_1_spec(phi),
{
}

/// Kleene negation (`CRV.IntervalBool3.neg`).
pub fn not3(a: IntervalBool3) -> (r: IntervalBool3)
    ensures
        r == not3_spec(a),
{
    match a {
        IntervalBool3::CertFalse => IntervalBool3::CertTrue,
        IntervalBool3::Unknown => IntervalBool3::Unknown,
        IntervalBool3::CertTrue => IntervalBool3::CertFalse,
    }
}

/// Kleene conjunction (`CRV.IntervalBool3.and`).
pub fn and3(a: IntervalBool3, b: IntervalBool3) -> (r: IntervalBool3)
    ensures
        r == and3_spec(a, b),
{
    match (a, b) {
        (IntervalBool3::CertFalse, _) | (_, IntervalBool3::CertFalse) => IntervalBool3::CertFalse,
        (IntervalBool3::CertTrue, IntervalBool3::CertTrue) => IntervalBool3::CertTrue,
        _ => IntervalBool3::Unknown,
    }
}

/// Kleene disjunction (`CRV.IntervalBool3.or`).
pub fn or3(a: IntervalBool3, b: IntervalBool3) -> (r: IntervalBool3)
    ensures
        r == or3_spec(a, b),
{
    match (a, b) {
        (IntervalBool3::CertTrue, _) | (_, IntervalBool3::CertTrue) => IntervalBool3::CertTrue,
        (IntervalBool3::CertFalse, IntervalBool3::CertFalse) => IntervalBool3::CertFalse,
        _ => IntervalBool3::Unknown,
    }
}

/// Exact Boolean evaluation of `phi` on the unbounded asymptotic tail
/// (`+∞` when `positive_inf == true`, `-∞` when `positive_inf == false`)
/// (`CRV.evalTailSignPos` / `CRV.evalTailSignNeg`).
#[verifier::external_body] // Opaque BoolNRA bridge for Lean tail_sign_pos_sound and tail_sign_neg_sound.
pub fn tail_sign_at_inf(phi: &BoolNRA, positive_inf: bool) -> (res: Result<bool, NraEvalError>)
    ensures
        bool_nra_wf_spec(*phi) ==> match res {
            Ok(b) => b == tail_sign_spec(*phi, positive_inf)
                && tail_sign_implies_exists_spec(*phi, positive_inf),
            Err(_) => false,
        },
{
    tail_sign_at_inf_impl(phi, positive_inf)
}

/// Certified software 1D NRA filter checking Cauchy tails and outward-interval
/// witness/coverage on `grid` (`CRV.filterBoolNRA`).
#[verifier::external_body] // Opaque BoolNRA bridge for Lean filter_definiteTrue_sound and filter_definiteFalse_sound.
pub fn filter_bool_nra_software(
    phi: &BoolNRA,
    grid: &[(ExactRat, ExactRat)],
) -> (res: Result<NraFilterVerdict, NraEvalError>)
    ensures
        (bool_nra_wf_spec(*phi) && grid_intervals_wf_spec(grid@)) ==> match res {
            Ok(v) => filter_verdict_sound_spec(*phi, v),
            Err(_) => false,
        },
{
    filter_bool_nra_software_impl(phi, grid)
}

/// Resolve a certified interval filter verdict, falling back to exact
/// `nra_decide_1(phi)` on `NraFilterVerdict::Unknown` (`CRV.filterThenDecide`).
pub fn resolve_nra_filter_with_fallback(
    phi: &BoolNRA,
    verdict: NraFilterVerdict,
) -> (res: Result<bool, NraEvalError>)
    requires
        bool_nra_wf_spec(*phi),
        filter_verdict_sound_spec(*phi, verdict),
    ensures
        res == Ok(nra_decide_1_spec(*phi)),
{
    match verdict {
        NraFilterVerdict::DefiniteTrue => Ok(true),
        NraFilterVerdict::DefiniteFalse => Ok(false),
        NraFilterVerdict::Unknown => nra_decide_1(phi),
    }
}

// The pinned vstd specifies no_unwind for split_at_checked, but omits it for
// slice::len. Compare the lengths using checked split probes at shared indices.
fn equal_slice_lengths<T, U>(a: &[T], b: &[U]) -> (equal: bool)
    ensures
        equal == (a@.len() == b@.len()),
    no_unwind
{
    proof {
        vstd::slice::axiom_spec_len(a);
        vstd::slice::axiom_spec_len(b);
    }
    let mut lo = 0usize;
    let mut hi = usize::MAX;
    while lo < hi
        invariant
            lo <= a@.len() <= hi,
            lo <= b@.len() <= hi,
        decreases hi - lo,
    {
        let span = hi - lo;
        let mid = lo + span / 2 + span % 2;
        match (a.split_at_checked(mid), b.split_at_checked(mid)) {
            (Some(_), Some(_)) => lo = mid,
            (None, None) => hi = mid - 1,
            _ => return false,
        }
    }
    true
}

/// Batch version of [`resolve_nra_filter_with_fallback`] (`CRV.filterBatchThenFallback`).
pub fn resolve_nra_batch_with_fallback(
    phis: &[BoolNRA],
    verdicts: &[NraFilterVerdict],
) -> (res: Result<Vec<bool>, NraEvalError>)
    requires
        phis@.len() == verdicts@.len() ==> forall|i: int| 0 <= i < phis@.len() ==> {
            let phi = #[trigger] phis@[i];
            bool_nra_wf_spec(phi) && filter_verdict_sound_spec(phi, verdicts@[i])
        },
    ensures
        phis@.len() != verdicts@.len() ==> res == Err(NraEvalError::InvalidPlan),
        phis@.len() == verdicts@.len() ==> match res {
            Ok(out) => out@.len() == phis@.len()
                && forall|i: int| 0 <= i < phis@.len() ==>
                    (#[trigger] out@[i]) == nra_decide_1_spec(phis@[i]),
            Err(_) => false,
        },
    no_unwind when phis@.len() != verdicts@.len()
{
    if !equal_slice_lengths(phis, verdicts) {
        return Err(NraEvalError::InvalidPlan);
    }
    let len = phis.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < len
        invariant
            len == phis@.len() == verdicts@.len(),
            0 <= i <= len,
            out@.len() == i,
            forall|j: int| 0 <= j < phis@.len() ==> {
                let phi = #[trigger] phis@[j];
                bool_nra_wf_spec(phi) && filter_verdict_sound_spec(phi, verdicts@[j])
            },
            forall|j: int| 0 <= j < i ==>
                (#[trigger] out@[j]) == nra_decide_1_spec(phis@[j]),
        decreases phis@.len() - i,
    {
        let phi = &phis[i];
        let verdict = verdicts[i];
        let value = resolve_nra_filter_with_fallback(phi, verdict)?;
        out.push(value);
        i += 1;
    }
    Ok(out)
}

} // verus!

fn malformed_interval() -> NraEvalError {
    NraEvalError::Compile(CompileError::MalformedInterval)
}

fn cert_bool(value: bool) -> IntervalBool3 {
    if value {
        IntervalBool3::CertTrue
    } else {
        IntervalBool3::CertFalse
    }
}

fn eval_postorder(
    phi: &BoolNRA,
    mut eval_atom: impl FnMut(&UniPolyRat, CmpOp) -> IntervalBool3,
) -> IntervalBool3 {
    enum Step<'a> {
        Visit(&'a BoolNRA),
        Neg,
        Binary(fn(IntervalBool3, IntervalBool3) -> IntervalBool3),
    }

    let mut work = vec![Step::Visit(phi)];
    let mut values = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(BoolNRA::Guard(value)) => values.push(cert_bool(*value)),
            Step::Visit(BoolNRA::Atom { poly, op }) => values.push(eval_atom(poly, *op)),
            Step::Visit(BoolNRA::Neg(child)) => {
                work.push(Step::Neg);
                work.push(Step::Visit(child));
            }
            Step::Visit(node @ (BoolNRA::Conj(left, right) | BoolNRA::Disj(left, right))) => {
                let combine = if matches!(node, BoolNRA::Conj(..)) {
                    and3
                } else {
                    or3
                };
                work.push(Step::Binary(combine));
                work.push(Step::Visit(right));
                work.push(Step::Visit(left));
            }
            Step::Neg => {
                let value = values.last_mut().expect("completed unary operand");
                *value = not3(*value);
            }
            Step::Binary(combine) => {
                let right = values.pop().expect("completed right operand");
                let left = values.last_mut().expect("completed left operand");
                *left = combine(*left, right);
            }
        }
    }
    values.pop().expect("completed formula")
}

fn eval_tail(phi: &BoolNRA, positive_inf: bool) -> bool {
    eval_postorder(phi, |poly, op| {
        let sign = poly
            .coeffs
            .iter()
            .enumerate()
            .rfind(|(_, c)| !c.is_zero())
            .map_or(Sign3::Zero, |(degree, leading)| {
                let sign = Sign3::from_rat(leading);
                if !positive_inf && degree % 2 == 1 {
                    sign.neg_sign()
                } else {
                    sign
                }
            });
        cert_bool(cmp_holds_sign(op, sign))
    }) == IntervalBool3::CertTrue
}

fn tail_sign_at_inf_impl(phi: &BoolNRA, positive_inf: bool) -> Result<bool, NraEvalError> {
    if !phi.is_wf() {
        return Err(malformed_interval());
    }
    Ok(eval_tail(phi, positive_inf))
}

fn eval_poly_interval(poly: &UniPolyRat, lo: &ExactRat, hi: &ExactRat) -> (ExactRat, ExactRat) {
    let mut acc_lo = ExactRat::zero();
    let mut acc_hi = ExactRat::zero();
    for coeff in poly.coeffs.iter().rev() {
        let mut products = [
            acc_lo.mul(lo),
            acc_lo.mul(hi),
            acc_hi.mul(lo),
            acc_hi.mul(hi),
        ];
        products.sort_unstable_by(ExactRat::cmp_rat);
        acc_lo = coeff.add(&products[0]);
        acc_hi = coeff.add(&products[3]);
    }
    (acc_lo, acc_hi)
}

fn eval_atom3(op: CmpOp, lo: &ExactRat, hi: &ExactRat) -> IntervalBool3 {
    let negative = hi.lt_rat(&ExactRat::zero());
    let positive = lo.is_positive();
    let lo_nonnegative = !lo.lt_rat(&ExactRat::zero());
    let hi_nonpositive = !hi.is_positive();
    let zero = lo.is_zero() && hi.is_zero();
    let (certain, impossible) = match op {
        CmpOp::Eq => (zero, negative || positive),
        CmpOp::Ne => (negative || positive, zero),
        CmpOp::Lt => (negative, lo_nonnegative),
        CmpOp::Le => (hi_nonpositive, positive),
        CmpOp::Gt => (positive, hi_nonpositive),
        CmpOp::Ge => (lo_nonnegative, negative),
    };
    if certain {
        IntervalBool3::CertTrue
    } else if impossible {
        IntervalBool3::CertFalse
    } else {
        IntervalBool3::Unknown
    }
}

fn cauchy_bound(phi: &BoolNRA) -> ExactRat {
    let mut bound = ExactRat::one();
    let mut work = vec![phi];
    while let Some(node) = work.pop() {
        match node {
            BoolNRA::Guard(_) => {}
            BoolNRA::Atom { poly, .. } => {
                let candidate = poly.cauchy_bound();
                if bound.lt_rat(&candidate) {
                    bound = candidate;
                }
            }
            BoolNRA::Neg(child) => work.push(child),
            BoolNRA::Conj(left, right) | BoolNRA::Disj(left, right) => {
                work.extend([left.as_ref(), right.as_ref()]);
            }
        }
    }
    bound
}

fn covers_box_rat(grid: &[(ExactRat, ExactRat)], lo: &ExactRat, hi: &ExactRat) -> bool {
    let mut intervals = grid.to_vec();
    intervals.sort_unstable_by(|(a, b), (c, d)| a.cmp_rat(c).then_with(|| b.cmp_rat(d)));
    let mut frontier = lo;
    for (start, end) in &intervals {
        if frontier.lt_rat(start) {
            break;
        }
        if frontier.le_rat(end) {
            frontier = end;
            if hi.le_rat(frontier) {
                return true;
            }
        }
    }
    false
}

fn filter_bool_nra_software_impl(
    phi: &BoolNRA,
    grid: &[(ExactRat, ExactRat)],
) -> Result<NraFilterVerdict, NraEvalError> {
    use NraFilterVerdict::*;
    if !phi.is_wf()
        || !grid
            .iter()
            .all(|(lo, hi)| exact_rat_is_wf(lo) && exact_rat_is_wf(hi) && lo.le_rat(hi))
    {
        return Err(malformed_interval());
    }
    if eval_tail(phi, true) || eval_tail(phi, false) {
        return Ok(DefiniteTrue);
    }
    let bound = cauchy_bound(phi);
    let mut all_false = true;
    for (lo, hi) in grid {
        match eval_postorder(phi, |poly, op| {
            let (lo, hi) = eval_poly_interval(poly, lo, hi);
            eval_atom3(op, &lo, &hi)
        }) {
            IntervalBool3::CertTrue => return Ok(DefiniteTrue),
            IntervalBool3::CertFalse => {}
            IntervalBool3::Unknown => all_false = false,
        }
    }
    Ok(if all_false && covers_box_rat(grid, &bound.neg(), &bound) {
        DefiniteFalse
    } else {
        Unknown
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use NraFilterVerdict::*;

    fn rat(n: i64) -> ExactRat {
        ExactRat::from_i64(n)
    }

    fn interval(lo: i64, hi: i64) -> (ExactRat, ExactRat) {
        (rat(lo), rat(hi))
    }

    fn atom(coeffs: &[i64], op: CmpOp) -> BoolNRA {
        BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(coeffs.iter().copied().map(rat).collect()),
            op,
        }
    }

    #[test]
    fn kleene_truth_tables() {
        use IntervalBool3::*;
        let values = [CertFalse, Unknown, CertTrue];
        for (i, &a) in values.iter().enumerate() {
            assert_eq!(not3(a), values[2 - i]);
            for (j, &b) in values.iter().enumerate() {
                assert_eq!(and3(a, b), values[i.min(j)]);
                assert_eq!(or3(a, b), values[i.max(j)]);
            }
        }
    }

    #[test]
    fn exact_tails_use_trimmed_degree_and_comparison() {
        let phi = BoolNRA::Atom {
            poly: UniPolyRat {
                coeffs: vec![rat(0), rat(1), rat(0), rat(0)],
            },
            op: CmpOp::Lt,
        };
        assert_eq!(tail_sign_at_inf(&phi, true), Ok(false));
        assert_eq!(tail_sign_at_inf(&phi, false), Ok(true));
        assert_eq!(filter_bool_nra_software(&phi, &[]), Ok(DefiniteTrue));
        let zero = atom(&[0], CmpOp::Eq);
        assert_eq!(tail_sign_at_inf(&zero, true), Ok(true));
        assert_eq!(tail_sign_at_inf(&zero, false), Ok(true));
    }

    #[test]
    fn exact_grid_witness_coverage_and_unknown() {
        let interior = atom(&[-1, 0, 1], CmpOp::Lt);
        assert_eq!(tail_sign_at_inf(&interior, true), Ok(false));
        assert_eq!(tail_sign_at_inf(&interior, false), Ok(false));
        assert_eq!(
            filter_bool_nra_software(&interior, &[interval(0, 0)]),
            Ok(DefiniteTrue)
        );

        let impossible = atom(&[1, 0, 1], CmpOp::Lt);
        let covered = [interval(0, 3), interval(-5, -4), interval(-3, 0)];
        let gapped = [interval(1, 3), interval(-3, 0)];
        assert_eq!(
            filter_bool_nra_software(&impossible, &covered),
            Ok(DefiniteFalse)
        );
        assert_eq!(filter_bool_nra_software(&impossible, &gapped), Ok(Unknown));
        assert_eq!(filter_bool_nra_software(&impossible, &[]), Ok(Unknown));

        let equality = atom(&[-1, 0, 1], CmpOp::Eq);
        assert_eq!(
            filter_bool_nra_software(&equality, &[interval(-3, 3)]),
            Ok(Unknown)
        );
    }

    #[test]
    fn heap_traversal_handles_deep_negation() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut phi = atom(&[1, 0, 1], CmpOp::Lt);
                for _ in 0..32_768 {
                    phi = BoolNRA::Neg(Box::new(phi));
                }
                assert_eq!(tail_sign_at_inf(&phi, true), Ok(false));
                assert_eq!(
                    filter_bool_nra_software(&phi, &[interval(-3, 0), interval(0, 3)]),
                    Ok(DefiniteFalse)
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn rejects_bad_rationals_and_reversed_intervals_before_tail_shortcut() {
        let poison = ExactRat::Small { num: 0, den: 0 };
        let bad_phi = BoolNRA::Atom {
            poly: UniPolyRat::constant(poison.clone()),
            op: CmpOp::Eq,
        };
        assert_eq!(tail_sign_at_inf(&bad_phi, true), Err(malformed_interval()));
        assert_eq!(
            filter_bool_nra_software(&bad_phi, &[]),
            Err(malformed_interval())
        );
        assert_eq!(
            filter_bool_nra_software(&BoolNRA::Guard(true), &[(poison, rat(1))]),
            Err(malformed_interval()),
        );
        assert_eq!(
            filter_bool_nra_software(&BoolNRA::Guard(true), &[interval(1, 0)]),
            Err(malformed_interval()),
        );
    }

    #[test]
    fn batch_resolution_matches_exact_decision() {
        let phis = [
            BoolNRA::Guard(true),
            BoolNRA::Guard(false),
            atom(&[-1, 0, 1], CmpOp::Eq),
        ];
        let grid = [interval(-3, 3)];
        let verdicts = phis
            .iter()
            .map(|phi| filter_bool_nra_software(phi, &grid))
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(verdicts, [DefiniteTrue, DefiniteFalse, Unknown]);
        let exact = phis.iter().map(nra_decide_1).collect::<Result<Vec<_>, _>>();
        assert_eq!(resolve_nra_batch_with_fallback(&phis, &verdicts), exact);
        assert_eq!(
            resolve_nra_batch_with_fallback(&phis, &verdicts[..1]),
            Err(NraEvalError::InvalidPlan)
        );
        assert_eq!(
            resolve_nra_batch_with_fallback(&phis[..1], &verdicts),
            Err(NraEvalError::InvalidPlan)
        );
        assert_eq!(resolve_nra_batch_with_fallback(&[], &[]), Ok(vec![]));
    }
}
