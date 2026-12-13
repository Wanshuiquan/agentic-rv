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
use crate::num::{rat_add, rat_eq, rat_le, rat_lt, rat_mul, rat_neg, rat_zero};
use crate::rqc::CmpOp;
use crate::trace::exact_rat_is_wf;

#[cfg(verus_keep_ghost)]
use crate::nra_rqc::{nra_eval_poly_spec, bool_nra_eval_spec};
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::lra_rat_value;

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

// A ghost radius and margin for the Horner recurrence. Beyond the radius,
// a nonzero suffix has the prescribed sign and absolute value >= margin.
// One more multiplication by z then dominates the next coefficient.
spec fn tail_abs(x: real) -> real {
    if x < 0real { -x } else { x }
}

spec fn larger(x: real, y: real) -> real {
    if x < y { y } else { x }
}

spec fn tail_margin(cs: Seq<ExactRat>) -> real {
    let p = nra_trim_coeffs_spec(cs);
    if p.len() > 0 { tail_abs(rv(p.last())) } else { 1real }
}

// Constant polynomials use 1. Otherwise the maximum of these ratios
// is exactly max_i (2 + |a_i| / |a_n|), with a_n the leading term.
spec fn poly_tail_radius(cs: Seq<ExactRat>) -> real
    decreases cs.len(),
{
    if cs.len() == 0 || nra_trim_coeffs_spec(cs.drop_first()).len() == 0 {
        1real
    } else {
        let t = cs.drop_first();
        larger(poly_tail_radius(t), 2real + tail_abs(rv(cs[0])) / tail_margin(t))
    }
}

spec fn tail_coeffs_wf(cs: Seq<ExactRat>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).wf()
}

proof fn tail_wf_drop(cs: Seq<ExactRat>)
    requires cs.len() > 0, tail_coeffs_wf(cs),
    ensures tail_coeffs_wf(cs.drop_first()), cs[0].view_rat().1 > 0,
{
    assert(cs[0].wf());
    assert forall|i: int| 0 <= i < cs.drop_first().len() implies
        (#[trigger] cs.drop_first()[i]).wf() by {
        assert(cs[i+1].wf());
    }
}

proof fn tail_coeff_sign(q: (int, int))
    requires q.1 > 0,
    ensures
        rat_eq(q, rat_zero()) <==> lra_rat_value(q) == 0real,
        sign_of_rat_spec(q) == if lra_rat_value(q) < 0real { Sign3::Neg }
            else if lra_rat_value(q) == 0real { Sign3::Zero } else { Sign3::Pos },
{
    let x = q.0 as real;
    let d = q.1 as real;
    assert(x / d < 0real <==> x < 0real) by (nonlinear_arith) requires d > 0real;
    assert(x / d == 0real <==> x == 0real) by (nonlinear_arith) requires d > 0real;
}

proof fn lemma_tail_step(cs: Seq<ExactRat>, pos: bool)
    requires cs.len() > 0,
    ensures
        nra_tail_sign_poly_spec(cs, pos) ==
            if nra_trim_coeffs_spec(cs.drop_first()).len() == 0 {
                sign_of_rat_spec(cs[0].view_rat())
            } else if pos {
                nra_tail_sign_poly_spec(cs.drop_first(), pos)
            } else {
                neg_sign_spec(nra_tail_sign_poly_spec(cs.drop_first(), pos))
            },
{
    let t = nra_trim_coeffs_spec(cs.drop_first());
    let p = nra_trim_coeffs_spec(cs);
    if t.len() == 0 {
        if !rat_eq(cs[0].view_rat(), rat_zero()) {
            assert(p.last() == cs[0]);
        }
    } else {
        assert(p.last() == t.last());
        let s = sign_of_rat_spec(t.last().view_rat());
        assert(neg_sign_spec(neg_sign_spec(s)) == s);
    }
}

proof fn tail_step_dominates(c: real, m: real, z: real, y: real)
    requires
        m > 0real,
        tail_abs(z) >= 2real + tail_abs(c) / m,
        tail_abs(y) >= m,
    ensures
        (z > 0real) == (y > 0real) ==> c + z * y >= m,
        (z > 0real) != (y > 0real) ==> c + z * y <= -m,
{
    let a = tail_abs(c);
    let b = tail_abs(z);
    let d = tail_abs(y);
    assert(b * d >= a + m) by (nonlinear_arith)
        requires a >= 0real, m > 0real, b >= 2real + a/m, d >= m;
    assert(z != 0real && y != 0real) by (nonlinear_arith)
        requires m > 0real, b * d >= a + m, a >= 0real, b == if z < 0real { -z } else { z },
            d == if y < 0real { -y } else { y };
    assert(z * y == if (z > 0real) == (y > 0real) { b*d } else { -(b*d) }) by (nonlinear_arith)
        requires z != 0real, y != 0real, b == if z < 0real { -z } else { z },
            d == if y < 0real { -y } else { y };
}

proof fn lemma_poly_tail(cs: Seq<ExactRat>, pos: bool, z: real)
    requires tail_coeffs_wf(cs),
    ensures
        poly_tail_radius(cs) >= 1real,
        tail_margin(cs) > 0real,
        (if pos { z } else { -z }) >= poly_tail_radius(cs) ==> {
            let v = nra_eval_poly_spec(cs, z);
            let s = nra_tail_sign_poly_spec(cs, pos);
            &&& (s == Sign3::Zero <==> nra_trim_coeffs_spec(cs).len() == 0)
            &&& (match s {
                Sign3::Neg => v <= -tail_margin(cs),
                Sign3::Zero => v == 0real,
                Sign3::Pos => v >= tail_margin(cs),
            })
        },
    decreases cs.len(),
{
    if cs.len() > 0 {
        let t = cs.drop_first();
        let c = lra_rat_value(cs[0].view_rat());
        let r = poly_tail_radius(t);
        let m = tail_margin(t);
        tail_wf_drop(cs);
        tail_coeff_sign(cs[0].view_rat());
        lemma_poly_tail(t, pos, z);
        let p = nra_trim_coeffs_spec(cs);
        if nra_trim_coeffs_spec(t).len() > 0 {
            assert(p.last() == nra_trim_coeffs_spec(t).last());
        } else {
            assert(r == 1real) by {
                if t.len() > 0 { assert(nra_trim_coeffs_spec(t.drop_first()).len() == 0); }
            }
            if p.len() > 0 { assert(p.last() == cs[0]); }
        }
        lemma_tail_step(cs, pos);
        if (if pos { z } else { -z }) >= poly_tail_radius(cs) {
            let y = nra_eval_poly_spec(t, z);
            if nra_trim_coeffs_spec(t).len() == 0 {
                assert(y == 0real);
                assert(z * y == 0real) by (nonlinear_arith) requires y == 0real;
            } else {
                assert(tail_abs(y) >= m);
                tail_step_dominates(c, m, z, y);
                assert(nra_trim_coeffs_spec(cs).len() > 0);
            }
        }
    }
}

spec fn formula_tail_radius(phi: BoolNRA) -> real
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => 1real,
        BoolNRA::Atom { poly, .. } => poly_tail_radius(poly.coeffs@),
        BoolNRA::Neg(p) => formula_tail_radius(*p),
        BoolNRA::Conj(p, q) | BoolNRA::Disj(p, q) => larger(formula_tail_radius(*p), formula_tail_radius(*q)),
    }
}

proof fn lemma_formula_tail(phi: BoolNRA, pos: bool, z: real)
    requires bool_nra_wf_spec(phi),
    ensures
        formula_tail_radius(phi) >= 0real,
        (if pos { z } else { -z }) >= formula_tail_radius(phi) ==>
            bool_nra_eval_spec(phi, z) == tail_sign_spec(phi, pos),
    decreases phi,
{
    match phi {
        BoolNRA::Guard(_) => {},
        BoolNRA::Atom { poly, op } => {
            lemma_poly_tail(poly.coeffs@, pos, z);
            let v = nra_eval_poly_spec(poly.coeffs@, z);
            if (if pos { z } else { -z }) >= formula_tail_radius(phi) {
                assert(nra_tail_sign_poly_spec(poly.coeffs@, pos) ==
                    if v < 0real { Sign3::Neg } else if v == 0real { Sign3::Zero } else { Sign3::Pos });
            }
        },
        BoolNRA::Neg(p) => lemma_formula_tail(*p, pos, z),
        BoolNRA::Conj(p, q) | BoolNRA::Disj(p, q) => {
            lemma_formula_tail(*p, pos, z);
            lemma_formula_tail(*q, pos, z);
        },
    }
}

proof fn lemma_tail_witness(phi: BoolNRA, pos: bool)
    requires bool_nra_wf_spec(phi),
    ensures tail_sign_implies_exists_spec(phi, pos),
{
    let r = formula_tail_radius(phi);
    let z = if pos { r } else { -r };
    lemma_formula_tail(phi, pos, z);
    if tail_sign_spec(phi, pos) {
        assert(bool_nra_eval_spec(phi, z));
        assert(exists|w: real| bool_nra_eval_spec(phi, w));
    }
}

proof fn lemma_trim_degree(cs: Seq<ExactRat>, n: int)
    requires
        0 <= n <= cs.len(),
        n > 0 ==> !rat_eq(cs[n-1].view_rat(), rat_zero()),
        forall|i: int| n <= i < cs.len() ==> rat_eq((#[trigger] cs[i]).view_rat(), rat_zero()),
    ensures
        nra_trim_coeffs_spec(cs).len() == n,
        n > 0 ==> nra_trim_coeffs_spec(cs).last() == cs[n-1],
    decreases cs.len(),
{
    if cs.len() > 0 {
        let t = cs.drop_first();
        let k = if n > 0 { n-1 } else { 0 };
        assert forall|i: int| k <= i < t.len() implies rat_eq((#[trigger] t[i]).view_rat(), rat_zero()) by {
            assert(rat_eq(cs[i+1].view_rat(), rat_zero()));
        }
        if k > 0 { assert(t[k-1] == cs[n-1]); }
        lemma_trim_degree(t, k);
        let trimmed = nra_trim_coeffs_spec(cs);
        if n == 0 {
            assert(rat_eq(cs[0].view_rat(), rat_zero()));
        } else if n == 1 {
            assert(trimmed.last() == cs[0]);
        } else {
            assert(trimmed.last() == nra_trim_coeffs_spec(t).last());
        }
    }
}

fn tail_leading_sign(poly: &UniPolyRat, positive_inf: bool) -> (s: Sign3)
    requires tail_coeffs_wf(poly.coeffs@),
    ensures s == nra_tail_sign_poly_spec(poly.coeffs@, positive_inf),
{
    let mut n = poly.coeffs.len();
    while n > 0
        invariant
            tail_coeffs_wf(poly.coeffs@),
            n <= poly.coeffs@.len(),
            forall|i: int| n <= i < poly.coeffs@.len() ==>
                rat_eq((#[trigger] poly.coeffs@[i]).view_rat(), rat_zero()),
        decreases n,
    {
        let degree = n - 1;
        let c = &poly.coeffs[degree];
        if !c.is_zero() {
            proof { lemma_trim_degree(poly.coeffs@, n as int); }
            let sign = Sign3::from_rat(c);
            return if !positive_inf && degree % 2 == 1 { sign.neg_sign() } else { sign };
        }
        n = degree;
    }
    proof { lemma_trim_degree(poly.coeffs@, 0); }
    Sign3::Zero
}

// A frame records the operation that consumes the completed left operand.
enum SampleFrame<'a> {
    Neg,
    And(&'a BoolNRA),
    Or(&'a BoolNRA),
}

// Point samples and asymptotic samples use identical Boolean control flow.
spec fn sample_truth(phi: BoolNRA, x: Option<&ExactRat>, pos: bool) -> bool {
    match x {
        Some(z) => bool_nra_eval_spec(phi, rv(*z)),
        None => tail_sign_spec(phi, pos),
    }
}

spec fn apply_sample_frames(stack: Seq<SampleFrame>, value: bool, x: Option<&ExactRat>, pos: bool) -> bool
    decreases stack.len(),
{
    if stack.len() == 0 {
        value
    } else {
        let next = match stack.last() {
            SampleFrame::Neg => !value,
            SampleFrame::And(q) => value && sample_truth(*q, x, pos),
            SampleFrame::Or(q) => value || sample_truth(*q, x, pos),
        };
        apply_sample_frames(stack.drop_last(), next, x, pos)
    }
}

spec fn tail_weight(phi: BoolNRA) -> nat
    decreases phi,
{
    match phi {
        BoolNRA::Neg(p) => 2 + tail_weight(*p),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => 2 + tail_weight(*p) + tail_weight(*q),
        _ => 1,
    }
}

spec fn sample_stack_size(stack: Seq<SampleFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else {
        sample_stack_size(stack.drop_last()) + match stack.last() {
            SampleFrame::Neg => 1nat,
            SampleFrame::And(q) | SampleFrame::Or(q) => 1 + tail_weight(*q),
        }
    }
}

spec fn sample_stack_wf(stack: Seq<SampleFrame>) -> bool
    decreases stack.len(),
{
    stack.len() == 0 || (sample_stack_wf(stack.drop_last()) && match stack.last() {
        SampleFrame::Neg => true,
        SampleFrame::And(q) | SampleFrame::Or(q) => bool_nra_wf_spec(*q),
    })
}

proof fn sample_push(stack: Seq<SampleFrame>, frame: SampleFrame)
    ensures
        stack.push(frame).drop_last() == stack,
        stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn eval_tail(phi: &BoolNRA, positive_inf: bool) -> (res: bool)
    requires bool_nra_wf_spec(*phi),
    ensures res == tail_sign_spec(*phi, positive_inf),
{
    eval_sample(phi, None, positive_inf)
}

impl BoolNRA {
    pub(crate) fn eval_rat_wf(&self, z: &ExactRat) -> (b: bool)
        requires
            bool_nra_wf_spec(*self),
            z.wf(),
        ensures
            b == bool_nra_eval_spec(*self, lra_rat_value(z.view_rat())),
    {
        eval_sample(self, Some(z), false)
    }

    pub fn eval_rat(&self, z: &ExactRat) -> (res: Option<bool>)
        ensures
            res == if bool_nra_wf_spec(*self) && z.wf() {
                Some(bool_nra_eval_spec(*self, lra_rat_value(z.view_rat())))
            } else { None },
    {
        if !self.is_wf() || !exact_rat_is_wf(z) {
            return None;
        }
        Some(self.eval_rat_wf(z))
    }
}

fn eval_sample(phi: &BoolNRA, x: Option<&ExactRat>, positive_inf: bool) -> (res: bool)
    requires bool_nra_wf_spec(*phi), x.is_some() ==> x.unwrap().wf(),
    ensures res == sample_truth(*phi, x, positive_inf),
{
    let mut stack: Vec<SampleFrame> = Vec::new();
    let mut next = Some(phi);
    let mut value = false;
    loop
        invariant
            next.is_some() ==> bool_nra_wf_spec(*next.unwrap()),
            sample_stack_wf(stack@),
            x.is_some() ==> x.unwrap().wf(),
            apply_sample_frames(stack@, match next {
                Some(node) => sample_truth(*node, x, positive_inf),
                None => value,
            }, x, positive_inf) == sample_truth(*phi, x, positive_inf),
        decreases sample_stack_size(stack@) + match next {
            Some(node) => tail_weight(*node),
            None => 0nat,
        },
    {
        if let Some(node) = next {
            next = None;
            match node {
                BoolNRA::Guard(b) => value = *b,
                BoolNRA::Atom { poly, op } => {
                    let sign = if let Some(z) = x {
                        let v = eval_at_point(poly, z);
                        proof { tail_coeff_sign(v.view_rat()); }
                        Sign3::from_rat(&v)
                    } else {
                        tail_leading_sign(poly, positive_inf)
                    };
                    value = cmp_holds_sign(*op, sign);
                },
                BoolNRA::Neg(p) => {
                    proof { sample_push(stack@, SampleFrame::Neg); }
                    stack.push(SampleFrame::Neg);
                    next = Some(&**p);
                },
                BoolNRA::Conj(p, q) => {
                    proof { sample_push(stack@, SampleFrame::And(&**q)); }
                    stack.push(SampleFrame::And(q));
                    next = Some(&**p);
                },
                BoolNRA::Disj(p, q) => {
                    proof { sample_push(stack@, SampleFrame::Or(&**q)); }
                    stack.push(SampleFrame::Or(q));
                    next = Some(&**p);
                },
            }
        } else if stack.len() == 0 {
            return value;
        } else {
            let ghost old_stack = stack@;
            let frame = stack.pop().unwrap();
            assert(stack@ == old_stack.drop_last());
            assert(frame == old_stack.last());
            match frame {
                SampleFrame::Neg => value = !value,
                SampleFrame::And(q) => if value { next = Some(q); },
                SampleFrame::Or(q) => if !value { next = Some(q); },
            }
        }
    }
}

// Rational operations return mathematically equal, possibly unreduced values.
// Lift these equalities into the real semantics of BoolNRA.
spec fn rv(q: ExactRat) -> real {
    lra_rat_value(q.view_rat())
}

proof fn lemma_real_fraction_order(a: (int, int), b: (int, int))
    requires a.1 > 0, b.1 > 0,
    ensures
        rat_le(a,b) == (lra_rat_value(a) <= lra_rat_value(b)),
        rat_lt(a,b) == (lra_rat_value(a) < lra_rat_value(b)),
        rat_eq(a,b) == (lra_rat_value(a) == lra_rat_value(b)),
{
    let x = a.0 as real;
    let u = a.1 as real;
    let y = b.0 as real;
    let v = b.1 as real;
    assert((a.0 * b.1) as real == x * v) by (nonlinear_arith)
        requires x == a.0 as real, v == b.1 as real;
    assert((b.0 * a.1) as real == y * u) by (nonlinear_arith)
        requires y == b.0 as real, u == a.1 as real;
    assert((x / u <= y / v) == (x * v <= y * u)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
    assert((x / u < y / v) == (x * v < y * u)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

proof fn lemma_rat_real_order(a: ExactRat, b: ExactRat)
    requires a.wf(), b.wf(),
    ensures
        rat_le(a.view_rat(),b.view_rat()) == (rv(a) <= rv(b)),
        rat_lt(a.view_rat(),b.view_rat()) == (rv(a) < rv(b)),
{
    lemma_real_fraction_order(a.view_rat(), b.view_rat());
}

proof fn cast_product(x: int, y: int)
    ensures (x*y) as real == (x as real)*(y as real),
{
    assert((x*y) as real == (x as real)*(y as real)) by (nonlinear_arith);
}

pub(crate) proof fn lemma_fraction_arith(a: (int,int), b: (int,int))
    requires a.1 > 0, b.1 > 0,
    ensures
        rat_mul(a,b).1 > 0, rat_add(a,b).1 > 0,
        lra_rat_value(rat_mul(a,b)) == lra_rat_value(a) * lra_rat_value(b),
        lra_rat_value(rat_add(a,b)) == lra_rat_value(a) + lra_rat_value(b),
{
    let x = a.0 as real;
    let u = a.1 as real;
    let y = b.0 as real;
    let v = b.1 as real;
    cast_product(a.0, b.1);
    cast_product(b.0, a.1);
    cast_product(a.0, b.0);
    cast_product(a.1, b.1);
    assert(u*v > 0real) by (nonlinear_arith) requires u > 0real, v > 0real;
    assert((x*v+y*u)/(u*v) == x/u+y/v) by (nonlinear_arith)
        requires u > 0real, v > 0real;
    assert((x*y)/(u*v) == (x/u)*(y/v)) by (nonlinear_arith)
        requires u > 0real, v > 0real;
}

proof fn lemma_div_value(a: (int,int), b: (int,int), c: (int,int))
    requires a.1 > 0, b.1 > 0, c.1 > 0, b.0 != 0,
        c.0*b.0*a.1 == a.0*b.1*c.1,
    ensures lra_rat_value(c) == lra_rat_value(a) / lra_rat_value(b),
{
    cast_product(c.0, b.0);
    cast_product(c.0*b.0, a.1);
    cast_product(a.0, b.1);
    cast_product(a.0*b.1, c.1);
    let x = a.0 as real;
    let u = a.1 as real;
    let y = b.0 as real;
    let v = b.1 as real;
    let z = c.0 as real;
    let w = c.1 as real;
    assert(z/w == (x/u)/(y/v)) by (nonlinear_arith)
        requires u > 0real, v > 0real, w > 0real, y != 0real, z*y*u == x*v*w;
}

fn real_mul(a: &ExactRat, b: &ExactRat) -> (c: ExactRat)
    requires a.wf(), b.wf(),
    ensures c.wf(), rv(c) == rv(*a) * rv(*b),
{
    let c = a.mul(b);
    proof {
        lemma_fraction_arith(a.view_rat(),b.view_rat());
        lemma_real_fraction_order(c.view_rat(), rat_mul(a.view_rat(),b.view_rat()));
    }
    c
}

fn real_add(a: &ExactRat, b: &ExactRat) -> (c: ExactRat)
    requires a.wf(), b.wf(),
    ensures c.wf(), rv(c) == rv(*a) + rv(*b),
{
    let c = a.add(b);
    proof {
        lemma_fraction_arith(a.view_rat(),b.view_rat());
        lemma_real_fraction_order(c.view_rat(), rat_add(a.view_rat(),b.view_rat()));
    }
    c
}

fn real_neg(a: &ExactRat) -> (c: ExactRat)
    requires a.wf(),
    ensures c.wf(), rv(c) == -rv(*a),
{
    let c = a.neg();
    proof {
        lemma_real_fraction_order(c.view_rat(), rat_neg(a.view_rat()));
        let x = a.view_rat().0 as real;
        let d = a.view_rat().1 as real;
        assert((-x)/d == -(x/d)) by (nonlinear_arith) requires d > 0real;
    }
    c
}

fn real_abs(a: &ExactRat) -> (c: ExactRat)
    requires a.wf(),
    ensures c.wf(), rv(c) == tail_abs(rv(*a)),
{
    proof { lemma_real_int(0); lemma_real_fraction_order(rat_zero(),a.view_rat()); }
    if a.is_positive() { a.clone_rat() } else { real_neg(a) }
}

proof fn lemma_real_int(n: int)
    ensures lra_rat_value((n, 1)) == n as real,
{
    assert(n as real / 1real == n as real) by (nonlinear_arith);
}

proof fn product_range(xl: real, x: real, xh: real, yl: real, y: real, yh: real, l: real, h: real)
    requires
        xl <= x <= xh, yl <= y <= yh,
        l <= xl*yl <= h, l <= xl*yh <= h,
        l <= xh*yl <= h, l <= xh*yh <= h,
    ensures l <= x*y <= h,
{
    assert(l <= x*y <= h) by (nonlinear_arith)
        requires xl <= x <= xh, yl <= y <= yh,
            l <= xl*yl <= h, l <= xl*yh <= h, l <= xh*yl <= h, l <= xh*yh <= h;
}

fn order_pair<'a>(a: &'a ExactRat, b: &'a ExactRat) -> (p: (&'a ExactRat,&'a ExactRat))
    requires a.wf(), b.wf(),
    ensures p.0.wf(), p.1.wf(),
        rv(*p.0) <= rv(*a) <= rv(*p.1), rv(*p.0) <= rv(*b) <= rv(*p.1),
{
    proof { lemma_rat_real_order(*a,*b); }
    if a.lt_rat(b) { (a,b) } else { (b,a) }
}

// Each Horner step encloses all products on the rectangle by its four corners.
fn eval_poly_interval(poly: &UniPolyRat, lo: &ExactRat, hi: &ExactRat) -> (bounds: (ExactRat,ExactRat))
    requires tail_coeffs_wf(poly.coeffs@), lo.wf(), hi.wf(),
    ensures
        bounds.0.wf(), bounds.1.wf(),
        forall|z: real| rv(*lo) <= z <= rv(*hi) ==>
            rv(bounds.0) <= #[trigger] nra_eval_poly_spec(poly.coeffs@,z) <= rv(bounds.1),
{
    let ghost cs = poly.coeffs@;
    let mut i = poly.coeffs.len();
    let mut low = ExactRat::zero();
    let mut high = ExactRat::zero();
    proof { lemma_real_int(0); }
    while i > 0
        invariant
            tail_coeffs_wf(cs), cs == poly.coeffs@, i <= cs.len(),
            lo.wf(), hi.wf(), low.wf(), high.wf(),
            forall|z: real| rv(*lo) <= z <= rv(*hi) ==>
                rv(low) <= #[trigger] nra_eval_poly_spec(cs.skip(i as int),z) <= rv(high),
        decreases i,
    {
        let ghost t = cs.skip(i as int);
        i -= 1;
        let ghost s = cs.skip(i as int);
        let c = &poly.coeffs[i];
        assert(c.wf());
        let a = real_mul(lo,&low);
        let b = real_mul(lo,&high);
        let d = real_mul(hi,&low);
        let e = real_mul(hi,&high);
        let (l1,h1) = order_pair(&a,&b);
        let (l2,h2) = order_pair(&d,&e);
        let (l,_) = order_pair(l1,l2);
        let (_,h) = order_pair(h1,h2);
        proof {
            assert(s.drop_first() =~= t);
            assert(s[0] == *c);
            assert forall|z: real| rv(*lo) <= z <= rv(*hi) implies
                rv(*c) + rv(*l) <= #[trigger] nra_eval_poly_spec(s,z) <= rv(*c) + rv(*h) by {
                product_range(rv(*lo),z,rv(*hi),rv(low),nra_eval_poly_spec(t,z),rv(high),rv(*l),rv(*h));
            }
        }
        low = real_add(c,l);
        high = real_add(c,h);
    }
    assert(cs.skip(0) =~= cs);
    (low,high)
}

spec fn comparison_truth(op: CmpOp, v: real) -> bool {
    cmp_holds_sign_spec(op, if v < 0real { Sign3::Neg }
        else if v == 0real { Sign3::Zero } else { Sign3::Pos })
}

fn eval_atom3(op: CmpOp, lo: &ExactRat, hi: &ExactRat) -> (value: IntervalBool3)
    requires lo.wf(), hi.wf(),
    ensures forall|v: real| rv(*lo) <= v <= rv(*hi) ==>
        kleene3_consistent_spec(value, #[trigger] comparison_truth(op,v)),
{
    proof {
        lemma_real_int(0);
        lemma_real_fraction_order(lo.view_rat(),rat_zero());
        lemma_real_fraction_order(hi.view_rat(),rat_zero());
        lemma_real_fraction_order(rat_zero(),lo.view_rat());
        lemma_real_fraction_order(rat_zero(),hi.view_rat());
    }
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

// The exact solver and the interval filter share the same Horner semantics
// and Cauchy bound. Invalid coefficient payloads must propagate unchanged.
impl UniPolyRat {
    pub fn eval_rat(&self, x: &ExactRat) -> (res: ExactRat)
        ensures
            (forall|i: int| 0 <= i < self.coeffs@.len() ==> (#[trigger] self.coeffs@[i]).wf())
                ==> if x.wf() {
                    res.wf() && lra_rat_value(res.view_rat())
                        == nra_eval_poly_spec(self.coeffs@, lra_rat_value(x.view_rat()))
                } else { res == *x },
    {
        if let Some(bad) = self.first_malformed_coeff() {
            return bad;
        }
        if !exact_rat_is_wf(x) { return x.clone_rat(); }
        eval_at_point(self, x)
    }

    /// At and beyond this bound, signs agree with the leading term's sign
    /// at the evaluation point. On the negative tail, odd degrees reverse the sign
    /// of the leading coefficient.
    /// Returns the first malformed coefficient if the polynomial is invalid.
    pub fn cauchy_bound(&self) -> (b: ExactRat)
        ensures
            (forall|i: int| 0 <= i < self.coeffs@.len() ==> (#[trigger] self.coeffs@[i]).wf()) ==> {
                &&& b.wf()
                &&& lra_rat_value(b.view_rat()) >= 1real
                &&& forall|z: real| z >= lra_rat_value(b.view_rat()) || z <= -lra_rat_value(b.view_rat()) ==> {
                    let v = #[trigger] nra_eval_poly_spec(self.coeffs@, z);
                    nra_tail_sign_poly_spec(self.coeffs@, z > 0real) ==
                        if v < 0real { Sign3::Neg } else if v == 0real { Sign3::Zero } else { Sign3::Pos }
                }
            },
    {
        if let Some(bad) = self.first_malformed_coeff() {
            return bad;
        }
        let b = poly_radius(self);
        proof {
            let cs = self.coeffs@;
            lemma_poly_tail(cs, true, 0real);
            assert forall|z: real| z >= rv(b) || z <= -rv(b) implies {
                let v = #[trigger] nra_eval_poly_spec(cs,z);
                nra_tail_sign_poly_spec(cs, z > 0real) ==
                    if v < 0real { Sign3::Neg } else if v == 0real { Sign3::Zero } else { Sign3::Pos }
            } by {
                lemma_poly_tail(cs, z > 0real, z);
            }
        }
        b
    }
}

fn eval_at_point(poly: &UniPolyRat, x: &ExactRat) -> (res: ExactRat)
    requires tail_coeffs_wf(poly.coeffs@), x.wf(),
    ensures res.wf(), rv(res) == nra_eval_poly_spec(poly.coeffs@, rv(*x)),
{
    let ghost cs = poly.coeffs@;
    let mut i = poly.coeffs.len();
    let mut acc = ExactRat::zero();
    proof { lemma_real_int(0); }
    while i > 0
        invariant
            cs == poly.coeffs@, i <= cs.len(), tail_coeffs_wf(cs),
            x.wf(), acc.wf(), rv(acc) == nra_eval_poly_spec(cs.skip(i as int), rv(*x)),
        decreases i,
    {
        let ghost suffix = cs.skip(i as int);
        i -= 1;
        let c = &poly.coeffs[i];
        assert(c.wf());
        assert(cs.skip(i as int).drop_first() =~= suffix);
        assert(cs.skip(i as int)[0] == *c);
        acc = real_add(&real_mul(x,&acc), c);
    }
    assert(cs.skip(0) =~= cs);
    acc
}

fn poly_radius(poly: &UniPolyRat) -> (bound: ExactRat)
    requires tail_coeffs_wf(poly.coeffs@),
    ensures bound.wf(), rv(bound) == poly_tail_radius(poly.coeffs@),
{
    let ghost cs = poly.coeffs@;
    let mut i = poly.coeffs.len();
    let mut leading = ExactRat::zero();
    let mut max_ratio = ExactRat::zero();
    let mut nonconstant = false;
    proof {
        lemma_real_int(0);
        lemma_real_int(1);
        lemma_real_int(2);
        lemma_real_fraction_order(leading.view_rat(),rat_zero());
    }
    while i > 0
        invariant
            tail_coeffs_wf(cs),
            cs == poly.coeffs@, i <= cs.len(),
            leading.wf(), max_ratio.wf(), rv(max_ratio) >= 0real,
            nonconstant == (nra_trim_coeffs_spec(cs.skip(i as int)).len() > 1),
            !nonconstant ==> rv(max_ratio) == 0real,
            (if nonconstant { 2real + rv(max_ratio) } else { 1real })
                == poly_tail_radius(cs.skip(i as int)),
            nra_trim_coeffs_spec(cs.skip(i as int)).len() == 0 <==> rv(leading) == 0real,
            rv(leading) != 0real ==> rv(leading) == tail_margin(cs.skip(i as int)),
            rv(leading) >= 0real,
            lra_rat_value((2,1)) == 2real,
        decreases i,
    {
        let ghost t = cs.skip(i as int);
        i -= 1;
        let ghost s = cs.skip(i as int);
        let c = &poly.coeffs[i];
        proof {
            assert(s.drop_first() =~= t);
            assert(s[0] == *c);
            assert(c.wf());
            tail_coeff_sign(c.view_rat());
            tail_coeff_sign(leading.view_rat());
        }
        if leading.is_zero() {
            if !c.is_zero() {
                if i == 0 {
                    // A nonzero constant needs no leading coefficient magnitude.
                    proof {
                        assert(s =~= cs);
                        assert(nra_trim_coeffs_spec(s.drop_first()).len() == 0);
                        assert(poly_tail_radius(cs) == 1real);
                        lemma_real_int(1);
                    }
                    return ExactRat::from_i64(1);
                }
                leading = real_abs(c);
                assert(nra_trim_coeffs_spec(s).last() == *c);
            }
            proof {
                if t.len() > 0 { assert(nra_trim_coeffs_spec(t.drop_first()).len() == 0); }
                assert(poly_tail_radius(t) == 1real);
            }
        } else {
            assert(nra_trim_coeffs_spec(s).last() == nra_trim_coeffs_spec(t).last());
            nonconstant = true;
            if !c.is_zero() {
                let magnitude = real_abs(c);
                let ratio = magnitude.div_checked(&leading).unwrap();
                proof {
                    lemma_div_value(magnitude.view_rat(),leading.view_rat(),ratio.view_rat());
                    lemma_rat_real_order(max_ratio,ratio);
                    let a = rv(magnitude);
                    let d = rv(leading);
                    assert(a/d >= 0real) by (nonlinear_arith) requires a >= 0real, d > 0real;
                }
                if max_ratio.lt_rat(&ratio) { max_ratio = ratio; }
            } else {
                proof {
                    let d = rv(leading);
                    assert(0real/d == 0real) by (nonlinear_arith) requires d > 0real;
                }
            }
        }
    }
    assert(cs.skip(0) =~= cs);
    if nonconstant {
        real_add(&max_ratio, &ExactRat::from_i64(2))
    } else {
        ExactRat::from_i64(1)
    }
}

spec fn pending_radius(work: Seq<&BoolNRA>, radius: real) -> real
    decreases work.len(),
{
    if work.len() == 0 { radius } else {
        pending_radius(work.drop_last(), larger(radius, formula_tail_radius(*work.last())))
    }
}

spec fn pending_size(work: Seq<&BoolNRA>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 } else { pending_size(work.drop_last()) + tail_weight(*work.last()) }
}

spec fn pending_wf(work: Seq<&BoolNRA>) -> bool
    decreases work.len(),
{
    work.len() == 0 || (pending_wf(work.drop_last()) && bool_nra_wf_spec(*work.last()))
}

proof fn radius_push(work: Seq<&BoolNRA>, p: &BoolNRA)
    ensures work.push(p).drop_last() == work, work.push(p).last() == p,
{
    assert(work.push(p).drop_last() =~= work);
}

fn cauchy_bound(phi: &BoolNRA) -> (res: ExactRat)
    requires bool_nra_wf_spec(*phi),
    ensures res.wf(), rv(res) >= formula_tail_radius(*phi), rv(res) >= 1real,
{
    let mut bound = ExactRat::from_i64(1);
    let mut work = Vec::new();
    proof { lemma_real_int(1); radius_push(work@,phi); }
    work.push(phi);
    proof { reveal_with_fuel(pending_radius, 2); reveal_with_fuel(pending_wf, 2); }
    while work.len() > 0
        invariant
            bound.wf(), rv(bound) >= 1real, pending_wf(work@),
            pending_radius(work@,rv(bound)) >= formula_tail_radius(*phi),
        decreases pending_size(work@),
    {
        let ghost prev = work@;
        let node = work.pop().unwrap();
        assert(work@ == prev.drop_last());
        assert(node == prev.last());
        match node {
            BoolNRA::Guard(_) => {},
            BoolNRA::Atom { poly, .. } => {
                let candidate = poly_radius(poly);
                proof { lemma_rat_real_order(bound, candidate); }
                if bound.lt_rat(&candidate) { bound = candidate; }
            },
            BoolNRA::Neg(p) => {
                proof { radius_push(work@,&**p); }
                work.push(&**p);
            },
            BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
                proof {
                    radius_push(work@,&**p);
                    radius_push(work@.push(&**p),&**q);
                    reveal_with_fuel(pending_radius, 3);
                    reveal_with_fuel(pending_size, 3);
                    reveal_with_fuel(pending_wf, 3);
                }
                work.push(&**p);
                work.push(&**q);
            },
        }
    }
    bound
}

// The first operand is kept as a ghost reference while its sibling is
// evaluated. At runtime a return frame needs just the three-valued result.
enum RangeFrame<'a> {
    Neg,
    First(bool, &'a BoolNRA),
    Second(bool, Ghost<spec_fn(real) -> bool>, IntervalBool3),
}

spec fn range_stack_value(stack: Seq<RangeFrame>, value: bool, z: real) -> bool
    decreases stack.len(),
{
    if stack.len() == 0 { value } else {
        let v = match stack.last() {
            RangeFrame::Neg => !value,
            RangeFrame::First(and, q) =>
                if and { value && bool_nra_eval_spec(*q,z) } else { value || bool_nra_eval_spec(*q,z) },
            RangeFrame::Second(and, p, _) =>
                if and { (p@)(z) && value } else { (p@)(z) || value },
        };
        range_stack_value(stack.drop_last(),v,z)
    }
}

spec fn range_stack_wf(stack: Seq<RangeFrame>, lo: real, hi: real) -> bool
    decreases stack.len(),
{
    stack.len() == 0 || (range_stack_wf(stack.drop_last(),lo,hi) && match stack.last() {
        RangeFrame::Neg => true,
        RangeFrame::First(_, q) => bool_nra_wf_spec(*q),
        RangeFrame::Second(_, p, a) => forall|z: real| lo <= z <= hi ==>
            kleene3_consistent_spec(a, #[trigger] (p@)(z)),
    })
}

spec fn range_stack_size(stack: Seq<RangeFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 } else {
        range_stack_size(stack.drop_last()) + match stack.last() {
            RangeFrame::First(_, q) => 2 + range_weight(*q),
            _ => 1nat,
        }
    }
}

spec fn range_weight(phi: BoolNRA) -> nat
    decreases phi,
{
    match phi {
        BoolNRA::Neg(p) => 2 + range_weight(*p),
        BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => 3 + range_weight(*p) + range_weight(*q),
        _ => 1,
    }
}

proof fn range_push(stack: Seq<RangeFrame>, frame: RangeFrame)
    ensures stack.push(frame).drop_last() == stack, stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn eval_range(phi: &BoolNRA, lo: &ExactRat, hi: &ExactRat) -> (res: IntervalBool3)
    requires bool_nra_wf_spec(*phi), lo.wf(), hi.wf(),
    ensures forall|z: real| rv(*lo) <= z <= rv(*hi) ==>
        kleene3_consistent_spec(res, #[trigger] bool_nra_eval_spec(*phi,z)),
{
    let mut stack: Vec<RangeFrame> = Vec::new();
    let mut next = Some(phi);
    let mut value = IntervalBool3::Unknown;
    let ghost mut current = |z: real| bool_nra_eval_spec(*phi,z);
    loop
        invariant
            lo.wf(), hi.wf(),
            next.is_some() ==> bool_nra_wf_spec(*next.unwrap()),
            range_stack_wf(stack@,rv(*lo),rv(*hi)),
            forall|z: real| rv(*lo) <= z <= rv(*hi) ==>
                range_stack_value(stack@,current(z),z) == #[trigger] bool_nra_eval_spec(*phi,z),
            forall|z: real| rv(*lo) <= z <= rv(*hi) ==> match next {
                Some(node) => #[trigger] current(z) == bool_nra_eval_spec(*node,z),
                None => kleene3_consistent_spec(value, current(z)),
            },
        decreases range_stack_size(stack@) + match next {
            Some(node) => range_weight(*node),
            None => 0nat,
        },
    {
        if let Some(node) = next {
            next = None;
            match node {
                BoolNRA::Guard(b) => {
                    value = if *b { IntervalBool3::CertTrue } else { IntervalBool3::CertFalse };
                },
                BoolNRA::Atom { poly, op } => {
                    let (l,h) = eval_poly_interval(poly,lo,hi);
                    value = eval_atom3(*op,&l,&h);
                    assert forall|z: real| rv(*lo) <= z <= rv(*hi) implies
                        kleene3_consistent_spec(value, #[trigger] current(z)) by {
                        let v = nra_eval_poly_spec(poly.coeffs@,z);
                        assert(comparison_truth(*op,v) == current(z));
                    }
                },
                BoolNRA::Neg(p) => {
                    proof { range_push(stack@, RangeFrame::Neg); }
                    stack.push(RangeFrame::Neg);
                    next = Some(&**p);
                    proof { current = |z: real| bool_nra_eval_spec(**p,z); }
                },
                BoolNRA::Conj(p,q) | BoolNRA::Disj(p,q) => {
                    let and = matches!(node, BoolNRA::Conj(..));
                    proof { range_push(stack@, RangeFrame::First(and,&**q)); }
                    stack.push(RangeFrame::First(and,q));
                    next = Some(&**p);
                    proof { current = |z: real| bool_nra_eval_spec(**p,z); }
                },
            }
        } else if stack.len() == 0 {
            return value;
        } else {
            let ghost prev = stack@;
            let ghost operand = current;
            let frame = stack.pop().unwrap();
            assert(stack@ == prev.drop_last());
            assert(frame == prev.last());
            match frame {
                RangeFrame::Neg => {
                    value = not3(value);
                    proof { current = |z: real| !operand(z); }
                },
                RangeFrame::First(and,q) => {
                    proof { range_push(stack@, RangeFrame::Second(and,Ghost(current),value)); }
                    stack.push(RangeFrame::Second(and,Ghost(current),value));
                    next = Some(q);
                    proof { current = |z: real| bool_nra_eval_spec(*q,z); }
                },
                RangeFrame::Second(and,_p,left) => {
                    value = if and { and3(left,value) } else { or3(left,value) };
                    proof {
                        current = |z: real| if and { (_p@)(z) && operand(z) } else { (_p@)(z) || operand(z) };
                    }
                },
            }
        }
    }
}

fn grid_wf(grid: &[(ExactRat,ExactRat)]) -> (ok: bool)
    ensures ok == grid_intervals_wf_spec(grid@),
{
    let mut i = 0;
    while i < grid.len()
        invariant
            i <= grid@.len(),
            forall|j: int| 0 <= j < i ==> {
                let (lo,hi) = #[trigger] grid@[j];
                lo.wf() && hi.wf() && rat_le(lo.view_rat(),hi.view_rat())
            },
        decreases grid@.len() - i,
    {
        let (lo,hi) = &grid[i];
        if !exact_rat_is_wf(lo) || !exact_rat_is_wf(hi) || !lo.le_rat(hi) {
            assert(!grid_intervals_wf_spec(grid@)) by { assert(grid@[i as int] == (*lo,*hi)); }
            return false;
        }
        i += 1;
    }
    true
}

spec fn cell_false(phi: BoolNRA, cell: (ExactRat,ExactRat)) -> bool {
    forall|z: real| rv(cell.0) <= z <= rv(cell.1) ==> !#[trigger] bool_nra_eval_spec(phi,z)
}

proof fn no_point(phi: BoolNRA, grid: Seq<(ExactRat,ExactRat)>, radius: real)
    requires
        bool_nra_wf_spec(phi),
        !tail_sign_spec(phi,true), !tail_sign_spec(phi,false),
        formula_tail_radius(phi) <= radius,
        forall|i: int| 0 <= i < grid.len() ==> cell_false(phi,#[trigger] grid[i]),
        forall|z: real| -radius <= z <= radius ==> #[trigger] grid_contains_real(grid,z),
    ensures !nra_decide_1_spec(phi),
{
    assert forall|z: real| !#[trigger] bool_nra_eval_spec(phi,z) by {
        if z < -radius {
            lemma_formula_tail(phi,false,z);
        } else if z > radius {
            lemma_formula_tail(phi,true,z);
        } else {
            assert(grid_contains_real(grid,z));
            let i = choose|i: int| 0 <= i < grid.len()
                && rv((#[trigger] grid[i]).0) <= z <= rv(grid[i].1);
            assert(cell_false(phi,grid[i]));
        }
    }
}

spec fn grid_contains_real(grid: Seq<(ExactRat, ExactRat)>, z: real) -> bool {
    exists|i: int| 0 <= i < grid.len()
        && rv((#[trigger] grid[i]).0) <= z <= rv(grid[i].1)
}

proof fn lemma_grid_extend_frontier(
    grid: Seq<(ExactRat, ExactRat)>, index: int, lo: real, frontier: real,
)
    requires
        0 <= index < grid.len(),
        lo <= frontier,
        rv(grid[index].0) <= frontier <= rv(grid[index].1),
        lo < frontier ==> forall|z: real| lo <= z <= frontier ==> #[trigger] grid_contains_real(grid, z),
    ensures
        lo < rv(grid[index].1) ==> forall|z: real|
            lo <= z <= rv(grid[index].1) ==> #[trigger] grid_contains_real(grid, z),
{
    if lo < rv(grid[index].1) {
        assert forall|z: real| lo <= z <= rv(grid[index].1)
            implies #[trigger] grid_contains_real(grid, z) by {
            if lo < frontier && z <= frontier {
                assert(grid_contains_real(grid, z));
            } else {
                assert(rv(grid[index].0) <= z <= rv(grid[index].1));
            }
        }
    }
}

fn covers_box_rat(grid: &[(ExactRat, ExactRat)], lo: &ExactRat, hi: &ExactRat) -> (covered: bool)
    requires
        grid_intervals_wf_spec(grid@),
        lo.wf(),
        hi.wf(),
        rv(*lo) < rv(*hi),
    ensures
        covered ==> forall|z: real| rv(*lo) <= z <= rv(*hi) ==> #[trigger] grid_contains_real(grid@, z),
{
    // Sort only by the start of each interval. For equal starts, the
    // frontier after the group is the maximum of the same end points.
    let mut starts = Vec::<ExactRat>::with_capacity(grid.len());
    let mut p: usize = 0;
    while p < grid.len()
        invariant
            p <= grid@.len(),
            starts@.len() == p,
            grid_intervals_wf_spec(grid@),
            forall|i: int| 0 <= i < starts@.len() ==> (#[trigger] starts@[i]) == grid@[i].0,
        decreases grid@.len() - p,
    {
        starts.push(grid[p].0.clone_rat());
        p += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < starts@.len() implies (#[trigger] starts@[i]).wf() by {
            assert(starts@[i] == grid@[i].0);
            assert(grid@[i].0.wf());
        }
    }
    let order = crate::rqc::sorted_root_indices(starts.as_slice());
    let n = order.len();
    let mut p: usize = 0;
    let mut frontier = lo;
    while p < n
        invariant
            n == order@.len() == grid@.len(),
            p <= n,
            forall|i: int| 0 <= i < order@.len() ==> (#[trigger] order@[i]) < grid@.len(),
            grid_intervals_wf_spec(grid@),
            lo.wf(),
            hi.wf(),
            frontier.wf(),
            rv(*lo) < rv(*hi),
            rv(*lo) <= rv(*frontier),
            rv(*lo) < rv(*frontier) ==> forall|z: real|
                rv(*lo) <= z <= rv(*frontier) ==> #[trigger] grid_contains_real(grid@, z),
        decreases n - p,
    {
        let i = order[p];
        assert(i < grid@.len());
        let (start, end) = &grid[i];
        assert(start.wf() && end.wf());
        if frontier.lt_rat(start) {
            break;
        }
        if frontier.le_rat(end) {
            proof {
                lemma_rat_real_order(*frontier, *start);
                lemma_rat_real_order(*frontier, *end);
                lemma_grid_extend_frontier(grid@, i as int, rv(*lo), rv(*frontier));
            }
            frontier = end;
            if hi.le_rat(frontier) {
                proof {
                    lemma_rat_real_order(*hi, *frontier);
                    assert forall|z: real| rv(*lo) <= z <= rv(*hi)
                        implies #[trigger] grid_contains_real(grid@, z) by {
                        assert(rv(*lo) < rv(*frontier));
                        assert(rv(*lo) <= z <= rv(*frontier));
                    }
                }
                return true;
            }
        }
        p += 1;
    }
    false
}

/// Exact Boolean evaluation of `phi` on the unbounded asymptotic tail
/// (`+∞` when `positive_inf == true`, `-∞` when `positive_inf == false`)
/// (`CRV.evalTailSignPos` / `CRV.evalTailSignNeg`).
pub fn tail_sign_at_inf(phi: &BoolNRA, positive_inf: bool) -> (res: Result<bool, NraEvalError>)
    ensures
        bool_nra_wf_spec(*phi) ==> match res {
            Ok(b) => b == tail_sign_spec(*phi, positive_inf)
                && tail_sign_implies_exists_spec(*phi, positive_inf),
            Err(_) => false,
        },
{
    if !phi.is_wf() {
        return Err(NraEvalError::Compile(CompileError::MalformedInterval));
    }
    proof { lemma_tail_witness(*phi, positive_inf); }
    Ok(eval_tail(phi, positive_inf))
}

/// A true unbounded tail gives a shared real witness for the whole formula.
pub(crate) fn has_tail_witness(phi: &BoolNRA) -> (found: bool)
    requires bool_nra_wf_spec(*phi),
    ensures
        found == (tail_sign_spec(*phi, true) || tail_sign_spec(*phi, false)),
        found ==> nra_decide_1_spec(*phi),
{
    let found = eval_tail(phi, true) || eval_tail(phi, false);
    proof {
        lemma_tail_witness(*phi, true);
        lemma_tail_witness(*phi, false);
    }
    found
}

/// Certified software 1D NRA filter checking Cauchy tails and outward-interval
/// witness/coverage on `grid` (`CRV.filterBoolNRA`).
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
    if !phi.is_wf() || !grid_wf(grid) {
        return Err(malformed_interval());
    }
    if has_tail_witness(phi) {
        return Ok(NraFilterVerdict::DefiniteTrue);
    }
    let bound = cauchy_bound(phi);
    let mut all_false = true;
    let mut i = 0;
    while i < grid.len()
        invariant
            bool_nra_wf_spec(*phi), grid_intervals_wf_spec(grid@),
            i <= grid@.len(),
            all_false ==> forall|j: int| 0 <= j < i ==> cell_false(*phi,#[trigger] grid@[j]),
        decreases grid@.len() - i,
    {
        let (lo,hi) = &grid[i];
        assert(lo.wf() && hi.wf());
        match eval_range(phi,lo,hi) {
            IntervalBool3::CertTrue => {
                proof {
                    lemma_rat_real_order(*lo,*hi);
                    assert(bool_nra_eval_spec(*phi,rv(*lo)));
                    assert(exists|z: real| bool_nra_eval_spec(*phi,z));
                }
                return Ok(NraFilterVerdict::DefiniteTrue);
            },
            IntervalBool3::CertFalse => {
                assert(cell_false(*phi,grid@[i as int]));
            },
            IntervalBool3::Unknown => all_false = false,
        }
        i += 1;
    }
    if all_false && covers_box_rat(grid,&real_neg(&bound),&bound) {
        proof { no_point(*phi,grid@,rv(bound)); }
        Ok(NraFilterVerdict::DefiniteFalse)
    } else {
        Ok(NraFilterVerdict::Unknown)
    }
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

fn malformed_interval() -> NraEvalError {
    NraEvalError::Compile(CompileError::MalformedInterval)
}

} // verus!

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
    fn rational_cauchy_bound_and_unsorted_tied_grid() {
        let q = |n, d| ExactRat::new(n, d);
        let poly = UniPolyRat {
            coeffs: vec![q(-1, 2), rat(0), q(-1, 3), rat(0), rat(0)],
        };
        let expected = q(7, 2);
        assert!(poly_radius(&poly).eq_rat(&expected));
        assert!(poly.cauchy_bound().eq_rat(&expected));
        let phi = BoolNRA::Atom { poly, op: CmpOp::Gt };
        let grid = [
            (rat(0), q(7, 2)),
            (q(-7, 2), rat(-1)),
            (q(-7, 2), rat(0)),
        ];
        assert_eq!(filter_bool_nra_software(&phi, &grid), Ok(DefiniteFalse));
        assert_eq!(filter_bool_nra_software(&phi, &grid[..2]), Ok(Unknown));
    }

    #[test]
    fn interval_stack_combines_unknown_with_decisive_sibling() {
        let uncertain = || atom(&[-1, 0, 1], CmpOp::Eq);
        let positive = || atom(&[-4, 0, 1], CmpOp::Lt);
        let and = BoolNRA::Conj(Box::new(uncertain()), Box::new(BoolNRA::Guard(false)));
        let or = BoolNRA::Disj(Box::new(uncertain()), Box::new(positive()));
        assert_eq!(filter_bool_nra_software(&and, &[interval(-3, 3)]), Ok(DefiniteFalse));
        assert_eq!(filter_bool_nra_software(&or, &[interval(0, 0)]), Ok(DefiniteTrue));
        let near = [interval(-1, 1)];
        assert_eq!(filter_bool_nra_software(&uncertain(), &near), Ok(Unknown));
        assert_eq!(filter_bool_nra_software(&or, &near), Ok(DefiniteTrue));
    }

    #[test]
    fn exact_samples_agree_with_tails_for_sparse_and_constant_polynomials() {
        for degree in [0, 1, 2, 31, 32] {
            for sign in [-1, 1] {
                let mut coeffs = vec![rat(0); degree + 3];
                coeffs[0] = ExactRat::new(7, 3);
                coeffs[degree] = ExactRat::new(sign, 5);
                let poly = UniPolyRat { coeffs };
                let radius = poly.cauchy_bound();
                for op in [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge] {
                    let phi = BoolNRA::Atom { poly: poly.clone(), op };
                    for (pos, z) in [(true, radius.clone()), (false, radius.neg())] {
                        assert_eq!(tail_sign_at_inf(&phi, pos).ok(), phi.eval_rat(&z));
                    }
                }
            }
        }
        let malformed = ExactRat::Small { num: 13, den: 0 };
        let invalid = UniPolyRat { coeffs: vec![rat(1), malformed, rat(0)] };
        for result in [invalid.eval_rat(&rat(0)), invalid.cauchy_bound()] {
            assert!(matches!(result, ExactRat::Small { num: 13, den: 0 }));
        }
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
