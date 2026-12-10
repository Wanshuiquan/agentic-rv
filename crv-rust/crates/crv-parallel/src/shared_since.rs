//! Incremental online monitors for 1D convex shared-witness `Since` (`Q-CROSS` / `algorithm/08` §1):
//! - `bounds_nonempty` (natively Verus-verified rational intersection emptiness check)
//! - Algorithm 1A: `OneSidedSharedSinceDeque` (`CrvBlock4/SharedSince.lean`, amortized `O(1)`)
//! - Algorithm 1B: `TwoSidedSharedSince` (`CrvBlock4/SharedSince.lean`, amortized `O(log |W|)` under `id_high_water >> |W|`, dense rebase `O(|W| log |W|)`, strict `O(|W|)` memory)

use std::cmp::{Ordering, Reverse};
use std::collections::{BinaryHeap, VecDeque};

use vstd::prelude::*;

use crv_core::interval::Interval;
use crv_core::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crv_core::num::{
    rat_add, rat_eq, rat_le, rat_lt, rat_mid, rat_neg, rat_sub, rat_wf, rat_zero,
};
use crv_core::rqc::{LowerBound, UpperBound};

use crate::online::QueueVec;
#[cfg(verus_keep_ghost)]
use crate::online::qv_lower_seq;

/// Unified online step-by-step incremental monitor trait (`algorithm/08` §5.1).
pub trait OnlineStepMonitor<In> {
    fn step(&mut self, input: &In) -> bool;
    fn active_len(&self) -> usize;
}

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OneSidedInputError {
    InvertedAlphaInterval,
    InvertedBetaInterval,
    AlphaFiniteUpper,
    BetaFiniteUpper,
    AlphaFiniteLower,
    BetaFiniteLower,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TwoSidedStepError {
    StepIdOverflow,
}

/// Per-event constraints induced by `exists x in R. (alpha(x) S_I beta(x))` (`CrvBlock4.SharedSinceInput`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct SharedSinceInput {
    pub ts: ExactRat,
    pub alpha_guard: bool,
    pub alpha_lo: Option<LowerBound>,
    pub alpha_hi: Option<UpperBound>,
    pub beta_guard: bool,
    pub beta_lo: Option<LowerBound>,
    pub beta_hi: Option<UpperBound>,
}

/// Exact lower-half-line input for Algorithm 1A (`OneSidedSharedSinceDeque`).
/// Structurally omits `alpha_hi` and `beta_hi` so finite per-event upper bounds cannot be silently ignored.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct OneSidedLowerInput {
    pub ts: ExactRat,
    pub alpha_guard: bool,
    pub alpha_lo: Option<LowerBound>,
    pub beta_guard: bool,
    pub beta_lo: Option<LowerBound>,
}

/// Exact symmetric upper-half-line input for `OneSidedUpperSharedSinceDeque`.
/// Structurally omits `alpha_lo` and `beta_lo`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct OneSidedUpperInput {
    pub ts: ExactRat,
    pub alpha_guard: bool,
    pub alpha_hi: Option<UpperBound>,
    pub beta_guard: bool,
    pub beta_hi: Option<UpperBound>,
}

pub open spec fn eff_lower_spec(opt: Option<LowerBound>) -> LowerBound {
    match opt {
        Some(l) => l,
        None => LowerBound::NegInf,
    }
}

pub open spec fn eff_upper_spec(opt: Option<UpperBound>) -> UpperBound {
    match opt {
        Some(u) => u,
        None => UpperBound::PosInf,
    }
}

pub open spec fn opt_upper_is_finite_spec(opt: Option<UpperBound>) -> bool {
    match opt {
        Some(UpperBound::Finite { .. }) => true,
        _ => false,
    }
}

pub open spec fn opt_lower_is_finite_spec(opt: Option<LowerBound>) -> bool {
    match opt {
        Some(LowerBound::Finite { .. }) => true,
        _ => false,
    }
}

pub open spec fn eff_alpha_lo_spec(e: SharedSinceInput) -> LowerBound {
    eff_lower_spec(e.alpha_lo)
}

pub open spec fn eff_alpha_hi_spec(e: SharedSinceInput) -> UpperBound {
    eff_upper_spec(e.alpha_hi)
}

pub open spec fn eff_beta_lo_spec(e: SharedSinceInput) -> LowerBound {
    eff_lower_spec(e.beta_lo)
}

pub open spec fn eff_beta_hi_spec(e: SharedSinceInput) -> UpperBound {
    eff_upper_spec(e.beta_hi)
}

pub open spec fn shared_since_input_wf(e: SharedSinceInput) -> bool {
    e.ts.wf()
        && eff_alpha_lo_spec(e).wf()
        && eff_alpha_hi_spec(e).wf()
        && eff_beta_lo_spec(e).wf()
        && eff_beta_hi_spec(e).wf()
}

pub open spec fn shared_since_hist_mono_spec(hist: Seq<SharedSinceInput>) -> bool {
    (forall|i: int| 0 <= i < hist.len() ==> shared_since_input_wf(#[trigger] hist[i]))
        && (forall|i: int, j: int|
            0 <= i < j < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
}

impl OneSidedLowerInput {
    pub open spec fn wf(&self) -> bool {
        self.ts.wf()
            && eff_lower_spec(self.alpha_lo).wf()
            && eff_lower_spec(self.beta_lo).wf()
    }

    pub open spec fn to_shared_spec(&self) -> SharedSinceInput {
        SharedSinceInput {
            ts: self.ts,
            alpha_guard: self.alpha_guard,
            alpha_lo: self.alpha_lo,
            alpha_hi: None,
            beta_guard: self.beta_guard,
            beta_lo: self.beta_lo,
            beta_hi: None,
        }
    }
}

impl OneSidedUpperInput {
    pub open spec fn wf(&self) -> bool {
        self.ts.wf()
            && eff_upper_spec(self.alpha_hi).wf()
            && eff_upper_spec(self.beta_hi).wf()
    }

    pub open spec fn to_shared_spec(&self) -> SharedSinceInput {
        SharedSinceInput {
            ts: self.ts,
            alpha_guard: self.alpha_guard,
            alpha_lo: None,
            alpha_hi: self.alpha_hi,
            beta_guard: self.beta_guard,
            beta_lo: None,
            beta_hi: self.beta_hi,
        }
    }
}

pub open spec fn one_sided_hist_mono_spec(hist: Seq<OneSidedLowerInput>) -> bool {
    (forall|i: int| 0 <= i < hist.len() ==> (#[trigger] hist[i]).wf())
        && (forall|i: int, j: int|
            0 <= i < j < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
}

pub open spec fn one_sided_upper_hist_mono_spec(hist: Seq<OneSidedUpperInput>) -> bool {
    (forall|i: int| 0 <= i < hist.len() ==> (#[trigger] hist[i]).wf())
        && (forall|i: int, j: int|
            0 <= i < j < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
}

pub open spec fn lower_hist_to_shared_spec(hist: Seq<OneSidedLowerInput>) -> Seq<SharedSinceInput> {
    Seq::new(hist.len(), |i: int| hist[i].to_shared_spec())
}

pub open spec fn upper_hist_to_shared_spec(hist: Seq<OneSidedUpperInput>) -> Seq<SharedSinceInput> {
    Seq::new(hist.len(), |i: int| hist[i].to_shared_spec())
}

pub open spec fn bounds_nonempty_spec(lo: LowerBound, hi: UpperBound) -> bool {
    match (lo, hi) {
        (LowerBound::NegInf, _) => true,
        (_, UpperBound::PosInf) => true,
        (LowerBound::Finite { val: l, strict: ls }, UpperBound::Finite { val: u, strict: us }) => {
            rat_lt(l.view_rat(), u.view_rat())
                || (rat_eq(l.view_rat(), u.view_rat()) && !ls && !us)
        }
    }
}

pub open spec fn max_lower_spec(a: LowerBound, b: LowerBound) -> LowerBound {
    if a.le_spec(&b) { b } else { a }
}

pub proof fn lemma_le_lower_refl(a: LowerBound)
    requires
        a.wf(),
    ensures
        a.le_spec(&a),
{
    match a {
        LowerBound::NegInf => {}
        LowerBound::Finite { val, strict: _ } => {
            ExactRat::lemma_rat_order_total(val.view_rat(), val.view_rat());
        }
    }
}

pub proof fn lemma_le_lower_total(a: LowerBound, b: LowerBound)
    requires
        a.wf(),
        b.wf(),
    ensures
        a.le_spec(&b) || b.le_spec(&a),
{
    match (a, b) {
        (LowerBound::NegInf, _) => {}
        (_, LowerBound::NegInf) => {}
        (LowerBound::Finite { val: va, strict: _ }, LowerBound::Finite { val: vb, strict: _ }) => {
            ExactRat::lemma_rat_order_total(va.view_rat(), vb.view_rat());
        }
    }
}

pub proof fn lemma_lower_satisfies_anti(l1: LowerBound, l2: LowerBound, x: (int, int))
    requires
        l1.wf(),
        l2.wf(),
        rat_wf(x),
        l1.le_spec(&l2),
        l2.satisfies_spec(x),
    ensures
        l1.satisfies_spec(x),
{
    match (l1, l2) {
        (LowerBound::NegInf, _) => {}
        (LowerBound::Finite { .. }, LowerBound::NegInf) => {}
        (LowerBound::Finite { val: v1, strict: s1 }, LowerBound::Finite { val: v2, strict: s2 }) => {
            if rat_lt(v1.view_rat(), v2.view_rat()) {
                if s2 {
                    ExactRat::lemma_rat_lt_trans(v1.view_rat(), v2.view_rat(), x);
                } else {
                    ExactRat::lemma_rat_lt_le_trans(v1.view_rat(), v2.view_rat(), x);
                }
            } else {
                assert(rat_eq(v1.view_rat(), v2.view_rat()) && (!s1 || s2));
                if s1 {
                    assert(s2);
                    ExactRat::lemma_rat_le_lt_trans(v1.view_rat(), v2.view_rat(), x);
                } else if s2 {
                    ExactRat::lemma_rat_le_lt_trans(v1.view_rat(), v2.view_rat(), x);
                } else {
                    ExactRat::lemma_rat_le_trans(v1.view_rat(), v2.view_rat(), x);
                }
            }
        }
    }
}

pub proof fn lemma_bounds_nonempty_iff_exists_rat(lo: LowerBound, hi: UpperBound)
    requires
        lo.wf(),
        hi.wf(),
    ensures
        bounds_nonempty_spec(lo, hi)
            <==> (exists|x: (int, int)| rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x)),
{
    if bounds_nonempty_spec(lo, hi) {
        match (lo, hi) {
            (LowerBound::NegInf, UpperBound::PosInf) => {
                let x = (0int, 1int);
                assert(rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x));
            }
            (LowerBound::NegInf, UpperBound::Finite { val: u, strict: _ }) => {
                let x = rat_sub(u.view_rat(), (1int, 1int));
                assert(rat_wf(x)) by (nonlinear_arith)
                    requires u.view_rat().1 > 0, x.1 == u.view_rat().1 * 1;
                ExactRat::lemma_rat_order_total(x, x);
                ExactRat::lemma_rat_sub_one_lt(u.view_rat(), x);
                assert(rat_lt(x, u.view_rat()));
                assert(rat_le(x, u.view_rat()));
                assert(rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x));
            }
            (LowerBound::Finite { val: l, strict: _ }, UpperBound::PosInf) => {
                let x = rat_add(l.view_rat(), (1int, 1int));
                assert(rat_wf(x)) by (nonlinear_arith)
                    requires l.view_rat().1 > 0, x.1 == l.view_rat().1 * 1;
                ExactRat::lemma_rat_order_total(x, x);
                ExactRat::lemma_rat_lt_add_one(l.view_rat(), x);
                assert(rat_lt(l.view_rat(), x));
                assert(rat_le(l.view_rat(), x));
                assert(rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x));
            }
            (
                LowerBound::Finite { val: l, strict: ls },
                UpperBound::Finite { val: u, strict: us },
            ) => {
                if rat_lt(l.view_rat(), u.view_rat()) {
                    let m = rat_mid(l.view_rat(), u.view_rat());
                    assert(rat_wf(m)) by (nonlinear_arith)
                        requires l.view_rat().1 > 0, u.view_rat().1 > 0, m.1 == 2 * l.view_rat().1 * u.view_rat().1;
                    ExactRat::lemma_rat_order_total(m, m);
                    ExactRat::lemma_rat_mid_between(l.view_rat(), u.view_rat(), m);
                    assert(rat_lt(l.view_rat(), m) && rat_lt(m, u.view_rat()));
                    assert(rat_wf(m) && lo.satisfies_spec(m) && hi.satisfies_spec(m));
                } else {
                    assert(rat_eq(l.view_rat(), u.view_rat()) && !ls && !us);
                    let x = l.view_rat();
                    assert(rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x));
                }
            }
        }
    }
    if exists|x: (int, int)| rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x) {
        let x = choose|x: (int, int)| rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x);
        match (lo, hi) {
            (LowerBound::NegInf, _) => {}
            (_, UpperBound::PosInf) => {}
            (
                LowerBound::Finite { val: l, strict: ls },
                UpperBound::Finite { val: u, strict: us },
            ) => {
                if ls && us {
                    ExactRat::lemma_rat_lt_trans(l.view_rat(), x, u.view_rat());
                } else if ls && !us {
                    ExactRat::lemma_rat_lt_le_trans(l.view_rat(), x, u.view_rat());
                } else if !ls && us {
                    ExactRat::lemma_rat_le_lt_trans(l.view_rat(), x, u.view_rat());
                } else {
                    ExactRat::lemma_rat_le_trans(l.view_rat(), x, u.view_rat());
                    ExactRat::lemma_rat_order_total(l.view_rat(), u.view_rat());
                }
            }
        }
    }
}

pub proof fn lemma_bounds_nonempty_anti_left(l1: LowerBound, l2: LowerBound, u: UpperBound)
    requires
        l1.wf(),
        l2.wf(),
        u.wf(),
        l1.le_spec(&l2),
        bounds_nonempty_spec(l2, u),
    ensures
        bounds_nonempty_spec(l1, u),
{
    lemma_bounds_nonempty_iff_exists_rat(l2, u);
    lemma_bounds_nonempty_iff_exists_rat(l1, u);
    let x = choose|x: (int, int)| rat_wf(x) && l2.satisfies_spec(x) && u.satisfies_spec(x);
    lemma_lower_satisfies_anti(l1, l2, x);
    assert(rat_wf(x) && l1.satisfies_spec(x) && u.satisfies_spec(x));
}

pub proof fn lemma_max_lower_mono(a: LowerBound, b: LowerBound, c: LowerBound)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
        a.le_spec(&b),
    ensures
        max_lower_spec(a, c).le_spec(&max_lower_spec(b, c)),
{
    lemma_le_lower_refl(c);
    lemma_le_lower_total(a, c);
    lemma_le_lower_total(b, c);
    if a.le_spec(&c) {
        if b.le_spec(&c) {
            lemma_le_lower_refl(c);
        } else {
            assert(c.le_spec(&b));
        }
    } else {
        assert(c.le_spec(&a));
        if b.le_spec(&c) {
            crv_core::rqc::lemma_le_lower_trans(a, b, c);
            assert(false);
        }
    }
}

/// Natively Verus-verified non-emptiness check for a `(LowerBound, UpperBound)` pair (`CrvBlock4.boundsNonemptyQ`).
pub fn bounds_nonempty(lo: &LowerBound, hi: &UpperBound) -> (b: bool)
    requires
        lo.wf(),
        hi.wf(),
    ensures
        b == bounds_nonempty_spec(*lo, *hi),
        b <==> (exists|x: (int, int)| rat_wf(x) && lo.satisfies_spec(x) && hi.satisfies_spec(x)),
{
    proof {
        lemma_bounds_nonempty_iff_exists_rat(*lo, *hi);
    }
    match (lo, hi) {
        (LowerBound::NegInf, _) => true,
        (_, UpperBound::PosInf) => true,
        (
            LowerBound::Finite { val: l, strict: ls },
            UpperBound::Finite { val: u, strict: us },
        ) => {
            if l.lt_rat(u) {
                true
            } else if u.lt_rat(l) {
                proof {
                    ExactRat::lemma_rat_order_total(l.view_rat(), u.view_rat());
                }
                false
            } else {
                proof {
                    ExactRat::lemma_rat_order_total(l.view_rat(), u.view_rat());
                }
                !*ls && !*us
            }
        }
    }
}

pub fn clone_opt_lower(opt: &Option<LowerBound>) -> (res: Option<LowerBound>)
    requires
        eff_lower_spec(*opt).wf(),
    ensures
        res == *opt,
{
    match opt {
        Some(l) => Some(l.clone_bound()),
        None => None,
    }
}

pub fn clone_opt_upper(opt: &Option<UpperBound>) -> (res: Option<UpperBound>)
    requires
        eff_upper_spec(*opt).wf(),
    ensures
        res == *opt,
{
    match opt {
        Some(u) => Some(u.clone_bound()),
        None => None,
    }
}

pub open spec fn upper_lower_mirror_spec(u: UpperBound, l: LowerBound) -> bool {
    match (u, l) {
        (UpperBound::PosInf, LowerBound::NegInf) => true,
        (
            UpperBound::Finite { val: vu, strict: su },
            LowerBound::Finite { val: vl, strict: sl },
        ) => su == sl && rat_eq(vl.view_rat(), rat_neg(vu.view_rat())),
        _ => false,
    }
}

pub open spec fn lower_upper_mirror_spec(l: LowerBound, u: UpperBound) -> bool {
    match (l, u) {
        (LowerBound::NegInf, UpperBound::PosInf) => true,
        (
            LowerBound::Finite { val: vl, strict: sl },
            UpperBound::Finite { val: vu, strict: su },
        ) => sl == su && rat_eq(vu.view_rat(), rat_neg(vl.view_rat())),
        _ => false,
    }
}

pub proof fn lemma_upper_lower_mirror_satisfies(u: UpperBound, l: LowerBound, x: (int, int))
    requires
        u.wf(),
        l.wf(),
        rat_wf(x),
        upper_lower_mirror_spec(u, l),
    ensures
        u.satisfies_spec(x) <==> l.satisfies_spec(rat_neg(x)),
{
    match (u, l) {
        (UpperBound::PosInf, LowerBound::NegInf) => {}
        (
            UpperBound::Finite { val: vu, strict: su },
            LowerBound::Finite { val: vl, strict: _ },
        ) => {
            let nx = rat_neg(x);
            if su {
                assert(rat_lt(x, vu.view_rat()) <==> rat_lt(vl.view_rat(), nx)) by (nonlinear_arith)
                    requires
                        vu.view_rat().1 > 0,
                        vl.view_rat().1 > 0,
                        x.1 > 0,
                        nx == (-x.0, x.1),
                        vl.view_rat().0 * vu.view_rat().1 == (-vu.view_rat().0) * vl.view_rat().1;
            } else {
                assert(rat_le(x, vu.view_rat()) <==> rat_le(vl.view_rat(), nx)) by (nonlinear_arith)
                    requires
                        vu.view_rat().1 > 0,
                        vl.view_rat().1 > 0,
                        x.1 > 0,
                        nx == (-x.0, x.1),
                        vl.view_rat().0 * vu.view_rat().1 == (-vu.view_rat().0) * vl.view_rat().1;
            }
        }
        _ => {}
    }
}

pub proof fn lemma_lower_upper_mirror_satisfies(l: LowerBound, u: UpperBound, x: (int, int))
    requires
        l.wf(),
        u.wf(),
        rat_wf(x),
        lower_upper_mirror_spec(l, u),
    ensures
        l.satisfies_spec(x) <==> u.satisfies_spec(rat_neg(x)),
{
    match (l, u) {
        (LowerBound::NegInf, UpperBound::PosInf) => {}
        (
            LowerBound::Finite { val: vl, strict: sl },
            UpperBound::Finite { val: vu, strict: _ },
        ) => {
            let nx = rat_neg(x);
            if sl {
                assert(rat_lt(vl.view_rat(), x) <==> rat_lt(nx, vu.view_rat())) by (nonlinear_arith)
                    requires
                        vl.view_rat().1 > 0,
                        vu.view_rat().1 > 0,
                        x.1 > 0,
                        nx == (-x.0, x.1),
                        vu.view_rat().0 * vl.view_rat().1 == (-vl.view_rat().0) * vu.view_rat().1;
            } else {
                assert(rat_le(vl.view_rat(), x) <==> rat_le(nx, vu.view_rat())) by (nonlinear_arith)
                    requires
                        vl.view_rat().1 > 0,
                        vu.view_rat().1 > 0,
                        x.1 > 0,
                        nx == (-x.0, x.1),
                        vu.view_rat().0 * vl.view_rat().1 == (-vl.view_rat().0) * vu.view_rat().1;
            }
        }
        _ => {}
    }
}

pub fn flip_upper_to_lower(hi: &UpperBound) -> (res: LowerBound)
    requires
        hi.wf(),
    ensures
        res.wf(),
        upper_lower_mirror_spec(*hi, res),
{
    match hi {
        UpperBound::PosInf => LowerBound::NegInf,
        UpperBound::Finite { val, strict } => LowerBound::Finite {
            val: val.neg(),
            strict: *strict,
        },
    }
}

pub fn flip_lower_to_upper(lo: &LowerBound) -> (res: UpperBound)
    requires
        lo.wf(),
    ensures
        res.wf(),
        lower_upper_mirror_spec(*lo, res),
{
    match lo {
        LowerBound::NegInf => UpperBound::PosInf,
        LowerBound::Finite { val, strict } => UpperBound::Finite {
            val: val.neg(),
            strict: *strict,
        },
    }
}

pub fn flip_opt_upper_to_lower(opt: &Option<UpperBound>) -> (res: Option<LowerBound>)
    requires
        eff_upper_spec(*opt).wf(),
    ensures
        eff_lower_spec(res).wf(),
        upper_lower_mirror_spec(eff_upper_spec(*opt), eff_lower_spec(res)),
{
    match opt {
        Some(UpperBound::Finite { val, strict }) => Some(LowerBound::Finite {
            val: val.neg(),
            strict: *strict,
        }),
        _ => None,
    }
}

pub fn flip_opt_lower_to_upper(opt: &Option<LowerBound>) -> (res: Option<UpperBound>)
    requires
        eff_lower_spec(*opt).wf(),
    ensures
        eff_upper_spec(res).wf(),
        lower_upper_mirror_spec(eff_lower_spec(*opt), eff_upper_spec(res)),
{
    match opt {
        Some(LowerBound::Finite { val, strict }) => Some(UpperBound::Finite {
            val: val.neg(),
            strict: *strict,
        }),
        _ => None,
    }
}

pub fn eff_alpha_lo(e: &SharedSinceInput) -> (res: LowerBound)
    requires
        shared_since_input_wf(*e),
    ensures
        res.wf(),
        res == eff_alpha_lo_spec(*e),
{
    match &e.alpha_lo {
        Some(l) => l.clone_bound(),
        None => LowerBound::NegInf,
    }
}

pub fn eff_alpha_hi(e: &SharedSinceInput) -> (res: UpperBound)
    requires
        shared_since_input_wf(*e),
    ensures
        res.wf(),
        res == eff_alpha_hi_spec(*e),
{
    match &e.alpha_hi {
        Some(u) => u.clone_bound(),
        None => UpperBound::PosInf,
    }
}

pub fn eff_beta_lo(e: &SharedSinceInput) -> (res: LowerBound)
    requires
        shared_since_input_wf(*e),
    ensures
        res.wf(),
        res == eff_beta_lo_spec(*e),
{
    match &e.beta_lo {
        Some(l) => l.clone_bound(),
        None => LowerBound::NegInf,
    }
}

pub fn eff_beta_hi(e: &SharedSinceInput) -> (res: UpperBound)
    requires
        shared_since_input_wf(*e),
    ensures
        res.wf(),
        res == eff_beta_hi_spec(*e),
{
    match &e.beta_hi {
        Some(u) => u.clone_bound(),
        None => UpperBound::PosInf,
    }
}

pub open spec fn one_sided_eff_alpha_lo_spec(e: OneSidedLowerInput) -> LowerBound {
    eff_lower_spec(e.alpha_lo)
}

pub open spec fn one_sided_eff_beta_lo_spec(e: OneSidedLowerInput) -> LowerBound {
    eff_lower_spec(e.beta_lo)
}

pub fn one_sided_eff_alpha_lo(e: &OneSidedLowerInput) -> (res: LowerBound)
    requires
        e.wf(),
    ensures
        res.wf(),
        res == one_sided_eff_alpha_lo_spec(*e),
{
    match &e.alpha_lo {
        Some(l) => l.clone_bound(),
        None => LowerBound::NegInf,
    }
}

pub fn one_sided_eff_beta_lo(e: &OneSidedLowerInput) -> (res: LowerBound)
    requires
        e.wf(),
    ensures
        res.wf(),
        res == one_sided_eff_beta_lo_spec(*e),
{
    match &e.beta_lo {
        Some(l) => l.clone_bound(),
        None => LowerBound::NegInf,
    }
}

impl OneSidedLowerInput {
    pub fn new(
        ts: ExactRat,
        alpha_guard: bool,
        alpha_lo: Option<LowerBound>,
        beta_guard: bool,
        beta_lo: Option<LowerBound>,
    ) -> (res: Self)
        requires
            ts.wf(),
            eff_lower_spec(alpha_lo).wf(),
            eff_lower_spec(beta_lo).wf(),
        ensures
            res.wf(),
            res.ts == ts,
            res.alpha_guard == alpha_guard,
            res.alpha_lo == alpha_lo,
            res.beta_guard == beta_guard,
            res.beta_lo == beta_lo,
    {
        OneSidedLowerInput {
            ts,
            alpha_guard,
            alpha_lo,
            beta_guard,
            beta_lo,
        }
    }

    pub fn clone_input(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res == *self,
    {
        OneSidedLowerInput {
            ts: self.ts.clone_rat(),
            alpha_guard: self.alpha_guard,
            alpha_lo: clone_opt_lower(&self.alpha_lo),
            beta_guard: self.beta_guard,
            beta_lo: clone_opt_lower(&self.beta_lo),
        }
    }

    /// Validated conversion from a general `SharedSinceInput`, rejecting finite per-event
    /// upper bounds and inverted intervals (`[1, 0]`) instead of silently ignoring them.
    pub fn try_from_shared(e: &SharedSinceInput) -> (res: Result<OneSidedLowerInput, OneSidedInputError>)
        requires
            shared_since_input_wf(*e),
        ensures
            match res {
                Ok(low) => {
                    low.wf()
                        && !opt_upper_is_finite_spec(e.alpha_hi)
                        && !opt_upper_is_finite_spec(e.beta_hi)
                        && bounds_nonempty_spec(eff_alpha_lo_spec(*e), eff_alpha_hi_spec(*e))
                        && bounds_nonempty_spec(eff_beta_lo_spec(*e), eff_beta_hi_spec(*e))
                        && low.ts == e.ts
                        && low.alpha_guard == e.alpha_guard
                        && low.alpha_lo == e.alpha_lo
                        && low.beta_guard == e.beta_guard
                        && low.beta_lo == e.beta_lo
                }
                Err(_) => {
                    !bounds_nonempty_spec(eff_alpha_lo_spec(*e), eff_alpha_hi_spec(*e))
                        || !bounds_nonempty_spec(eff_beta_lo_spec(*e), eff_beta_hi_spec(*e))
                        || opt_upper_is_finite_spec(e.alpha_hi)
                        || opt_upper_is_finite_spec(e.beta_hi)
                }
            },
    {
        let a_lo = eff_alpha_lo(e);
        let a_hi = eff_alpha_hi(e);
        if !bounds_nonempty(&a_lo, &a_hi) {
            return Err(OneSidedInputError::InvertedAlphaInterval);
        }
        let b_lo = eff_beta_lo(e);
        let b_hi = eff_beta_hi(e);
        if !bounds_nonempty(&b_lo, &b_hi) {
            return Err(OneSidedInputError::InvertedBetaInterval);
        }
        match &e.alpha_hi {
            Some(UpperBound::Finite { .. }) => return Err(OneSidedInputError::AlphaFiniteUpper),
            _ => {}
        }
        match &e.beta_hi {
            Some(UpperBound::Finite { .. }) => return Err(OneSidedInputError::BetaFiniteUpper),
            _ => {}
        }
        Ok(OneSidedLowerInput {
            ts: e.ts.clone_rat(),
            alpha_guard: e.alpha_guard,
            alpha_lo: clone_opt_lower(&e.alpha_lo),
            beta_guard: e.beta_guard,
            beta_lo: clone_opt_lower(&e.beta_lo),
        })
    }
}

impl OneSidedUpperInput {
    pub fn new(
        ts: ExactRat,
        alpha_guard: bool,
        alpha_hi: Option<UpperBound>,
        beta_guard: bool,
        beta_hi: Option<UpperBound>,
    ) -> (res: Self)
        requires
            ts.wf(),
            eff_upper_spec(alpha_hi).wf(),
            eff_upper_spec(beta_hi).wf(),
        ensures
            res.wf(),
            res.ts == ts,
            res.alpha_guard == alpha_guard,
            res.alpha_hi == alpha_hi,
            res.beta_guard == beta_guard,
            res.beta_hi == beta_hi,
    {
        OneSidedUpperInput {
            ts,
            alpha_guard,
            alpha_hi,
            beta_guard,
            beta_hi,
        }
    }

    pub fn clone_input(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res == *self,
    {
        OneSidedUpperInput {
            ts: self.ts.clone_rat(),
            alpha_guard: self.alpha_guard,
            alpha_hi: clone_opt_upper(&self.alpha_hi),
            beta_guard: self.beta_guard,
            beta_hi: clone_opt_upper(&self.beta_hi),
        }
    }

    pub fn try_from_shared(e: &SharedSinceInput) -> (res: Result<OneSidedUpperInput, OneSidedInputError>)
        requires
            shared_since_input_wf(*e),
        ensures
            match res {
                Ok(up) => {
                    up.wf()
                        && !opt_lower_is_finite_spec(e.alpha_lo)
                        && !opt_lower_is_finite_spec(e.beta_lo)
                        && bounds_nonempty_spec(eff_alpha_lo_spec(*e), eff_alpha_hi_spec(*e))
                        && bounds_nonempty_spec(eff_beta_lo_spec(*e), eff_beta_hi_spec(*e))
                        && up.ts == e.ts
                        && up.alpha_guard == e.alpha_guard
                        && up.alpha_hi == e.alpha_hi
                        && up.beta_guard == e.beta_guard
                        && up.beta_hi == e.beta_hi
                }
                Err(_) => {
                    !bounds_nonempty_spec(eff_alpha_lo_spec(*e), eff_alpha_hi_spec(*e))
                        || !bounds_nonempty_spec(eff_beta_lo_spec(*e), eff_beta_hi_spec(*e))
                        || opt_lower_is_finite_spec(e.alpha_lo)
                        || opt_lower_is_finite_spec(e.beta_lo)
                }
            },
    {
        let a_lo = eff_alpha_lo(e);
        let a_hi = eff_alpha_hi(e);
        if !bounds_nonempty(&a_lo, &a_hi) {
            return Err(OneSidedInputError::InvertedAlphaInterval);
        }
        let b_lo = eff_beta_lo(e);
        let b_hi = eff_beta_hi(e);
        if !bounds_nonempty(&b_lo, &b_hi) {
            return Err(OneSidedInputError::InvertedBetaInterval);
        }
        match &e.alpha_lo {
            Some(LowerBound::Finite { .. }) => return Err(OneSidedInputError::AlphaFiniteLower),
            _ => {}
        }
        match &e.beta_lo {
            Some(LowerBound::Finite { .. }) => return Err(OneSidedInputError::BetaFiniteLower),
            _ => {}
        }
        Ok(OneSidedUpperInput {
            ts: e.ts.clone_rat(),
            alpha_guard: e.alpha_guard,
            alpha_hi: clone_opt_upper(&e.alpha_hi),
            beta_guard: e.beta_guard,
            beta_hi: clone_opt_upper(&e.beta_hi),
        })
    }

    pub fn flip_to_lower(&self) -> (res: OneSidedLowerInput)
        requires
            self.wf(),
        ensures
            res.wf(),
            res.ts == self.ts,
            res.alpha_guard == self.alpha_guard,
            res.beta_guard == self.beta_guard,
            upper_lower_mirror_spec(eff_upper_spec(self.alpha_hi), eff_lower_spec(res.alpha_lo)),
            upper_lower_mirror_spec(eff_upper_spec(self.beta_hi), eff_lower_spec(res.beta_lo)),
    {
        OneSidedLowerInput {
            ts: self.ts.clone_rat(),
            alpha_guard: self.alpha_guard,
            alpha_lo: flip_opt_upper_to_lower(&self.alpha_hi),
            beta_guard: self.beta_guard,
            beta_lo: flip_opt_upper_to_lower(&self.beta_hi),
        }
    }
}

pub open spec fn one_sided_suffix_max_lower_spec(
    hist: Seq<OneSidedLowerInput>,
    j: int,
    end: int,
) -> LowerBound
    decreases (if end > j + 1 { end - (j + 1) } else { 0 }),
{
    if end <= j + 1 || end > hist.len() {
        one_sided_eff_beta_lo_spec(hist[j])
    } else {
        let prev = one_sided_suffix_max_lower_spec(hist, j, end - 1);
        let ell = one_sided_eff_alpha_lo_spec(hist[end - 1]);
        max_lower_spec(prev, ell)
    }
}

pub open spec fn suffix_max_lower_spec(hist: Seq<SharedSinceInput>, j: int, end: int) -> LowerBound
    decreases (if end > j + 1 { end - (j + 1) } else { 0 }),
{
    if end <= j + 1 || end > hist.len() {
        eff_beta_lo_spec(hist[j])
    } else {
        let prev = suffix_max_lower_spec(hist, j, end - 1);
        let ell = eff_alpha_lo_spec(hist[end - 1]);
        max_lower_spec(prev, ell)
    }
}

pub open spec fn suffix_min_upper_spec(hist: Seq<SharedSinceInput>, j: int, end: int) -> UpperBound
    decreases (if end > j + 1 { end - (j + 1) } else { 0 }),
{
    if end <= j + 1 || end > hist.len() {
        eff_beta_hi_spec(hist[j])
    } else {
        let prev = suffix_min_upper_spec(hist, j, end - 1);
        let u = eff_alpha_hi_spec(hist[end - 1]);
        if prev.le_spec(&u) { prev } else { u }
    }
}

pub open spec fn anchor_valid_at_spec(
    interval: Interval,
    hist: Seq<SharedSinceInput>,
    j: int,
) -> bool {
    0 <= j < hist.len()
        && interval.contains_rat_spec(rat_sub(hist.last().ts.view_rat(), hist[j].ts.view_rat()))
        && hist[j].beta_guard
        && (forall|k: int| j < k < hist.len() ==> (#[trigger] hist[k]).alpha_guard)
        && bounds_nonempty_spec(
            suffix_max_lower_spec(hist, j, hist.len() as int),
            suffix_min_upper_spec(hist, j, hist.len() as int),
        )
}

/// Reference semantics for `exists x in R, alpha(x) S_I beta(x)` over `hist` (`CrvBlock4.sharedSinceSpec`).
pub open spec fn shared_since_spec(interval: Interval, hist: Seq<SharedSinceInput>) -> bool {
    exists|j: int| 0 <= j < hist.len() && anchor_valid_at_spec(interval, hist, j)
}

/// One-sided lower-bounded shared-witness `Since` reference semantics with optional global `const_upper`.
pub open spec fn one_sided_shared_since_spec(
    interval: Interval,
    const_upper: Option<UpperBound>,
    hist: Seq<OneSidedLowerInput>,
) -> bool {
    let cu = eff_upper_spec(const_upper);
    exists|j: int|
        0 <= j < hist.len()
            && interval.contains_rat_spec(rat_sub(hist.last().ts.view_rat(), hist[j].ts.view_rat()))
            && hist[j].beta_guard
            && (forall|k: int| j < k < hist.len() ==> (#[trigger] hist[k]).alpha_guard)
            && (exists|x: (int, int)|
                rat_wf(x)
                    && cu.satisfies_spec(x)
                    && one_sided_eff_beta_lo_spec(hist[j]).satisfies_spec(x)
                    && (forall|k: int|
                        j < k < hist.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x)))
}

/// Symmetric one-sided upper-bounded shared-witness `Since` reference semantics with optional global `const_lower`.
pub open spec fn one_sided_upper_shared_since_spec(
    interval: Interval,
    const_lower: Option<LowerBound>,
    hist: Seq<OneSidedUpperInput>,
) -> bool {
    let cl = eff_lower_spec(const_lower);
    exists|j: int|
        0 <= j < hist.len()
            && interval.contains_rat_spec(rat_sub(hist.last().ts.view_rat(), hist[j].ts.view_rat()))
            && hist[j].beta_guard
            && (forall|k: int| j < k < hist.len() ==> (#[trigger] hist[k]).alpha_guard)
            && (exists|x: (int, int)|
                rat_wf(x)
                    && cl.satisfies_spec(x)
                    && eff_upper_spec(hist[j].beta_hi).satisfies_spec(x)
                    && (forall|k: int|
                        j < k < hist.len() ==> eff_upper_spec((#[trigger] hist[k]).alpha_hi).satisfies_spec(x)))
}

proof fn lemma_suffix_max_lower_wf(hist: Seq<SharedSinceInput>, j: int, end: int)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
        forall|k: int| 0 <= k < hist.len() ==> shared_since_input_wf(#[trigger] hist[k]),
    ensures
        suffix_max_lower_spec(hist, j, end).wf(),
    decreases end - (j + 1),
{
    if end > j + 1 {
        lemma_suffix_max_lower_wf(hist, j, end - 1);
    }
}

proof fn lemma_suffix_max_lower_push(hist: Seq<SharedSinceInput>, e: SharedSinceInput, j: int, end: int)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
    ensures
        suffix_max_lower_spec(hist.push(e), j, end) == suffix_max_lower_spec(hist, j, end),
    decreases end - (j + 1),
{
    let h2 = hist.push(e);
    assert(h2[j] == hist[j]);
    if end > j + 1 {
        lemma_suffix_max_lower_push(hist, e, j, end - 1);
        assert(h2[end - 1] == hist[end - 1]);
    }
}

proof fn lemma_suffix_max_lower_satisfies_iff(
    hist: Seq<SharedSinceInput>,
    j: int,
    end: int,
    x: (int, int),
)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
        rat_wf(x),
        forall|k: int| 0 <= k < hist.len() ==> shared_since_input_wf(#[trigger] hist[k]),
    ensures
        suffix_max_lower_spec(hist, j, end).satisfies_spec(x)
            <==> (eff_beta_lo_spec(hist[j]).satisfies_spec(x)
                && forall|k: int| j < k < end ==> eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x)),
    decreases end - (j + 1),
{
    if end == j + 1 {
        assert forall|k: int| j < k < end implies eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x) by {};
    } else {
        lemma_suffix_max_lower_wf(hist, j, end - 1);
        lemma_suffix_max_lower_satisfies_iff(hist, j, end - 1, x);
        let prev = suffix_max_lower_spec(hist, j, end - 1);
        let ell = eff_alpha_lo_spec(hist[end - 1]);
        lemma_le_lower_total(prev, ell);
        if prev.le_spec(&ell) {
            if ell.satisfies_spec(x) {
                lemma_lower_satisfies_anti(prev, ell, x);
            }
        } else {
            if prev.satisfies_spec(x) {
                lemma_lower_satisfies_anti(ell, prev, x);
            }
        }
    }
}

proof fn lemma_one_sided_suffix_max_lower_wf(hist: Seq<OneSidedLowerInput>, j: int, end: int)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
        forall|k: int| 0 <= k < hist.len() ==> (#[trigger] hist[k]).wf(),
    ensures
        one_sided_suffix_max_lower_spec(hist, j, end).wf(),
    decreases end - (j + 1),
{
    if end > j + 1 {
        lemma_one_sided_suffix_max_lower_wf(hist, j, end - 1);
    }
}

proof fn lemma_one_sided_suffix_max_lower_push(
    hist: Seq<OneSidedLowerInput>,
    e: OneSidedLowerInput,
    j: int,
    end: int,
)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
    ensures
        one_sided_suffix_max_lower_spec(hist.push(e), j, end) == one_sided_suffix_max_lower_spec(hist, j, end),
    decreases end - (j + 1),
{
    let h2 = hist.push(e);
    assert(h2[j] == hist[j]);
    if end > j + 1 {
        lemma_one_sided_suffix_max_lower_push(hist, e, j, end - 1);
        assert(h2[end - 1] == hist[end - 1]);
    }
}

proof fn lemma_one_sided_suffix_max_lower_satisfies_iff(
    hist: Seq<OneSidedLowerInput>,
    j: int,
    end: int,
    x: (int, int),
)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
        rat_wf(x),
        forall|k: int| 0 <= k < hist.len() ==> (#[trigger] hist[k]).wf(),
    ensures
        one_sided_suffix_max_lower_spec(hist, j, end).satisfies_spec(x)
            <==> (one_sided_eff_beta_lo_spec(hist[j]).satisfies_spec(x)
                && forall|k: int| j < k < end ==> one_sided_eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x)),
    decreases end - (j + 1),
{
    if end == j + 1 {
        assert forall|k: int| j < k < end implies one_sided_eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x) by {};
    } else {
        lemma_one_sided_suffix_max_lower_wf(hist, j, end - 1);
        lemma_one_sided_suffix_max_lower_satisfies_iff(hist, j, end - 1, x);
        let prev = one_sided_suffix_max_lower_spec(hist, j, end - 1);
        let ell = one_sided_eff_alpha_lo_spec(hist[end - 1]);
        lemma_le_lower_total(prev, ell);
        if prev.le_spec(&ell) {
            if ell.satisfies_spec(x) {
                lemma_lower_satisfies_anti(prev, ell, x);
            }
        } else {
            if prev.satisfies_spec(x) {
                lemma_lower_satisfies_anti(ell, prev, x);
            }
        }
    }
}

proof fn lemma_lower_hist_suffix_min_upper_pos_inf(
    hist: Seq<OneSidedLowerInput>,
    j: int,
    end: int,
)
    requires
        0 <= j < hist.len(),
        j + 1 <= end <= hist.len(),
    ensures
        suffix_min_upper_spec(lower_hist_to_shared_spec(hist), j, end) == UpperBound::PosInf,
    decreases end - (j + 1),
{
    let sh = lower_hist_to_shared_spec(hist);
    if end <= j + 1 {
        assert(sh[j] == hist[j].to_shared_spec());
    } else {
        lemma_lower_hist_suffix_min_upper_pos_inf(hist, j, end - 1);
        assert(sh[end - 1] == hist[end - 1].to_shared_spec());
    }
}

proof fn lemma_lower_hist_wf(hist: Seq<OneSidedLowerInput>)
    requires
        one_sided_hist_mono_spec(hist),
    ensures
        forall|k: int| 0 <= k < hist.len() ==> shared_since_input_wf(#[trigger] lower_hist_to_shared_spec(hist)[k]),
{
    let sh = lower_hist_to_shared_spec(hist);
    assert forall|k: int| 0 <= k < hist.len()
        implies shared_since_input_wf(#[trigger] sh[k]) by {
        assert(sh[k] == hist[k].to_shared_spec());
        assert(hist[k].wf());
    };
}

proof fn lemma_rat_sub_mono_left(prev_ts: (int, int), now_ts: (int, int), j_ts: (int, int))
    requires
        prev_ts.1 > 0,
        now_ts.1 > 0,
        j_ts.1 > 0,
        rat_le(prev_ts, now_ts),
    ensures
        rat_wf(rat_sub(prev_ts, j_ts)),
        rat_wf(rat_sub(now_ts, j_ts)),
        rat_le(rat_sub(prev_ts, j_ts), rat_sub(now_ts, j_ts)),
{
    let p0 = prev_ts.0;
    let p1 = prev_ts.1;
    let n0 = now_ts.0;
    let n1 = now_ts.1;
    let j0 = j_ts.0;
    let j1 = j_ts.1;
    assert(p1 * j1 > 0 && n1 * j1 > 0) by (nonlinear_arith)
        requires p1 > 0, n1 > 0, j1 > 0;
    let ghost lhs = p0 * n1;
    let ghost rhs = n0 * p1;
    let ghost jj = j1 * j1;
    assert(jj > 0) by (nonlinear_arith)
        requires
            j1 > 0,
            jj == j1 * j1,
    ;
    assert(lhs * jj <= rhs * jj) by (nonlinear_arith)
        requires
            lhs <= rhs,
            jj > 0,
    ;
    assert((p0 * j1 - j0 * p1) * (n1 * j1) == lhs * jj - j0 * p1 * n1 * j1) by (nonlinear_arith)
        requires
            lhs == p0 * n1,
            jj == j1 * j1,
    ;
    assert((n0 * j1 - j0 * n1) * (p1 * j1) == rhs * jj - j0 * p1 * n1 * j1) by (nonlinear_arith)
        requires
            rhs == n0 * p1,
            jj == j1 * j1,
    ;
    assert((p0 * j1 - j0 * p1) * (n1 * j1) <= (n0 * j1 - j0 * n1) * (p1 * j1));
}

/// Equivalence between `one_sided_shared_since_spec(..., None, hist)` and full `shared_since_spec`
/// when all per-event upper bounds are absent (`CrvBlock4.oneSidedSharedSince_step_correct`).
pub proof fn lemma_one_sided_equiv_shared_since(interval: Interval, hist: Seq<OneSidedLowerInput>)
    requires
        one_sided_hist_mono_spec(hist),
    ensures
        one_sided_shared_since_spec(interval, None, hist)
            <==> shared_since_spec(interval, lower_hist_to_shared_spec(hist)),
{
    let sh = lower_hist_to_shared_spec(hist);
    lemma_lower_hist_wf(hist);
    if one_sided_shared_since_spec(interval, None, hist) {
        let j = choose|j: int|
            0 <= j < hist.len()
            && interval.contains_rat_spec(rat_sub(hist.last().ts.view_rat(), hist[j].ts.view_rat()))
            && hist[j].beta_guard
            && (forall|k: int| j < k < hist.len() ==> (#[trigger] hist[k]).alpha_guard)
            && (exists|x: (int, int)|
                rat_wf(x)
                    && eff_upper_spec(None).satisfies_spec(x)
                    && one_sided_eff_beta_lo_spec(hist[j]).satisfies_spec(x)
                    && (forall|k: int|
                        j < k < hist.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x)));
        let x = choose|x: (int, int)|
            rat_wf(x)
                && eff_upper_spec(None).satisfies_spec(x)
                && one_sided_eff_beta_lo_spec(hist[j]).satisfies_spec(x)
                && (forall|k: int|
                    j < k < hist.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] hist[k]).satisfies_spec(x));
        assert(sh[j] == hist[j].to_shared_spec());
        assert(sh.last() == hist.last().to_shared_spec());
        assert forall|k: int| j < k < sh.len() implies (#[trigger] sh[k]).alpha_guard
            && eff_alpha_lo_spec(sh[k]).satisfies_spec(x) by {
            assert(sh[k] == hist[k].to_shared_spec());
        };
        lemma_lower_hist_suffix_min_upper_pos_inf(hist, j, hist.len() as int);
        lemma_suffix_max_lower_wf(sh, j, sh.len() as int);
        lemma_suffix_max_lower_satisfies_iff(sh, j, sh.len() as int, x);
        lemma_bounds_nonempty_iff_exists_rat(
            suffix_max_lower_spec(sh, j, sh.len() as int),
            UpperBound::PosInf,
        );
        assert(anchor_valid_at_spec(interval, sh, j));
    }
    if shared_since_spec(interval, sh) {
        let j = choose|j: int| 0 <= j < sh.len() && anchor_valid_at_spec(interval, sh, j);
        assert(sh[j] == hist[j].to_shared_spec());
        assert(sh.last() == hist.last().to_shared_spec());
        lemma_lower_hist_suffix_min_upper_pos_inf(hist, j, hist.len() as int);
        let max_l = suffix_max_lower_spec(sh, j, sh.len() as int);
        lemma_suffix_max_lower_wf(sh, j, sh.len() as int);
        lemma_bounds_nonempty_iff_exists_rat(max_l, UpperBound::PosInf);
        let x = choose|x: (int, int)|
            rat_wf(x) && max_l.satisfies_spec(x) && UpperBound::PosInf.satisfies_spec(x);
        lemma_suffix_max_lower_satisfies_iff(sh, j, sh.len() as int, x);
        assert forall|k: int| j < k < hist.len() implies (#[trigger] hist[k]).alpha_guard
            && one_sided_eff_alpha_lo_spec(hist[k]).satisfies_spec(x) by {
            assert(sh[k] == hist[k].to_shared_spec());
            assert(eff_alpha_lo_spec(sh[k]) == one_sided_eff_alpha_lo_spec(hist[k]));
        };
        assert(one_sided_shared_since_spec(interval, None, hist));
    }
}

#[verifier::external_body]
fn qv_lower_new() -> (res: QueueVec<(ExactRat, LowerBound)>)
    ensures
        qv_lower_seq(res) == Seq::<(ExactRat, LowerBound)>::empty(),
{
    QueueVec::new()
}

#[verifier::external_body]
fn qv_lower_clone(q: &QueueVec<(ExactRat, LowerBound)>) -> (res: QueueVec<(ExactRat, LowerBound)>)
    ensures
        qv_lower_seq(res) == qv_lower_seq(*q),
{
    q.clone()
}

#[verifier::external_body]
fn qv_lower_len(q: &QueueVec<(ExactRat, LowerBound)>) -> (n: usize)
    ensures
        n == qv_lower_seq(*q).len(),
{
    q.0.len()
}

#[verifier::external_body]
fn qv_lower_clear(q: &mut QueueVec<(ExactRat, LowerBound)>)
    ensures
        qv_lower_seq(*final(q)) == Seq::<(ExactRat, LowerBound)>::empty(),
{
    q.0.clear();
}

#[verifier::external_body]
fn qv_lower_front(q: &QueueVec<(ExactRat, LowerBound)>) -> (res: Option<(ExactRat, LowerBound)>)
    ensures
        res.is_some() <==> qv_lower_seq(*q).len() > 0,
        match res {
            Some(v) => v == qv_lower_seq(*q)[0],
            None => true,
        },
{
    q.0.front().cloned()
}

#[verifier::external_body]
fn qv_lower_back(q: &QueueVec<(ExactRat, LowerBound)>) -> (res: Option<(ExactRat, LowerBound)>)
    ensures
        res.is_some() <==> qv_lower_seq(*q).len() > 0,
        match res {
            Some(v) => v == qv_lower_seq(*q).last(),
            None => true,
        },
{
    q.0.back().cloned()
}

#[verifier::external_body]
fn qv_lower_pop_front(q: &mut QueueVec<(ExactRat, LowerBound)>) -> (res: Option<(ExactRat, LowerBound)>)
    ensures
        qv_lower_seq(*old(q)).len() > 0 ==> (
            res == Some(qv_lower_seq(*old(q))[0])
            && qv_lower_seq(*final(q)) =~= qv_lower_seq(*old(q)).drop_first()
        ),
        qv_lower_seq(*old(q)).len() == 0 ==> (res.is_none() && qv_lower_seq(*final(q)) == qv_lower_seq(*old(q))),
{
    q.0.pop_front()
}

#[verifier::external_body]
fn qv_lower_pop_back(q: &mut QueueVec<(ExactRat, LowerBound)>) -> (res: Option<(ExactRat, LowerBound)>)
    ensures
        qv_lower_seq(*old(q)).len() > 0 ==> (
            res == Some(qv_lower_seq(*old(q)).last())
            && qv_lower_seq(*final(q)) =~= qv_lower_seq(*old(q)).drop_last()
        ),
        qv_lower_seq(*old(q)).len() == 0 ==> (res.is_none() && qv_lower_seq(*final(q)) == qv_lower_seq(*old(q))),
{
    q.0.pop_back()
}

#[verifier::external_body]
fn qv_lower_push_front(q: &mut QueueVec<(ExactRat, LowerBound)>, v: (ExactRat, LowerBound))
    ensures
        qv_lower_seq(*final(q)) =~= Seq::<(ExactRat, LowerBound)>::empty().push(v).add(qv_lower_seq(*old(q))),
{
    q.0.push_front(v);
}

#[verifier::external_body]
fn qv_lower_push_back(q: &mut QueueVec<(ExactRat, LowerBound)>, v: (ExactRat, LowerBound))
    ensures
        qv_lower_seq(*final(q)) =~= qv_lower_seq(*old(q)).push(v),
{
    q.0.push_back(v);
}

/// Algorithm 1A: Amortized `O(1)` online monitor for one-sided shared-witness `Since` when `0 in I`
/// (`CrvBlock4.OneSidedSharedSinceDeque`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct OneSidedSharedSinceDeque {
    interval: Interval,
    const_upper: Option<UpperBound>,
    queue: QueueVec<(ExactRat, LowerBound)>,
}

pub open spec fn one_sided_anchor_live_spec(
    const_upper: Option<UpperBound>,
    hist: Seq<OneSidedLowerInput>,
    j: int,
) -> bool {
    let cu = eff_upper_spec(const_upper);
    0 <= j < hist.len()
        && hist[j].beta_guard
        && bounds_nonempty_spec(one_sided_eff_beta_lo_spec(hist[j]), cu)
        && (forall|k: int|
            j < k < hist.len() ==> (#[trigger] hist[k]).alpha_guard
                && bounds_nonempty_spec(one_sided_eff_alpha_lo_spec(hist[k]), cu))
}

pub open spec fn one_sided_queue_ordered_spec(q: Seq<(ExactRat, LowerBound)>) -> bool {
    (forall|i: int| 0 <= i < q.len() ==> (#[trigger] q[i]).0.wf() && q[i].1.wf())
        && (forall|i: int, j: int|
            0 <= i < j < q.len() ==> rat_le((#[trigger] q[i]).0.view_rat(), (#[trigger] q[j]).0.view_rat()))
        && (forall|i: int, j: int|
            0 <= i < j < q.len() ==> (#[trigger] q[i]).1.le_spec(&(#[trigger] q[j]).1))
}

/// Explicit witness-sequence invariant avoiding `forall`/`exists` alternation in Z3.
pub open spec fn one_sided_witness_inv(
    interval: Interval,
    const_upper: Option<UpperBound>,
    q: Seq<(ExactRat, LowerBound)>,
    hist: Seq<OneSidedLowerInput>,
    w: Seq<int>,
    cov: Seq<int>,
) -> bool {
    &&& w.len() == q.len()
    &&& cov.len() == hist.len()
    &&& (hist.len() == 0 ==> q.len() == 0)
    &&& (hist.len() > 0 ==> (
        (forall|idx: int| 0 <= idx < q.len() ==> (
            0 <= (#[trigger] w[idx]) < hist.len()
            && one_sided_anchor_live_spec(const_upper, hist, w[idx])
            && rat_eq(q[idx].0.view_rat(), hist[w[idx]].ts.view_rat())
            && rat_le(q[idx].0.view_rat(), hist.last().ts.view_rat())
            && interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), q[idx].0.view_rat()))
            && one_sided_suffix_max_lower_spec(hist, w[idx], hist.len() as int).le_spec(&q[idx].1)
            && q[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist, w[idx], hist.len() as int))
        ))
        && (forall|j: int| 0 <= j < hist.len()
            && one_sided_anchor_live_spec(const_upper, hist, j)
            && interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
            ==> (
                0 <= cov[j] < q.len()
                && rat_le(hist[j].ts.view_rat(), q[cov[j]].0.view_rat())
                && q[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist, j, hist.len() as int))
            ))
    ))
}

pub open spec fn one_sided_step1_loop_inv(
    interval: Interval,
    const_upper: Option<UpperBound>,
    q: Seq<(ExactRat, LowerBound)>,
    hist: Seq<OneSidedLowerInput>,
    input: OneSidedLowerInput,
    ts_newest: Option<ExactRat>,
    w: Seq<int>,
    cov: Seq<int>,
    j_newest: int,
) -> bool {
    let hist_next = hist.push(input);
    let ell = one_sided_eff_alpha_lo_spec(input);
    &&& w.len() == q.len()
    &&& cov.len() == hist.len()
    &&& (hist.len() == 0 ==> q.len() == 0 && ts_newest.is_none())
    &&& (match ts_newest {
        None => true,
        Some(tsn) => 0 <= j_newest < hist.len()
            && one_sided_anchor_live_spec(const_upper, hist_next, j_newest)
            && rat_eq(tsn.view_rat(), hist_next[j_newest].ts.view_rat())
            && tsn.wf()
            && rat_le(tsn.view_rat(), input.ts.view_rat())
            && (q.len() > 0 ==> rat_le(tsn.view_rat(), q[0].0.view_rat()))
            && one_sided_suffix_max_lower_spec(hist_next, j_newest, hist_next.len() as int).le_spec(&ell)
            && ell.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j_newest, hist_next.len() as int)),
    })
    &&& (forall|idx: int| 0 <= idx < q.len() ==> (
        0 <= (#[trigger] w[idx]) < hist.len()
        && one_sided_anchor_live_spec(const_upper, hist_next, w[idx])
        && rat_eq(q[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
        && rat_le(q[idx].0.view_rat(), input.ts.view_rat())
        && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&max_lower_spec(q[idx].1, ell))
        && max_lower_spec(q[idx].1, ell).le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
    ))
    &&& (forall|j: int| 0 <= j < hist.len()
        && one_sided_anchor_live_spec(const_upper, hist_next, j)
        && interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
        ==> (
            if cov[j] >= 0 {
                0 <= cov[j] < q.len()
                    && rat_le(hist_next[j].ts.view_rat(), q[cov[j]].0.view_rat())
                    && max_lower_spec(q[cov[j]].1, ell).le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
            } else {
                ts_newest.is_some()
                    && rat_le(hist_next[j].ts.view_rat(), ts_newest.unwrap().view_rat())
                    && ell.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
            }
        ))
}

pub open spec fn one_sided_step1_post_inv(
    interval: Interval,
    const_upper: Option<UpperBound>,
    q: Seq<(ExactRat, LowerBound)>,
    hist: Seq<OneSidedLowerInput>,
    input: OneSidedLowerInput,
    w: Seq<int>,
    cov: Seq<int>,
) -> bool {
    let hist_next = hist.push(input);
    &&& w.len() == q.len()
    &&& cov.len() == hist.len()
    &&& (hist.len() == 0 ==> q.len() == 0)
    &&& (forall|idx: int| 0 <= idx < q.len() ==> (
        0 <= (#[trigger] w[idx]) < hist.len()
        && one_sided_anchor_live_spec(const_upper, hist_next, w[idx])
        && rat_eq(q[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
        && rat_le(q[idx].0.view_rat(), input.ts.view_rat())
        && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&q[idx].1)
        && q[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
    ))
    &&& (forall|j: int| 0 <= j < hist.len()
        && one_sided_anchor_live_spec(const_upper, hist_next, j)
        && interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
        ==> (
            0 <= cov[j] < q.len()
            && rat_le(hist_next[j].ts.view_rat(), q[cov[j]].0.view_rat())
            && q[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
        ))
}

pub open spec fn one_sided_pre_expiry_inv(
    interval: Interval,
    const_upper: Option<UpperBound>,
    q: Seq<(ExactRat, LowerBound)>,
    hist_next: Seq<OneSidedLowerInput>,
    now_ts: ExactRat,
    w: Seq<int>,
    cov: Seq<int>,
) -> bool {
    let old_hist = hist_next.drop_last();
    &&& w.len() == q.len()
    &&& cov.len() == hist_next.len()
    &&& (forall|idx: int| 0 <= idx < q.len() ==> (
        0 <= (#[trigger] w[idx]) < hist_next.len()
        && one_sided_anchor_live_spec(const_upper, hist_next, w[idx])
        && rat_eq(q[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
        && rat_le(q[idx].0.view_rat(), now_ts.view_rat())
        && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&q[idx].1)
        && q[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
    ))
    &&& (forall|j: int| 0 <= j < hist_next.len()
        && one_sided_anchor_live_spec(const_upper, hist_next, j)
        && (j < old_hist.len() ==> interval.upper_ok_spec(rat_sub(old_hist.last().ts.view_rat(), (#[trigger] old_hist[j]).ts.view_rat())))
        && interval.upper_ok_spec(rat_sub(now_ts.view_rat(), hist_next[j].ts.view_rat()))
        ==> (
            0 <= cov[j] < q.len()
            && rat_le(hist_next[j].ts.view_rat(), q[cov[j]].0.view_rat())
            && q[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
        ))
}

impl OneSidedSharedSinceDeque {
    pub closed spec fn interval_spec(&self) -> Interval {
        self.interval
    }

    pub closed spec fn const_upper_spec(&self) -> Option<UpperBound> {
        self.const_upper
    }

    pub closed spec fn queue_spec(&self) -> Seq<(ExactRat, LowerBound)> {
        qv_lower_seq(self.queue)
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.interval_spec().well_formed_spec()
            && self.interval_spec().contains_rat_spec(rat_zero())
            && eff_upper_spec(self.const_upper_spec()).wf()
            && one_sided_queue_ordered_spec(self.queue_spec())
    }

    pub open spec fn inv_spec(&self, hist: Seq<OneSidedLowerInput>) -> bool {
        self.wf_spec()
            && one_sided_hist_mono_spec(hist)
            && exists|w: Seq<int>, cov: Seq<int>|
                one_sided_witness_inv(
                    self.interval_spec(),
                    self.const_upper_spec(),
                    self.queue_spec(),
                    hist,
                    w,
                    cov,
                )
    }

    pub fn try_new(interval: Interval, const_upper: Option<UpperBound>) -> (res: Option<Self>)
        requires
            interval.wf(),
            eff_upper_spec(const_upper).wf(),
        ensures
            res.is_some() <==> (interval.well_formed_spec() && interval.contains_rat_spec(rat_zero())),
            match res {
                Some(st) => {
                    st.inv_spec(Seq::empty())
                        && st.interval_spec() == interval
                        && st.const_upper_spec() == const_upper
                }
                None => true,
            },
    {
        let zero = ExactRat::zero();
        if interval.is_well_formed() && interval.contains(&zero) {
            let st = OneSidedSharedSinceDeque {
                interval,
                const_upper,
                queue: qv_lower_new(),
            };
            proof {
                let w = Seq::<int>::empty();
                let cov = Seq::<int>::empty();
                assert(one_sided_witness_inv(st.interval, st.const_upper, qv_lower_seq(st.queue), Seq::empty(), w, cov));
            }
            Some(st)
        } else {
            None
        }
    }

    pub fn new(interval: Interval, const_upper: Option<UpperBound>) -> (res: Self)
        requires
            interval.well_formed_spec(),
            interval.contains_rat_spec(rat_zero()),
            eff_upper_spec(const_upper).wf(),
        ensures
            res.inv_spec(Seq::empty()),
            res.interval_spec() == interval,
            res.const_upper_spec() == const_upper,
    {
        let st = OneSidedSharedSinceDeque {
            interval,
            const_upper,
            queue: qv_lower_new(),
        };
        proof {
            let w = Seq::<int>::empty();
            let cov = Seq::<int>::empty();
            assert(one_sided_witness_inv(st.interval, st.const_upper, qv_lower_seq(st.queue), Seq::empty(), w, cov));
        }
        st
    }

    pub fn interval(&self) -> (res: &Interval)
        ensures
            *res == self.interval_spec(),
    {
        &self.interval
    }

    pub fn const_upper(&self) -> (res: &Option<UpperBound>)
        ensures
            *res == self.const_upper_spec(),
    {
        &self.const_upper
    }

    pub fn clone_state(&self) -> (res: Self)
        requires
            self.wf_spec(),
        ensures
            res.wf_spec(),
            res.interval_spec() == self.interval_spec(),
            res.const_upper_spec() == self.const_upper_spec(),
            res.queue_spec() == self.queue_spec(),
    {
        let cu = match &self.const_upper {
            Some(u) => Some(match u {
                UpperBound::PosInf => UpperBound::PosInf,
                UpperBound::Finite { val, strict } => UpperBound::Finite {
                    val: val.clone_rat(),
                    strict: *strict,
                },
            }),
            None => None,
        };
        OneSidedSharedSinceDeque {
            interval: self.interval.clone_interval(),
            const_upper: cu,
            queue: qv_lower_clone(&self.queue),
        }
    }

    pub fn queue_len(&self) -> (n: usize)
        ensures
            n == self.queue_spec().len(),
    {
        qv_lower_len(&self.queue)
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.queue_spec().len(),
    {
        self.queue_len()
    }

    pub fn is_empty(&self) -> (b: bool)
        ensures
            b == (self.queue_spec().len() == 0),
    {
        self.queue_len() == 0
    }

    /// Pure transition delegating to verified `step_in_place` (`[M-16]` single-body).
    pub fn step_pure(
        &self,
        input: &OneSidedLowerInput,
        Ghost(hist): Ghost<Seq<OneSidedLowerInput>>,
    ) -> (res: (bool, Self))
        requires
            self.inv_spec(hist),
            input.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
        ensures
            res.1.inv_spec(hist.push(*input)),
            res.1.interval_spec() == self.interval_spec(),
            res.1.const_upper_spec() == self.const_upper_spec(),
            res.0 == one_sided_shared_since_spec(self.interval_spec(), self.const_upper_spec(), hist.push(*input)),
    {
        let mut next = self.clone_state();
        proof {
            let (w, cov) = choose|w: Seq<int>, cov: Seq<int>|
                one_sided_witness_inv(self.interval, self.const_upper, qv_lower_seq(self.queue), hist, w, cov);
            assert(one_sided_witness_inv(next.interval, next.const_upper, qv_lower_seq(next.queue), hist, w, cov));
        }
        let ans = next.step_in_place(input, Ghost(hist));
        (ans, next)
    }

    proof fn lemma_live_push_fwd(
        const_upper: Option<UpperBound>,
        hist: Seq<OneSidedLowerInput>,
        input: OneSidedLowerInput,
        j: int,
    )
        requires
            0 <= j < hist.len(),
            one_sided_anchor_live_spec(const_upper, hist, j),
            input.alpha_guard,
            bounds_nonempty_spec(one_sided_eff_alpha_lo_spec(input), eff_upper_spec(const_upper)),
        ensures
            one_sided_anchor_live_spec(const_upper, hist.push(input), j),
    {
        let h2 = hist.push(input);
        let cu = eff_upper_spec(const_upper);
        assert(h2[j] == hist[j]);
        assert forall|k: int| j < k < h2.len()
            implies (#[trigger] h2[k]).alpha_guard && bounds_nonempty_spec(one_sided_eff_alpha_lo_spec(h2[k]), cu) by {
            if k < hist.len() {
                assert(h2[k] == hist[k]);
            } else {
                assert(h2[k] == input);
            }
        };
    }

    proof fn lemma_live_push_bwd(
        const_upper: Option<UpperBound>,
        hist: Seq<OneSidedLowerInput>,
        input: OneSidedLowerInput,
        j: int,
    )
        requires
            0 <= j < hist.len(),
            one_sided_anchor_live_spec(const_upper, hist.push(input), j),
        ensures
            one_sided_anchor_live_spec(const_upper, hist, j),
    {
        let h2 = hist.push(input);
        let cu = eff_upper_spec(const_upper);
        assert(h2[j] == hist[j]);
        assert forall|k: int| j < k < hist.len()
            implies (#[trigger] hist[k]).alpha_guard && bounds_nonempty_spec(one_sided_eff_alpha_lo_spec(hist[k]), cu) by {
            assert(h2[k] == hist[k]);
        };
    }

    proof fn lemma_step1_lift_init(
        interval: Interval,
        const_upper: Option<UpperBound>,
        q: Seq<(ExactRat, LowerBound)>,
        hist: Seq<OneSidedLowerInput>,
        input: OneSidedLowerInput,
        w: Seq<int>,
        cov: Seq<int>,
    )
        requires
            interval.well_formed_spec(),
            interval.contains_rat_spec(rat_zero()),
            eff_upper_spec(const_upper).wf(),
            one_sided_queue_ordered_spec(q),
            one_sided_hist_mono_spec(hist),
            input.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
            one_sided_witness_inv(interval, const_upper, q, hist, w, cov),
            input.alpha_guard,
            bounds_nonempty_spec(one_sided_eff_alpha_lo_spec(input), eff_upper_spec(const_upper)),
        ensures
            one_sided_step1_loop_inv(interval, const_upper, q, hist, input, None, w, cov, -1),
    {
        let hist_next = hist.push(input);
        let ell = one_sided_eff_alpha_lo_spec(input);
        if hist.len() > 0 {
            assert forall|idx: int| 0 <= idx < q.len() implies (
                0 <= (#[trigger] w[idx]) < hist.len()
                && one_sided_anchor_live_spec(const_upper, hist_next, w[idx])
                && rat_eq(q[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                && rat_le(q[idx].0.view_rat(), input.ts.view_rat())
                && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&max_lower_spec(q[idx].1, ell))
                && max_lower_spec(q[idx].1, ell).le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
            ) by {
                let j = w[idx];
                Self::lemma_live_push_fwd(const_upper, hist, input, j);
                assert(hist_next[j] == hist[j]);
                ExactRat::lemma_rat_le_trans(q[idx].0.view_rat(), hist.last().ts.view_rat(), input.ts.view_rat());
                lemma_one_sided_suffix_max_lower_push(hist, input, j, hist.len() as int);
                lemma_one_sided_suffix_max_lower_wf(hist, j, hist.len() as int);
                let prev_l = one_sided_suffix_max_lower_spec(hist, j, hist.len() as int);
                lemma_max_lower_mono(prev_l, q[idx].1, ell);
                lemma_max_lower_mono(q[idx].1, prev_l, ell);
            };
            assert forall|j: int| 0 <= j < hist.len()
                && one_sided_anchor_live_spec(const_upper, hist_next, j)
                && interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
                implies (
                    if cov[j] >= 0 {
                        0 <= cov[j] < q.len()
                            && rat_le(hist_next[j].ts.view_rat(), q[cov[j]].0.view_rat())
                            && max_lower_spec(q[cov[j]].1, ell).le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                    } else {
                        false
                    }
                ) by {
                Self::lemma_live_push_bwd(const_upper, hist, input, j);
                assert(hist_next[j] == hist[j]);
                assert(0 <= cov[j] < q.len());
                lemma_one_sided_suffix_max_lower_push(hist, input, j, hist.len() as int);
                lemma_one_sided_suffix_max_lower_wf(hist, j, hist.len() as int);
                lemma_max_lower_mono(q[cov[j]].1, one_sided_suffix_max_lower_spec(hist, j, hist.len() as int), ell);
            };
        }
    }

    fn step1_prefix_elevate(
        &mut self,
        input: &OneSidedLowerInput,
        const_upper_eff: &UpperBound,
        Ghost(hist): Ghost<Seq<OneSidedLowerInput>>,
        Ghost(w_in): Ghost<Seq<int>>,
        Ghost(cov_in): Ghost<Seq<int>>,
    ) -> (res: Ghost<(Seq<int>, Seq<int>)>)
        requires
            old(self).wf_spec(),
            one_sided_hist_mono_spec(hist),
            input.wf(),
            const_upper_eff.wf(),
            *const_upper_eff == eff_upper_spec(old(self).const_upper),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
            one_sided_witness_inv(
                old(self).interval,
                old(self).const_upper,
                qv_lower_seq(old(self).queue),
                hist,
                w_in,
                cov_in,
            ),
        ensures
            final(self).wf_spec(),
            final(self).interval == old(self).interval,
            final(self).const_upper == old(self).const_upper,
            one_sided_step1_post_inv(
                old(self).interval,
                old(self).const_upper,
                qv_lower_seq(final(self).queue),
                hist,
                *input,
                res@.0,
                res@.1,
            ),
    {
        let ghost hist_next = hist.push(*input);
        let ell = one_sided_eff_alpha_lo(input);
        let alpha_ok = input.alpha_guard && bounds_nonempty(&ell, const_upper_eff);

        if !alpha_ok {
            qv_lower_clear(&mut self.queue);
            let ghost w_out = Seq::<int>::empty();
            let ghost cov_out = Seq::new(hist.len(), |_j: int| -1int);
            proof {
                assert forall|j: int| 0 <= j < hist.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                    implies false by {
                    assert(hist_next[hist.len() as int] == *input);
                };
            }
            return Ghost((w_out, cov_out));
        }

        let ghost mut w: Seq<int> = w_in;
        let ghost mut cov: Seq<int> = cov_in;
        let ghost mut j_newest: int = -1int;

        proof {
            Self::lemma_step1_lift_init(
                self.interval,
                self.const_upper,
                qv_lower_seq(self.queue),
                hist,
                *input,
                w,
                cov,
            );
        }

        let mut ts_newest: Option<ExactRat> = None;
        let mut elev_done: bool = false;
        while !elev_done
            invariant
                self.wf_spec(),
                one_sided_hist_mono_spec(hist),
                input.wf(),
                forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
                const_upper_eff.wf(),
                *const_upper_eff == eff_upper_spec(self.const_upper),
                ell.wf(),
                ell == one_sided_eff_alpha_lo_spec(*input),
                alpha_ok,
                hist_next == hist.push(*input),
                one_sided_step1_loop_inv(
                    self.interval,
                    self.const_upper,
                    qv_lower_seq(self.queue),
                    hist,
                    *input,
                    ts_newest,
                    w,
                    cov,
                    j_newest,
                ),
                elev_done ==> (
                    qv_lower_seq(self.queue).len() == 0
                    || !qv_lower_seq(self.queue)[0].1.le_spec(&ell)
                ),
            decreases (if !elev_done { 1int } else { 0int }), qv_lower_seq(self.queue).len(),
        {
            match qv_lower_front(&self.queue) {
                None => {
                    elev_done = true;
                }
                Some(front) => {
                    if front.1.le_bound(&ell) {
                        let ghost pre_q = qv_lower_seq(self.queue);
                        let ghost pre_w = w;
                        let ghost pre_cov = cov;
                        let ghost pre_ts_newest = ts_newest;
                        let _ = qv_lower_pop_front(&mut self.queue);
                        proof {
                            let p = pre_q[0];
                            assert(p.1.le_spec(&ell));
                            assert(max_lower_spec(p.1, ell) == ell);
                            j_newest = pre_w[0];
                            w = pre_w.drop_first();
                            cov = Seq::new(hist.len(), |j: int|
                                if pre_cov[j] <= 0 { -1int } else { pre_cov[j] - 1 }
                            );
                            if qv_lower_seq(self.queue).len() > 0 {
                                assert(qv_lower_seq(self.queue)[0] == pre_q[1]);
                                assert(rat_le(p.0.view_rat(), pre_q[1].0.view_rat()));
                            }
                            assert forall|idx: int| 0 <= idx < qv_lower_seq(self.queue).len() implies (
                                0 <= (#[trigger] w[idx]) < hist.len()
                                && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                                && rat_eq(qv_lower_seq(self.queue)[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                                && rat_le(qv_lower_seq(self.queue)[idx].0.view_rat(), input.ts.view_rat())
                                && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&max_lower_spec(qv_lower_seq(self.queue)[idx].1, ell))
                                && max_lower_spec(qv_lower_seq(self.queue)[idx].1, ell).le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
                            ) by {
                                assert(qv_lower_seq(self.queue)[idx] == pre_q[idx + 1]);
                                assert(w[idx] == pre_w[idx + 1]);
                            };
                            assert forall|j: int| 0 <= j < hist.len()
                                && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                                && self.interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
                                implies (
                                    if cov[j] >= 0 {
                                        0 <= cov[j] < qv_lower_seq(self.queue).len()
                                            && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov[j]].0.view_rat())
                                            && max_lower_spec(qv_lower_seq(self.queue)[cov[j]].1, ell).le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                                    } else {
                                        rat_le(hist_next[j].ts.view_rat(), p.0.view_rat())
                                            && ell.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                                    }
                                ) by {
                                if pre_cov[j] > 0 {
                                    assert(qv_lower_seq(self.queue)[cov[j]] == pre_q[pre_cov[j]]);
                                } else if pre_cov[j] < 0 {
                                    let old_tsn = pre_ts_newest.unwrap();
                                    assert(rat_le(old_tsn.view_rat(), p.0.view_rat()));
                                    ExactRat::lemma_rat_le_trans(hist_next[j].ts.view_rat(), old_tsn.view_rat(), p.0.view_rat());
                                }
                            };
                        }
                        ts_newest = Some(front.0);
                    } else {
                        elev_done = true;
                    }
                }
            }
        }

        if let Some(tsn) = ts_newest {
            let ghost pre_q = qv_lower_seq(self.queue);
            let ghost pre_w = w;
            let ghost pre_cov = cov;
            qv_lower_push_front(&mut self.queue, (tsn, ell.clone_bound()));
            proof {
                w = seq![j_newest] + pre_w;
                cov = Seq::new(hist.len(), |j: int|
                    if pre_cov[j] < 0 { 0int } else { pre_cov[j] + 1 }
                );
                let q_after = qv_lower_seq(self.queue);
                assert(q_after[0] == (tsn, ell));
                assert forall|i: int| 1 <= i < q_after.len() implies q_after[i] == pre_q[i - 1] by {};
                assert forall|a: int, b: int| 0 <= a < b < q_after.len()
                    implies rat_le((#[trigger] q_after[a]).0.view_rat(), (#[trigger] q_after[b]).0.view_rat()) by {
                    if a == 0 {
                        if b == 1 {
                            assert(rat_le(tsn.view_rat(), pre_q[0].0.view_rat()));
                        } else {
                            ExactRat::lemma_rat_le_trans(tsn.view_rat(), pre_q[0].0.view_rat(), pre_q[b - 1].0.view_rat());
                        }
                    }
                };
                assert forall|a: int, b: int| 0 <= a < b < q_after.len()
                    implies (#[trigger] q_after[a]).1.le_spec(&(#[trigger] q_after[b]).1) by {
                    if a == 0 {
                        lemma_le_lower_total(ell, pre_q[0].1);
                        if b > 1 {
                            crv_core::rqc::lemma_le_lower_trans(ell, pre_q[0].1, pre_q[b - 1].1);
                        }
                    }
                };
                assert forall|idx: int| 0 <= idx < q_after.len()
                    implies max_lower_spec(q_after[idx].1, ell) == q_after[idx].1 by {
                    if idx == 0 {
                        lemma_le_lower_refl(ell);
                    } else if pre_q.len() > 0 {
                        assert(!pre_q[0].1.le_spec(&ell));
                        if idx > 1 && pre_q[idx - 1].1.le_spec(&ell) {
                            crv_core::rqc::lemma_le_lower_trans(pre_q[0].1, pre_q[idx - 1].1, ell);
                        }
                    }
                };
                assert forall|idx: int| 0 <= idx < q_after.len() implies (
                    0 <= (#[trigger] w[idx]) < hist.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                    && rat_eq(q_after[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                    && rat_le(q_after[idx].0.view_rat(), input.ts.view_rat())
                    && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&q_after[idx].1)
                    && q_after[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
                ) by {
                    if idx > 0 {
                        assert(w[idx] == pre_w[idx - 1]);
                    }
                };
                assert forall|j: int| 0 <= j < hist.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                    && self.interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
                    implies (
                        0 <= cov[j] < q_after.len()
                        && rat_le(hist_next[j].ts.view_rat(), q_after[cov[j]].0.view_rat())
                        && q_after[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                    ) by {
                    if pre_cov[j] >= 0 {
                        assert(q_after[cov[j]] == pre_q[pre_cov[j]]);
                    }
                };
            }
        } else {
            proof {
                let q1 = qv_lower_seq(self.queue);
                assert forall|idx: int| 0 <= idx < q1.len()
                    implies max_lower_spec(q1[idx].1, ell) == q1[idx].1 by {
                    assert(!q1[0].1.le_spec(&ell));
                    if idx > 0 && q1[idx].1.le_spec(&ell) {
                        crv_core::rqc::lemma_le_lower_trans(q1[0].1, q1[idx].1, ell);
                    }
                };
            }
        }
        Ghost((w, cov))
    }

    fn step2_push_beta(
        &mut self,
        input: &OneSidedLowerInput,
        const_upper_eff: &UpperBound,
        Ghost(hist): Ghost<Seq<OneSidedLowerInput>>,
        Ghost(w_in): Ghost<Seq<int>>,
        Ghost(cov_in): Ghost<Seq<int>>,
    ) -> (res: Ghost<(Seq<int>, Seq<int>)>)
        requires
            old(self).wf_spec(),
            one_sided_hist_mono_spec(hist),
            input.wf(),
            const_upper_eff.wf(),
            *const_upper_eff == eff_upper_spec(old(self).const_upper),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
            one_sided_step1_post_inv(
                old(self).interval,
                old(self).const_upper,
                qv_lower_seq(old(self).queue),
                hist,
                *input,
                w_in,
                cov_in,
            ),
        ensures
            final(self).wf_spec(),
            final(self).interval == old(self).interval,
            final(self).const_upper == old(self).const_upper,
            one_sided_pre_expiry_inv(
                old(self).interval,
                old(self).const_upper,
                qv_lower_seq(final(self).queue),
                hist.push(*input),
                input.ts,
                res@.0,
                res@.1,
            ),
    {
        let ghost hist_next = hist.push(*input);
        let b = one_sided_eff_beta_lo(input);
        let beta_ok = input.beta_guard && bounds_nonempty(&b, const_upper_eff);

        if !beta_ok {
            let ghost cov_out = cov_in.push(-1int);
            proof {
                assert(hist_next.drop_last() =~= hist);
                assert forall|j: int| 0 <= j < hist_next.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                    && (j < hist.len() ==> self.interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat())))
                    && self.interval.upper_ok_spec(rat_sub(input.ts.view_rat(), hist_next[j].ts.view_rat()))
                    implies (
                        0 <= cov_out[j] < qv_lower_seq(self.queue).len()
                        && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov_out[j]].0.view_rat())
                        && qv_lower_seq(self.queue)[cov_out[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                    ) by {
                    if j == hist.len() as int {
                        assert(hist_next[j] == *input);
                        assert(false);
                    }
                };
            }
            return Ghost((w_in, cov_out));
        }

        let ghost mut w: Seq<int> = w_in;
        let ghost mut cov: Seq<int> = cov_in;
        let mut pop_done: bool = false;
        while !pop_done
            invariant
                self.wf_spec(),
                one_sided_hist_mono_spec(hist),
                input.wf(),
                forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
                const_upper_eff.wf(),
                *const_upper_eff == eff_upper_spec(self.const_upper),
                b.wf(),
                b == one_sided_eff_beta_lo_spec(*input),
                beta_ok,
                hist_next == hist.push(*input),
                w.len() == qv_lower_seq(self.queue).len(),
                cov.len() == hist.len(),
                forall|idx: int| 0 <= idx < qv_lower_seq(self.queue).len() ==> (
                    0 <= (#[trigger] w[idx]) < hist.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                    && rat_eq(qv_lower_seq(self.queue)[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                    && rat_le(qv_lower_seq(self.queue)[idx].0.view_rat(), input.ts.view_rat())
                    && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&qv_lower_seq(self.queue)[idx].1)
                    && qv_lower_seq(self.queue)[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
                ),
                forall|j: int| 0 <= j < hist.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                    && self.interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
                    ==> (
                        if cov[j] >= 0 {
                            0 <= cov[j] < qv_lower_seq(self.queue).len()
                                && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov[j]].0.view_rat())
                                && qv_lower_seq(self.queue)[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                        } else {
                            rat_le(hist_next[j].ts.view_rat(), input.ts.view_rat())
                                && b.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                        }
                    ),
                pop_done ==> (
                    qv_lower_seq(self.queue).len() == 0
                    || !b.le_spec(&qv_lower_seq(self.queue).last().1)
                ),
            decreases (if !pop_done { 1int } else { 0int }), qv_lower_seq(self.queue).len(),
        {
            match qv_lower_back(&self.queue) {
                None => {
                    pop_done = true;
                }
                Some(back) => {
                    if b.le_bound(&back.1) {
                        let ghost pre_q = qv_lower_seq(self.queue);
                        let ghost pre_w = w;
                        let ghost pre_cov = cov;
                        let _ = qv_lower_pop_back(&mut self.queue);
                        proof {
                            let last_idx = pre_q.len() - 1;
                            assert(back == pre_q[last_idx]);
                            w = pre_w.drop_last();
                            cov = Seq::new(hist.len(), |j: int|
                                if pre_cov[j] == last_idx { -1int } else { pre_cov[j] }
                            );
                            assert forall|idx: int| 0 <= idx < qv_lower_seq(self.queue).len() implies (
                                0 <= (#[trigger] w[idx]) < hist.len()
                                && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                                && rat_eq(qv_lower_seq(self.queue)[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                                && rat_le(qv_lower_seq(self.queue)[idx].0.view_rat(), input.ts.view_rat())
                                && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&qv_lower_seq(self.queue)[idx].1)
                                && qv_lower_seq(self.queue)[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
                            ) by {
                                assert(qv_lower_seq(self.queue)[idx] == pre_q[idx]);
                            };
                            assert forall|j: int| 0 <= j < hist.len()
                                && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                                && self.interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat()))
                                implies (
                                    if cov[j] >= 0 {
                                        0 <= cov[j] < qv_lower_seq(self.queue).len()
                                            && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov[j]].0.view_rat())
                                            && qv_lower_seq(self.queue)[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                                    } else {
                                        rat_le(hist_next[j].ts.view_rat(), input.ts.view_rat())
                                            && b.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                                    }
                                ) by {
                                if pre_cov[j] == last_idx {
                                    let _ = pre_w[last_idx];
                                    ExactRat::lemma_rat_le_trans(hist_next[j].ts.view_rat(), pre_q[last_idx].0.view_rat(), input.ts.view_rat());
                                    assert forall|k: int| 0 <= k < hist_next.len() implies (#[trigger] hist_next[k]).wf() by {
                                        if k < hist.len() { assert(hist_next[k] == hist[k]); }
                                    };
                                    lemma_one_sided_suffix_max_lower_wf(hist_next, j, hist_next.len() as int);
                                    crv_core::rqc::lemma_le_lower_trans(b, pre_q[last_idx].1, one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int));
                                } else if pre_cov[j] >= 0 {
                                    assert(qv_lower_seq(self.queue)[cov[j]] == pre_q[pre_cov[j]]);
                                }
                            };
                        }
                    } else {
                        pop_done = true;
                    }
                }
            }
        }

        let ghost pre_q = qv_lower_seq(self.queue);
        let ghost pre_w = w;
        let ghost pre_cov = cov;
        qv_lower_push_back(&mut self.queue, (input.ts.clone_rat(), b.clone_bound()));
        proof {
            let q2 = qv_lower_seq(self.queue);
            let new_idx = q2.len() - 1;
            let j_new = hist.len() as int;
            w = pre_w.push(j_new);
            cov = Seq::new(hist.len(), |j: int|
                if pre_cov[j] < 0 { new_idx } else { pre_cov[j] }
            ).push(new_idx);
            assert(q2[new_idx] == (input.ts, b));
            assert forall|i: int, j: int| 0 <= i < j < q2.len()
                implies rat_le((#[trigger] q2[i]).0.view_rat(), (#[trigger] q2[j]).0.view_rat()) by {
                if j == new_idx {
                    assert(q2[i] == pre_q[i]);
                    let _ = pre_w[i];
                }
            };
            assert forall|i: int, j: int| 0 <= i < j < q2.len()
                implies (#[trigger] q2[i]).1.le_spec(&(#[trigger] q2[j]).1) by {
                if j == new_idx {
                    assert(q2[i] == pre_q[i]);
                    lemma_le_lower_total(pre_q.last().1, b);
                    if i < pre_q.len() - 1 {
                        crv_core::rqc::lemma_le_lower_trans(pre_q[i].1, pre_q.last().1, b);
                    }
                }
            };
            ExactRat::lemma_rat_order_total(input.ts.view_rat(), input.ts.view_rat());
            lemma_le_lower_refl(b);
            assert(hist_next[j_new] == *input);
            assert(one_sided_anchor_live_spec(self.const_upper, hist_next, j_new));
            assert(one_sided_suffix_max_lower_spec(hist_next, j_new, hist_next.len() as int) == b);
            assert(hist_next.drop_last() =~= hist);
            assert forall|idx: int| 0 <= idx < q2.len() implies (
                0 <= (#[trigger] w[idx]) < hist_next.len()
                && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                && rat_eq(q2[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                && rat_le(q2[idx].0.view_rat(), input.ts.view_rat())
                && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&q2[idx].1)
                && q2[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
            ) by {
                if idx < new_idx {
                    assert(q2[idx] == pre_q[idx]);
                }
            };
            assert forall|j: int| 0 <= j < hist_next.len()
                && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                && (j < hist.len() ==> self.interval.upper_ok_spec(rat_sub(hist.last().ts.view_rat(), (#[trigger] hist[j]).ts.view_rat())))
                && self.interval.upper_ok_spec(rat_sub(input.ts.view_rat(), hist_next[j].ts.view_rat()))
                implies (
                    0 <= cov[j] < q2.len()
                    && rat_le(hist_next[j].ts.view_rat(), q2[cov[j]].0.view_rat())
                    && q2[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                ) by {
                if j < hist.len() && pre_cov[j] >= 0 {
                    assert(q2[cov[j]] == pre_q[pre_cov[j]]);
                }
            };
        }
        Ghost((w, cov))
    }

    fn step3_expire_front(
        &mut self,
        input: &OneSidedLowerInput,
        Ghost(hist): Ghost<Seq<OneSidedLowerInput>>,
        Ghost(w_in): Ghost<Seq<int>>,
        Ghost(cov_in): Ghost<Seq<int>>,
    )
        requires
            old(self).wf_spec(),
            one_sided_hist_mono_spec(hist),
            input.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
            one_sided_pre_expiry_inv(
                old(self).interval,
                old(self).const_upper,
                qv_lower_seq(old(self).queue),
                hist.push(*input),
                input.ts,
                w_in,
                cov_in,
            ),
        ensures
            final(self).inv_spec(hist.push(*input)),
            final(self).interval == old(self).interval,
            final(self).const_upper == old(self).const_upper,
    {
        let ghost hist_next = hist.push(*input);
        let ghost mut w: Seq<int> = w_in;
        let ghost mut cov: Seq<int> = cov_in;

        proof {
            assert(one_sided_hist_mono_spec(hist_next)) by {
                assert forall|i: int| 0 <= i < hist_next.len() implies (#[trigger] hist_next[i]).wf() by {
                    if i < hist.len() { assert(hist_next[i] == hist[i]); }
                };
                assert forall|i: int, j: int|
                    0 <= i < j < hist_next.len()
                    implies rat_le((#[trigger] hist_next[i]).ts.view_rat(), (#[trigger] hist_next[j]).ts.view_rat()) by {
                    if j < hist.len() {
                        assert(hist_next[i] == hist[i] && hist_next[j] == hist[j]);
                    } else {
                        assert(hist_next[i] == hist[i] && hist_next[j] == *input);
                    }
                };
            };
            assert(hist_next.drop_last() =~= hist);
            assert(hist_next.last() == *input);
            assert forall|j: int| 0 <= j < hist_next.len()
                && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                && self.interval.upper_ok_spec(rat_sub(hist_next.last().ts.view_rat(), (#[trigger] hist_next[j]).ts.view_rat()))
                implies (
                    0 <= cov[j] < qv_lower_seq(self.queue).len()
                    && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov[j]].0.view_rat())
                    && qv_lower_seq(self.queue)[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                ) by {
                if j < hist.len() {
                    let prev_ts = hist.last().ts.view_rat();
                    let now_ts = input.ts.view_rat();
                    let j_ts = hist[j].ts.view_rat();
                    let d_prev = rat_sub(prev_ts, j_ts);
                    let d_now = rat_sub(now_ts, j_ts);
                    lemma_rat_sub_mono_left(prev_ts, now_ts, j_ts);
                    self.interval.lemma_upper_ok_anti(d_prev, d_now);
                }
            };
        }

        let mut exp_done: bool = false;
        while !exp_done
            invariant
                self.wf_spec(),
                one_sided_hist_mono_spec(hist_next),
                input.wf(),
                hist_next == hist.push(*input),
                hist_next.last() == *input,
                w.len() == qv_lower_seq(self.queue).len(),
                cov.len() == hist_next.len(),
                forall|idx: int| 0 <= idx < qv_lower_seq(self.queue).len() ==> (
                    0 <= (#[trigger] w[idx]) < hist_next.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                    && rat_eq(qv_lower_seq(self.queue)[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                    && rat_le(qv_lower_seq(self.queue)[idx].0.view_rat(), input.ts.view_rat())
                    && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&qv_lower_seq(self.queue)[idx].1)
                    && qv_lower_seq(self.queue)[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
                ),
                forall|j: int| 0 <= j < hist_next.len()
                    && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                    && self.interval.upper_ok_spec(rat_sub(hist_next.last().ts.view_rat(), (#[trigger] hist_next[j]).ts.view_rat()))
                    ==> (
                        0 <= cov[j] < qv_lower_seq(self.queue).len()
                        && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov[j]].0.view_rat())
                        && qv_lower_seq(self.queue)[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                    ),
                exp_done ==> forall|idx: int| 0 <= idx < qv_lower_seq(self.queue).len() ==>
                    self.interval.upper_ok_spec(rat_sub(input.ts.view_rat(), (#[trigger] qv_lower_seq(self.queue)[idx]).0.view_rat())),
            decreases (if !exp_done { 1int } else { 0int }), qv_lower_seq(self.queue).len(),
        {
            match qv_lower_front(&self.queue) {
                None => {
                    exp_done = true;
                }
                Some(front) => {
                    let delta = input.ts.sub(&front.0);
                    if self.interval.upper_ok(&delta) {
                        proof {
                            let q_cur = qv_lower_seq(self.queue);
                            let d0 = rat_sub(input.ts.view_rat(), q_cur[0].0.view_rat());
                            assert(rat_wf(d0)) by (nonlinear_arith)
                                requires input.ts.view_rat().1 > 0, q_cur[0].0.view_rat().1 > 0,
                                    d0.1 == input.ts.view_rat().1 * q_cur[0].0.view_rat().1;
                            let dv = delta.view_rat();
                            assert(rat_le(d0, dv)) by (nonlinear_arith)
                                requires dv.1 > 0, d0.1 > 0, dv.0 * d0.1 == d0.0 * dv.1;
                            self.interval.lemma_upper_ok_anti(d0, dv);
                            assert forall|idx: int| 0 <= idx < q_cur.len()
                                implies self.interval.upper_ok_spec(rat_sub(input.ts.view_rat(), (#[trigger] q_cur[idx]).0.view_rat())) by {
                                if idx > 0 {
                                    let di = rat_sub(input.ts.view_rat(), q_cur[idx].0.view_rat());
                                    assert(rat_wf(di)) by (nonlinear_arith)
                                        requires input.ts.view_rat().1 > 0, q_cur[idx].0.view_rat().1 > 0,
                                            di.1 == input.ts.view_rat().1 * q_cur[idx].0.view_rat().1;
                                    assert(rat_le(di, d0)) by (nonlinear_arith)
                                        requires input.ts.view_rat().1 > 0, q_cur[0].0.view_rat().1 > 0, q_cur[idx].0.view_rat().1 > 0,
                                            q_cur[0].0.view_rat().0 * q_cur[idx].0.view_rat().1 <= q_cur[idx].0.view_rat().0 * q_cur[0].0.view_rat().1,
                                            d0.0 == input.ts.view_rat().0 * q_cur[0].0.view_rat().1 - q_cur[0].0.view_rat().0 * input.ts.view_rat().1,
                                            d0.1 == input.ts.view_rat().1 * q_cur[0].0.view_rat().1,
                                            di.0 == input.ts.view_rat().0 * q_cur[idx].0.view_rat().1 - q_cur[idx].0.view_rat().0 * input.ts.view_rat().1,
                                            di.1 == input.ts.view_rat().1 * q_cur[idx].0.view_rat().1;
                                    self.interval.lemma_upper_ok_anti(di, d0);
                                }
                            };
                        }
                        exp_done = true;
                    } else {
                        let ghost pre_q = qv_lower_seq(self.queue);
                        let ghost pre_w = w;
                        let ghost pre_cov = cov;
                        let _ = qv_lower_pop_front(&mut self.queue);
                        proof {
                            w = pre_w.drop_first();
                            cov = Seq::new(hist_next.len(), |j: int| pre_cov[j] - 1);
                            let d0 = rat_sub(input.ts.view_rat(), pre_q[0].0.view_rat());
                            assert(rat_wf(d0)) by (nonlinear_arith)
                                requires input.ts.view_rat().1 > 0, pre_q[0].0.view_rat().1 > 0,
                                    d0.1 == input.ts.view_rat().1 * pre_q[0].0.view_rat().1;
                            let dv = delta.view_rat();
                            assert(!self.interval.upper_ok_spec(d0)) by {
                                if self.interval.upper_ok_spec(d0) {
                                    assert(rat_le(dv, d0)) by (nonlinear_arith)
                                        requires dv.1 > 0, d0.1 > 0, dv.0 * d0.1 == d0.0 * dv.1;
                                    self.interval.lemma_upper_ok_anti(dv, d0);
                                }
                            };
                            assert forall|idx: int| 0 <= idx < qv_lower_seq(self.queue).len() implies (
                                0 <= (#[trigger] w[idx]) < hist_next.len()
                                && one_sided_anchor_live_spec(self.const_upper, hist_next, w[idx])
                                && rat_eq(qv_lower_seq(self.queue)[idx].0.view_rat(), hist_next[w[idx]].ts.view_rat())
                                && rat_le(qv_lower_seq(self.queue)[idx].0.view_rat(), input.ts.view_rat())
                                && one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int).le_spec(&qv_lower_seq(self.queue)[idx].1)
                                && qv_lower_seq(self.queue)[idx].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, w[idx], hist_next.len() as int))
                            ) by {
                                assert(qv_lower_seq(self.queue)[idx] == pre_q[idx + 1]);
                            };
                            assert forall|j: int| 0 <= j < hist_next.len()
                                && one_sided_anchor_live_spec(self.const_upper, hist_next, j)
                                && self.interval.upper_ok_spec(rat_sub(hist_next.last().ts.view_rat(), (#[trigger] hist_next[j]).ts.view_rat()))
                                implies (
                                    0 <= cov[j] < qv_lower_seq(self.queue).len()
                                    && rat_le(hist_next[j].ts.view_rat(), qv_lower_seq(self.queue)[cov[j]].0.view_rat())
                                    && qv_lower_seq(self.queue)[cov[j]].1.le_spec(&one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int))
                                ) by {
                                if pre_cov[j] == 0 {
                                    let dj = rat_sub(input.ts.view_rat(), hist_next[j].ts.view_rat());
                                    assert(rat_wf(dj)) by (nonlinear_arith)
                                        requires input.ts.view_rat().1 > 0, hist_next[j].ts.view_rat().1 > 0,
                                            dj.1 == input.ts.view_rat().1 * hist_next[j].ts.view_rat().1;
                                    assert(rat_le(d0, dj)) by (nonlinear_arith)
                                        requires input.ts.view_rat().1 > 0, hist_next[j].ts.view_rat().1 > 0, pre_q[0].0.view_rat().1 > 0,
                                            hist_next[j].ts.view_rat().0 * pre_q[0].0.view_rat().1 <= pre_q[0].0.view_rat().0 * hist_next[j].ts.view_rat().1,
                                            d0.0 == input.ts.view_rat().0 * pre_q[0].0.view_rat().1 - pre_q[0].0.view_rat().0 * input.ts.view_rat().1,
                                            d0.1 == input.ts.view_rat().1 * pre_q[0].0.view_rat().1,
                                            dj.0 == input.ts.view_rat().0 * hist_next[j].ts.view_rat().1 - hist_next[j].ts.view_rat().0 * input.ts.view_rat().1,
                                            dj.1 == input.ts.view_rat().1 * hist_next[j].ts.view_rat().1;
                                    self.interval.lemma_upper_ok_anti(d0, dj);
                                    assert(false);
                                } else {
                                    assert(qv_lower_seq(self.queue)[cov[j]] == pre_q[pre_cov[j]]);
                                }
                            };
                        }
                    }
                }
            }
        }
        proof {
            assert(one_sided_witness_inv(
                self.interval,
                self.const_upper,
                qv_lower_seq(self.queue),
                hist_next,
                w,
                cov,
            ));
        }
    }

    fn step4_decide(
        &self,
        const_upper_eff: &UpperBound,
        Ghost(hist_next): Ghost<Seq<OneSidedLowerInput>>,
    ) -> (ans: bool)
        requires
            self.inv_spec(hist_next),
            hist_next.len() > 0,
            const_upper_eff.wf(),
            *const_upper_eff == eff_upper_spec(self.const_upper),
        ensures
            ans == one_sided_shared_since_spec(self.interval, self.const_upper, hist_next),
    {
        let ans = match qv_lower_front(&self.queue) {
            None => false,
            Some(front) => bounds_nonempty(&front.1, const_upper_eff),
        };
        proof {
            let (w, cov) = choose|w: Seq<int>, cov: Seq<int>|
                one_sided_witness_inv(self.interval, self.const_upper, qv_lower_seq(self.queue), hist_next, w, cov);
            let q_fin = qv_lower_seq(self.queue);
            let now = hist_next.last().ts;
            if ans {
                assert(q_fin.len() > 0 && bounds_nonempty_spec(q_fin[0].1, *const_upper_eff));
                let j = w[0];
                let l_j = one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int);
                lemma_one_sided_suffix_max_lower_wf(hist_next, j, hist_next.len() as int);
                lemma_bounds_nonempty_anti_left(l_j, q_fin[0].1, *const_upper_eff);
                lemma_bounds_nonempty_iff_exists_rat(l_j, *const_upper_eff);
                let x = choose|x: (int, int)| rat_wf(x) && l_j.satisfies_spec(x) && const_upper_eff.satisfies_spec(x);
                lemma_one_sided_suffix_max_lower_satisfies_iff(hist_next, j, hist_next.len() as int, x);

                let dj = rat_sub(now.view_rat(), hist_next[j].ts.view_rat());
                let d0 = rat_sub(now.view_rat(), q_fin[0].0.view_rat());
                assert(rat_wf(dj) && rat_wf(d0)) by (nonlinear_arith)
                    requires now.view_rat().1 > 0, hist_next[j].ts.view_rat().1 > 0, q_fin[0].0.view_rat().1 > 0,
                        dj.1 == now.view_rat().1 * hist_next[j].ts.view_rat().1,
                        d0.1 == now.view_rat().1 * q_fin[0].0.view_rat().1;
                assert(rat_le(dj, d0)) by (nonlinear_arith)
                    requires now.view_rat().1 > 0, hist_next[j].ts.view_rat().1 > 0, q_fin[0].0.view_rat().1 > 0,
                        q_fin[0].0.view_rat().0 * hist_next[j].ts.view_rat().1 == hist_next[j].ts.view_rat().0 * q_fin[0].0.view_rat().1,
                        d0.0 == now.view_rat().0 * q_fin[0].0.view_rat().1 - q_fin[0].0.view_rat().0 * now.view_rat().1,
                        d0.1 == now.view_rat().1 * q_fin[0].0.view_rat().1,
                        dj.0 == now.view_rat().0 * hist_next[j].ts.view_rat().1 - hist_next[j].ts.view_rat().0 * now.view_rat().1,
                        dj.1 == now.view_rat().1 * hist_next[j].ts.view_rat().1;
                self.interval.lemma_upper_ok_anti(dj, d0);
                assert(rat_le(rat_zero(), dj)) by (nonlinear_arith)
                    requires now.view_rat().1 > 0, hist_next[j].ts.view_rat().1 > 0,
                        hist_next[j].ts.view_rat().0 * now.view_rat().1 <= now.view_rat().0 * hist_next[j].ts.view_rat().1,
                        dj.0 == now.view_rat().0 * hist_next[j].ts.view_rat().1 - hist_next[j].ts.view_rat().0 * now.view_rat().1,
                        dj.1 == now.view_rat().1 * hist_next[j].ts.view_rat().1;
                self.interval.lemma_lower_ok_mono(rat_zero(), dj);
                assert(self.interval.contains_rat_spec(dj));
                assert(one_sided_shared_since_spec(self.interval, self.const_upper, hist_next));
            }
            if one_sided_shared_since_spec(self.interval, self.const_upper, hist_next) {
                let j = choose|j: int|
                    0 <= j < hist_next.len()
                    && self.interval.contains_rat_spec(rat_sub(hist_next.last().ts.view_rat(), hist_next[j].ts.view_rat()))
                    && hist_next[j].beta_guard
                    && (forall|k: int| j < k < hist_next.len() ==> (#[trigger] hist_next[k]).alpha_guard)
                    && (exists|x: (int, int)|
                        rat_wf(x)
                            && const_upper_eff.satisfies_spec(x)
                            && one_sided_eff_beta_lo_spec(hist_next[j]).satisfies_spec(x)
                            && (forall|k: int|
                                j < k < hist_next.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] hist_next[k]).satisfies_spec(x)));
                let x = choose|x: (int, int)|
                    rat_wf(x)
                    && const_upper_eff.satisfies_spec(x)
                    && one_sided_eff_beta_lo_spec(hist_next[j]).satisfies_spec(x)
                    && (forall|k: int|
                        j < k < hist_next.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] hist_next[k]).satisfies_spec(x));
                lemma_bounds_nonempty_iff_exists_rat(one_sided_eff_beta_lo_spec(hist_next[j]), *const_upper_eff);
                assert(bounds_nonempty_spec(one_sided_eff_beta_lo_spec(hist_next[j]), *const_upper_eff));
                assert forall|k: int| j < k < hist_next.len()
                    implies (#[trigger] hist_next[k]).alpha_guard
                        && bounds_nonempty_spec(one_sided_eff_alpha_lo_spec(hist_next[k]), *const_upper_eff) by {
                    lemma_bounds_nonempty_iff_exists_rat(one_sided_eff_alpha_lo_spec(hist_next[k]), *const_upper_eff);
                };
                assert(one_sided_anchor_live_spec(self.const_upper, hist_next, j));
                let l_j = one_sided_suffix_max_lower_spec(hist_next, j, hist_next.len() as int);
                lemma_one_sided_suffix_max_lower_wf(hist_next, j, hist_next.len() as int);
                lemma_one_sided_suffix_max_lower_satisfies_iff(hist_next, j, hist_next.len() as int, x);
                lemma_bounds_nonempty_iff_exists_rat(l_j, *const_upper_eff);
                assert(bounds_nonempty_spec(l_j, *const_upper_eff));
                let idx = cov[j];
                if idx > 0 {
                    crv_core::rqc::lemma_le_lower_trans(q_fin[0].1, q_fin[idx].1, l_j);
                }
                lemma_bounds_nonempty_anti_left(q_fin[0].1, l_j, *const_upper_eff);
                assert(ans);
            }
        }
        ans
    }

    /// Natively Verus-verified in-place Algorithm 1A transition (`CrvBlock4.OneSidedSharedSinceDeque.step`).
    pub fn step_in_place(
        &mut self,
        input: &OneSidedLowerInput,
        Ghost(hist): Ghost<Seq<OneSidedLowerInput>>,
    ) -> (ans: bool)
        requires
            old(self).inv_spec(hist),
            input.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
        ensures
            final(self).inv_spec(hist.push(*input)),
            final(self).interval_spec() == old(self).interval_spec(),
            final(self).const_upper_spec() == old(self).const_upper_spec(),
            ans == one_sided_shared_since_spec(old(self).interval_spec(), old(self).const_upper_spec(), hist.push(*input)),
    {
        let ghost (w0, cov0) = choose|w: Seq<int>, cov: Seq<int>|
            one_sided_witness_inv(self.interval, self.const_upper, qv_lower_seq(self.queue), hist, w, cov);
        let const_upper_eff = match &self.const_upper {
            Some(u) => u.clone_bound(),
            None => UpperBound::PosInf,
        };
        let _g1 = self.step1_prefix_elevate(input, &const_upper_eff, Ghost(hist), Ghost(w0), Ghost(cov0));
        let _g2 = self.step2_push_beta(input, &const_upper_eff, Ghost(hist), Ghost(_g1@.0), Ghost(_g1@.1));
        self.step3_expire_front(input, Ghost(hist), Ghost(_g2@.0), Ghost(_g2@.1));
        self.step4_decide(&const_upper_eff, Ghost(hist.push(*input)))
    }

    /// Validated Algorithm 1A transition accepting `SharedSinceInput` while rejecting finite upper
    /// bounds or inverted intervals (`Finding #5`).
    pub fn try_step_shared_verified(
        &mut self,
        input: &SharedSinceInput,
        Ghost(hist): Ghost<Seq<OneSidedLowerInput>>,
    ) -> (res: Result<bool, OneSidedInputError>)
        requires
            old(self).inv_spec(hist),
            shared_since_input_wf(*input),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
        ensures
            final(self).interval_spec() == old(self).interval_spec(),
            final(self).const_upper_spec() == old(self).const_upper_spec(),
            match res {
                Ok(ans) => {
                    !opt_upper_is_finite_spec(input.alpha_hi)
                        && !opt_upper_is_finite_spec(input.beta_hi)
                        && bounds_nonempty_spec(eff_alpha_lo_spec(*input), eff_alpha_hi_spec(*input))
                        && bounds_nonempty_spec(eff_beta_lo_spec(*input), eff_beta_hi_spec(*input))
                        && exists|low: OneSidedLowerInput|
                            low.ts == input.ts
                                && low.alpha_guard == input.alpha_guard
                                && low.alpha_lo == input.alpha_lo
                                && low.beta_guard == input.beta_guard
                                && low.beta_lo == input.beta_lo
                                && final(self).inv_spec(hist.push(low))
                                && ans == one_sided_shared_since_spec(old(self).interval_spec(), old(self).const_upper_spec(), hist.push(low))
                }
                Err(_) => {
                    *final(self) == *old(self)
                        && (!bounds_nonempty_spec(eff_alpha_lo_spec(*input), eff_alpha_hi_spec(*input))
                            || !bounds_nonempty_spec(eff_beta_lo_spec(*input), eff_beta_hi_spec(*input))
                            || opt_upper_is_finite_spec(input.alpha_hi)
                            || opt_upper_is_finite_spec(input.beta_hi))
                }
            },
    {
        match OneSidedLowerInput::try_from_shared(input) {
            Ok(low) => {
                let ans = self.step_in_place(&low, Ghost(hist));
                Ok(ans)
            }
            Err(err) => Err(err),
        }
    }
}

pub open spec fn lower_mirrors_upper_input(low: OneSidedLowerInput, up: OneSidedUpperInput) -> bool {
    low.wf()
        && up.wf()
        && low.ts == up.ts
        && low.alpha_guard == up.alpha_guard
        && low.beta_guard == up.beta_guard
        && upper_lower_mirror_spec(eff_upper_spec(up.alpha_hi), eff_lower_spec(low.alpha_lo))
        && upper_lower_mirror_spec(eff_upper_spec(up.beta_hi), eff_lower_spec(low.beta_lo))
}

proof fn lemma_one_sided_upper_matches_lower(
    interval: Interval,
    const_lower: Option<LowerBound>,
    const_upper: Option<UpperBound>,
    h_up: Seq<OneSidedUpperInput>,
    h_low: Seq<OneSidedLowerInput>,
)
    requires
        eff_lower_spec(const_lower).wf(),
        eff_upper_spec(const_upper).wf(),
        lower_upper_mirror_spec(eff_lower_spec(const_lower), eff_upper_spec(const_upper)),
        h_low.len() == h_up.len(),
        forall|i: int| 0 <= i < h_up.len() ==> lower_mirrors_upper_input(#[trigger] h_low[i], h_up[i]),
    ensures
        one_sided_upper_shared_since_spec(interval, const_lower, h_up)
            <==> one_sided_shared_since_spec(interval, const_upper, h_low),
{
    let cl = eff_lower_spec(const_lower);
    let cu = eff_upper_spec(const_upper);
    if one_sided_upper_shared_since_spec(interval, const_lower, h_up) {
        let j = choose|j: int|
            0 <= j < h_up.len()
            && interval.contains_rat_spec(rat_sub(h_up.last().ts.view_rat(), h_up[j].ts.view_rat()))
            && h_up[j].beta_guard
            && (forall|k: int| j < k < h_up.len() ==> (#[trigger] h_up[k]).alpha_guard)
            && (exists|x: (int, int)|
                rat_wf(x)
                    && cl.satisfies_spec(x)
                    && eff_upper_spec(h_up[j].beta_hi).satisfies_spec(x)
                    && (forall|k: int|
                        j < k < h_up.len() ==> eff_upper_spec((#[trigger] h_up[k]).alpha_hi).satisfies_spec(x)));
        let x = choose|x: (int, int)|
            rat_wf(x)
                && cl.satisfies_spec(x)
                && eff_upper_spec(h_up[j].beta_hi).satisfies_spec(x)
                && (forall|k: int|
                    j < k < h_up.len() ==> eff_upper_spec((#[trigger] h_up[k]).alpha_hi).satisfies_spec(x));
        let y = rat_neg(x);
        assert(rat_wf(y));
        assert(lower_mirrors_upper_input(h_low[j], h_up[j]));
        assert(lower_mirrors_upper_input(h_low[h_low.len() - 1], h_up[h_up.len() - 1]));
        lemma_lower_upper_mirror_satisfies(cl, cu, x);
        lemma_upper_lower_mirror_satisfies(
            eff_upper_spec(h_up[j].beta_hi),
            one_sided_eff_beta_lo_spec(h_low[j]),
            x,
        );
        assert forall|k: int| j < k < h_low.len()
            implies (#[trigger] h_low[k]).alpha_guard
                && one_sided_eff_alpha_lo_spec(h_low[k]).satisfies_spec(y) by {
            assert(lower_mirrors_upper_input(h_low[k], h_up[k]));
            lemma_upper_lower_mirror_satisfies(
                eff_upper_spec(h_up[k].alpha_hi),
                one_sided_eff_alpha_lo_spec(h_low[k]),
                x,
            );
        };
        assert(one_sided_shared_since_spec(interval, const_upper, h_low));
    }
    if one_sided_shared_since_spec(interval, const_upper, h_low) {
        let j = choose|j: int|
            0 <= j < h_low.len()
            && interval.contains_rat_spec(rat_sub(h_low.last().ts.view_rat(), h_low[j].ts.view_rat()))
            && h_low[j].beta_guard
            && (forall|k: int| j < k < h_low.len() ==> (#[trigger] h_low[k]).alpha_guard)
            && (exists|y: (int, int)|
                rat_wf(y)
                    && cu.satisfies_spec(y)
                    && one_sided_eff_beta_lo_spec(h_low[j]).satisfies_spec(y)
                    && (forall|k: int|
                        j < k < h_low.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] h_low[k]).satisfies_spec(y)));
        let y = choose|y: (int, int)|
            rat_wf(y)
                && cu.satisfies_spec(y)
                && one_sided_eff_beta_lo_spec(h_low[j]).satisfies_spec(y)
                && (forall|k: int|
                    j < k < h_low.len() ==> one_sided_eff_alpha_lo_spec(#[trigger] h_low[k]).satisfies_spec(y));
        let x = rat_neg(y);
        assert(rat_wf(x));
        assert(rat_neg(x) == y);
        assert(lower_mirrors_upper_input(h_low[j], h_up[j]));
        assert(lower_mirrors_upper_input(h_low[h_low.len() - 1], h_up[h_up.len() - 1]));
        lemma_lower_upper_mirror_satisfies(cl, cu, x);
        lemma_upper_lower_mirror_satisfies(
            eff_upper_spec(h_up[j].beta_hi),
            one_sided_eff_beta_lo_spec(h_low[j]),
            x,
        );
        assert forall|k: int| j < k < h_up.len()
            implies (#[trigger] h_up[k]).alpha_guard
                && eff_upper_spec(h_up[k].alpha_hi).satisfies_spec(x) by {
            assert(lower_mirrors_upper_input(h_low[k], h_up[k]));
            lemma_upper_lower_mirror_satisfies(
                eff_upper_spec(h_up[k].alpha_hi),
                one_sided_eff_alpha_lo_spec(h_low[k]),
                x,
            );
        };
        assert(one_sided_upper_shared_since_spec(interval, const_lower, h_up));
    }
}

/// Symmetric amortized `O(1)` online monitor for upper-bounded one-sided shared-witness `Since`
/// when `0 in I`, realized via verified order-reversing normalization `x |-> -x` into
/// `OneSidedSharedSinceDeque`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct OneSidedUpperSharedSinceDeque {
    interval: Interval,
    const_lower: Option<LowerBound>,
    inner: OneSidedSharedSinceDeque,
}

impl OneSidedUpperSharedSinceDeque {
    pub closed spec fn interval_spec(&self) -> Interval {
        self.interval
    }

    pub closed spec fn const_lower_spec(&self) -> Option<LowerBound> {
        self.const_lower
    }

    pub closed spec fn inner_spec(&self) -> OneSidedSharedSinceDeque {
        self.inner
    }

    pub closed spec fn queue_spec(&self) -> Seq<(ExactRat, LowerBound)> {
        self.inner.queue_spec()
    }

    pub open spec fn wf_spec(&self) -> bool {
        self.interval_spec().well_formed_spec()
            && self.interval_spec().contains_rat_spec(rat_zero())
            && eff_lower_spec(self.const_lower_spec()).wf()
            && self.inner_spec().wf_spec()
            && self.inner_spec().interval_spec() == self.interval_spec()
            && lower_upper_mirror_spec(
                eff_lower_spec(self.const_lower_spec()),
                eff_upper_spec(self.inner_spec().const_upper_spec()),
            )
    }

    pub open spec fn inv_spec(&self, hist: Seq<OneSidedUpperInput>) -> bool {
        self.wf_spec()
            && one_sided_upper_hist_mono_spec(hist)
            && exists|lhist: Seq<OneSidedLowerInput>|
                lhist.len() == hist.len()
                && (forall|i: int| 0 <= i < hist.len() ==> lower_mirrors_upper_input(#[trigger] lhist[i], hist[i]))
                && self.inner_spec().inv_spec(lhist)
    }

    pub fn try_new(interval: Interval, const_lower: Option<LowerBound>) -> (res: Option<Self>)
        requires
            interval.wf(),
            eff_lower_spec(const_lower).wf(),
        ensures
            res.is_some() <==> (interval.well_formed_spec() && interval.contains_rat_spec(rat_zero())),
            match res {
                Some(st) => {
                    st.inv_spec(Seq::empty())
                        && st.interval_spec() == interval
                        && st.const_lower_spec() == const_lower
                }
                None => true,
            },
    {
        let zero = ExactRat::zero();
        if interval.is_well_formed() && interval.contains(&zero) {
            let cu = flip_opt_lower_to_upper(&const_lower);
            let inner = OneSidedSharedSinceDeque::new(interval.clone_interval(), cu);
            let st = OneSidedUpperSharedSinceDeque {
                interval,
                const_lower,
                inner,
            };
            proof {
                let lhist = Seq::<OneSidedLowerInput>::empty();
                assert(st.inv_spec(Seq::empty())) by {
                    assert(lhist.len() == 0 && st.inner.inv_spec(lhist));
                };
            }
            Some(st)
        } else {
            None
        }
    }

    pub fn new(interval: Interval, const_lower: Option<LowerBound>) -> (res: Self)
        requires
            interval.well_formed_spec(),
            interval.contains_rat_spec(rat_zero()),
            eff_lower_spec(const_lower).wf(),
        ensures
            res.inv_spec(Seq::empty()),
            res.interval_spec() == interval,
            res.const_lower_spec() == const_lower,
    {
        let cu = flip_opt_lower_to_upper(&const_lower);
        let inner = OneSidedSharedSinceDeque::new(interval.clone_interval(), cu);
        let st = OneSidedUpperSharedSinceDeque {
            interval,
            const_lower,
            inner,
        };
        proof {
            let lhist = Seq::<OneSidedLowerInput>::empty();
            assert(st.inv_spec(Seq::empty())) by {
                assert(lhist.len() == 0 && st.inner.inv_spec(lhist));
            };
        }
        st
    }

    pub fn interval(&self) -> (res: &Interval)
        ensures
            *res == self.interval_spec(),
    {
        &self.interval
    }

    pub fn const_lower(&self) -> (res: &Option<LowerBound>)
        ensures
            *res == self.const_lower_spec(),
    {
        &self.const_lower
    }

    pub fn clone_state(&self) -> (res: Self)
        requires
            self.wf_spec(),
        ensures
            res.wf_spec(),
            res.interval_spec() == self.interval_spec(),
            res.const_lower_spec() == self.const_lower_spec(),
            res.inner_spec().interval_spec() == self.inner_spec().interval_spec(),
            res.inner_spec().const_upper_spec() == self.inner_spec().const_upper_spec(),
            res.queue_spec() == self.queue_spec(),
    {
        OneSidedUpperSharedSinceDeque {
            interval: self.interval.clone_interval(),
            const_lower: clone_opt_lower(&self.const_lower),
            inner: self.inner.clone_state(),
        }
    }

    pub fn queue_len(&self) -> (n: usize)
        ensures
            n == self.queue_spec().len(),
    {
        self.inner.queue_len()
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.queue_spec().len(),
    {
        self.inner.queue_len()
    }

    pub fn is_empty(&self) -> (b: bool)
        ensures
            b == (self.queue_spec().len() == 0),
    {
        self.inner.queue_len() == 0
    }

    pub fn step_in_place(
        &mut self,
        input: &OneSidedUpperInput,
        Ghost(hist): Ghost<Seq<OneSidedUpperInput>>,
    ) -> (ans: bool)
        requires
            old(self).inv_spec(hist),
            input.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
        ensures
            final(self).inv_spec(hist.push(*input)),
            final(self).interval_spec() == old(self).interval_spec(),
            final(self).const_lower_spec() == old(self).const_lower_spec(),
            ans == one_sided_upper_shared_since_spec(old(self).interval_spec(), old(self).const_lower_spec(), hist.push(*input)),
    {
        let ghost lhist = choose|lhist: Seq<OneSidedLowerInput>|
            lhist.len() == hist.len()
            && (forall|i: int| 0 <= i < hist.len() ==> lower_mirrors_upper_input(#[trigger] lhist[i], hist[i]))
            && self.inner.inv_spec(lhist);
        let low = input.flip_to_lower();
        proof {
            assert forall|i: int| 0 <= i < lhist.len()
                implies rat_le((#[trigger] lhist[i]).ts.view_rat(), low.ts.view_rat()) by {
                assert(lower_mirrors_upper_input(lhist[i], hist[i]));
            };
        }
        let ans = self.inner.step_in_place(&low, Ghost(lhist));
        proof {
            let h2 = hist.push(*input);
            let lh2 = lhist.push(low);
            assert(one_sided_upper_hist_mono_spec(h2)) by {
                assert forall|i: int| 0 <= i < h2.len() implies (#[trigger] h2[i]).wf() by {
                    if i < hist.len() { assert(h2[i] == hist[i]); }
                };
                assert forall|i: int, j: int|
                    0 <= i < j < h2.len()
                    implies rat_le((#[trigger] h2[i]).ts.view_rat(), (#[trigger] h2[j]).ts.view_rat()) by {
                    if j < hist.len() {
                        assert(h2[i] == hist[i] && h2[j] == hist[j]);
                    } else {
                        assert(h2[i] == hist[i] && h2[j] == *input);
                    }
                };
            };
            assert(lower_mirrors_upper_input(low, *input));
            assert forall|i: int| 0 <= i < h2.len()
                implies lower_mirrors_upper_input(#[trigger] lh2[i], h2[i]) by {
                if i < hist.len() {
                    assert(lh2[i] == lhist[i] && h2[i] == hist[i]);
                } else {
                    assert(lh2[i] == low && h2[i] == *input);
                }
            };
            assert(self.inv_spec(h2));
            lemma_one_sided_upper_matches_lower(
                self.interval,
                self.const_lower,
                self.inner.const_upper,
                h2,
                lh2,
            );
        }
        ans
    }

    pub fn step_pure(
        &self,
        input: &OneSidedUpperInput,
        Ghost(hist): Ghost<Seq<OneSidedUpperInput>>,
    ) -> (res: (bool, Self))
        requires
            self.inv_spec(hist),
            input.wf(),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
        ensures
            res.1.inv_spec(hist.push(*input)),
            res.1.interval_spec() == self.interval_spec(),
            res.1.const_lower_spec() == self.const_lower_spec(),
            res.0 == one_sided_upper_shared_since_spec(self.interval_spec(), self.const_lower_spec(), hist.push(*input)),
    {
        let mut next = self.clone_state();
        proof {
            let lhist = choose|lhist: Seq<OneSidedLowerInput>|
                lhist.len() == hist.len()
                && (forall|i: int| 0 <= i < hist.len() ==> lower_mirrors_upper_input(#[trigger] lhist[i], hist[i]))
                && self.inner.inv_spec(lhist);
            let (w, cov) = choose|w: Seq<int>, cov: Seq<int>|
                one_sided_witness_inv(
                    self.inner.interval,
                    self.inner.const_upper,
                    qv_lower_seq(self.inner.queue),
                    lhist,
                    w,
                    cov,
                );
            assert(one_sided_witness_inv(
                next.inner.interval,
                next.inner.const_upper,
                qv_lower_seq(next.inner.queue),
                lhist,
                w,
                cov,
            ));
            assert(next.inv_spec(hist)) by {
                assert(lhist.len() == hist.len() && next.inner.inv_spec(lhist));
            };
        }
        let ans = next.step_in_place(input, Ghost(hist));
        (ans, next)
    }

    pub fn try_step_shared_verified(
        &mut self,
        input: &SharedSinceInput,
        Ghost(hist): Ghost<Seq<OneSidedUpperInput>>,
    ) -> (res: Result<bool, OneSidedInputError>)
        requires
            old(self).inv_spec(hist),
            shared_since_input_wf(*input),
            forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
        ensures
            final(self).interval_spec() == old(self).interval_spec(),
            final(self).const_lower_spec() == old(self).const_lower_spec(),
            match res {
                Ok(ans) => {
                    !opt_lower_is_finite_spec(input.alpha_lo)
                        && !opt_lower_is_finite_spec(input.beta_lo)
                        && bounds_nonempty_spec(eff_alpha_lo_spec(*input), eff_alpha_hi_spec(*input))
                        && bounds_nonempty_spec(eff_beta_lo_spec(*input), eff_beta_hi_spec(*input))
                        && exists|up: OneSidedUpperInput|
                            up.ts == input.ts
                                && up.alpha_guard == input.alpha_guard
                                && up.alpha_hi == input.alpha_hi
                                && up.beta_guard == input.beta_guard
                                && up.beta_hi == input.beta_hi
                                && final(self).inv_spec(hist.push(up))
                                && ans == one_sided_upper_shared_since_spec(old(self).interval_spec(), old(self).const_lower_spec(), hist.push(up))
                }
                Err(_) => {
                    *final(self) == *old(self)
                        && (!bounds_nonempty_spec(eff_alpha_lo_spec(*input), eff_alpha_hi_spec(*input))
                            || !bounds_nonempty_spec(eff_beta_lo_spec(*input), eff_beta_hi_spec(*input))
                            || opt_lower_is_finite_spec(input.alpha_lo)
                            || opt_lower_is_finite_spec(input.beta_lo))
                }
            },
    {
        match OneSidedUpperInput::try_from_shared(input) {
            Ok(up) => {
                let ans = self.step_in_place(&up, Ghost(hist));
                Ok(ans)
            }
            Err(err) => Err(err),
        }
    }
}

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTwoSidedSharedSince(TwoSidedSharedSince);

pub uninterp spec fn two_sided_inv_spec(st: TwoSidedSharedSince, hist: Seq<SharedSinceInput>) -> bool;
pub uninterp spec fn two_sided_interval_spec(st: TwoSidedSharedSince) -> Interval;
pub uninterp spec fn two_sided_active_len_spec(st: TwoSidedSharedSince) -> nat;

/// Verified contract bridge for `TwoSidedSharedSince::new` (`CrvBlock4.TwoSidedSharedSince`).
#[verifier::external_body]
pub fn two_sided_new(interval: Interval) -> (res: TwoSidedSharedSince)
    requires
        interval.well_formed_spec(),
    ensures
        two_sided_interval_spec(res) == interval,
        two_sided_inv_spec(res, Seq::empty()),
        two_sided_active_len_spec(res) == 0,
{
    TwoSidedSharedSince::new(interval)
}

/// Verified contract bridge for `TwoSidedSharedSince::step_in_place` matching `shared_since_spec`
/// (`CrvBlock4.twoSidedSharedSince_step_correct`).
#[verifier::external_body]
pub fn two_sided_step(
    st: &mut TwoSidedSharedSince,
    input: &SharedSinceInput,
    Ghost(hist): Ghost<Seq<SharedSinceInput>>,
) -> (ans: bool)
    requires
        two_sided_inv_spec(*old(st), hist),
        shared_since_hist_mono_spec(hist),
        shared_since_input_wf(*input),
        forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), input.ts.view_rat()),
    ensures
        two_sided_interval_spec(*final(st)) == two_sided_interval_spec(*old(st)),
        two_sided_inv_spec(*final(st), hist.push(*input)),
        ans == shared_since_spec(two_sided_interval_spec(*old(st)), hist.push(*input)),
{
    st.step_in_place(input)
}

} // verus!

impl TryFrom<&SharedSinceInput> for OneSidedLowerInput {
    type Error = OneSidedInputError;

    fn try_from(value: &SharedSinceInput) -> Result<Self, Self::Error> {
        Self::try_from_shared(value)
    }
}

impl TryFrom<SharedSinceInput> for OneSidedLowerInput {
    type Error = OneSidedInputError;

    fn try_from(value: SharedSinceInput) -> Result<Self, Self::Error> {
        Self::try_from_shared(&value)
    }
}

impl TryFrom<&SharedSinceInput> for OneSidedUpperInput {
    type Error = OneSidedInputError;

    fn try_from(value: &SharedSinceInput) -> Result<Self, Self::Error> {
        Self::try_from_shared(value)
    }
}

impl TryFrom<SharedSinceInput> for OneSidedUpperInput {
    type Error = OneSidedInputError;

    fn try_from(value: SharedSinceInput) -> Result<Self, Self::Error> {
        Self::try_from_shared(&value)
    }
}

impl OneSidedSharedSinceDeque {
    /// Explicitly validates a general `SharedSinceInput`, rejecting finite per-event
    /// upper bounds and inverted intervals (`Finding #5`).
    pub fn try_step_shared(&mut self, input: &SharedSinceInput) -> Result<bool, OneSidedInputError> {
        self.try_step_shared_verified(input, Ghost::assume_new())
    }

    pub fn allocated_capacity(&self) -> usize {
        self.queue.0.capacity()
    }
}

impl OneSidedUpperSharedSinceDeque {
    /// Explicitly validates a general `SharedSinceInput`, rejecting finite per-event
    /// lower bounds and inverted intervals (`Finding #5`).
    pub fn try_step_shared(&mut self, input: &SharedSinceInput) -> Result<bool, OneSidedInputError> {
        self.try_step_shared_verified(input, Ghost::assume_new())
    }

    pub fn allocated_capacity(&self) -> usize {
        self.inner.queue.0.capacity()
    }
}

impl OnlineStepMonitor<OneSidedLowerInput> for OneSidedSharedSinceDeque {
    fn step(&mut self, input: &OneSidedLowerInput) -> bool {
        self.step_in_place(input, Ghost::assume_new())
    }

    fn active_len(&self) -> usize {
        self.queue_len()
    }
}

impl OnlineStepMonitor<OneSidedUpperInput> for OneSidedUpperSharedSinceDeque {
    fn step(&mut self, input: &OneSidedUpperInput) -> bool {
        self.step_in_place(input, Ghost::assume_new())
    }

    fn active_len(&self) -> usize {
        self.queue_len()
    }
}

#[derive(Debug, Clone)]
struct LowerOrd(LowerBound);

impl PartialEq for LowerOrd {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for LowerOrd {}

impl PartialOrd for LowerOrd {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for LowerOrd {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (LowerBound::NegInf, LowerBound::NegInf) => Ordering::Equal,
            (LowerBound::NegInf, _) => Ordering::Less,
            (_, LowerBound::NegInf) => Ordering::Greater,
            (
                LowerBound::Finite { val: a, strict: sa },
                LowerBound::Finite { val: b, strict: sb },
            ) => a.cmp_rat(b).then_with(|| sa.cmp(sb)),
        }
    }
}

#[derive(Debug, Clone)]
struct UpperOrd(UpperBound);

impl PartialEq for UpperOrd {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for UpperOrd {}

impl PartialOrd for UpperOrd {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for UpperOrd {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (UpperBound::PosInf, UpperBound::PosInf) => Ordering::Equal,
            (UpperBound::PosInf, _) => Ordering::Greater,
            (_, UpperBound::PosInf) => Ordering::Less,
            (
                UpperBound::Finite { val: a, strict: sa },
                UpperBound::Finite { val: b, strict: sb },
            ) => a.cmp_rat(b).then_with(|| sb.cmp(sa)),
        }
    }
}

#[derive(Debug, Clone)]
struct AnchorSlot {
    step_idx: usize,
    ts: ExactRat,
    lo: LowerBound,
    hi: UpperBound,
    alive: bool,
    is_mature: bool,
}

const DEFAULT_STEP_ID_HIGH_WATER: usize = usize::MAX / 2;
const HYSTERESIS_MIN_CAP: usize = 64;

fn shrink_vecdeque_hysteresis<T>(dq: &mut VecDeque<T>) {
    let target = dq.len().max(HYSTERESIS_MIN_CAP);
    if dq.capacity() > 4 * target {
        dq.shrink_to(target);
    }
}

fn shrink_heap_hysteresis<T: Ord>(h: &mut BinaryHeap<T>) {
    let target = h.len().max(HYSTERESIS_MIN_CAP);
    if h.capacity() > 4 * target {
        h.shrink_to(target);
    }
}

/// Algorithm 1B: Online monitor for general two-sided shared-witness `Since` over arbitrary valid
/// metric intervals (`0 in I` or `0 not in I`), maintaining strict `O(|W|)` allocated ring-buffer
/// memory via hysteresis shrinking (`capacity > 4 * live.max(64)`) and dual-layer dense step/anchor
/// ID rebase (`CrvBlock4.TwoSidedSharedSince`).
///
/// Window size definition (`|W|`):
/// - Throughout these bounds, `|W|` denotes the number of retained suffix events/slots in the
///   current unexpired window (`j >= j_cut` and within the upper-bound horizon — encompassing
///   `alpha_l_deque`, `alpha_u_deque`, and all non-retired slots, not merely active `beta`-true
///   anchors). Note that after an `alpha`-empty cutoff only surviving events with `j >= j_cut`
///   remain tracked, while tied-timestamp or unexpired `alpha`-events still count toward `|W|`.
///
/// Complexity (`Finding #7`):
/// - Normal steps without rebase run in amortized `O(log |W|)` time.
/// - Each `rebase_ids()` invocation runs in `O(|W| log |W|)` worst-case time due to dead-slot
///   compaction, heap rebuilding (`O(|W|)`), sorting unique active step indices (`O(|W| log |W|)`),
///   and binary-search rank remapping.
/// - Therefore, `O(log |W|)` amortized cost holds when `id_high_water` exceeds `Omega(|W| log |W|)`
///   above `3 * |W|` (satisfied by `DEFAULT_STEP_ID_HIGH_WATER = usize::MAX / 2`); small custom
///   `id_high_water` values near `|W|` can trigger per-step rebases costing `O(|W| log |W|)`.
#[derive(Debug, Clone)]
pub struct TwoSidedSharedSince {
    interval: Interval,
    next_step_id: usize,
    base_id: usize,
    j_cut: usize,
    id_high_water: usize,
    rebase_count: usize,
    slots: VecDeque<AnchorSlot>,
    pending: VecDeque<usize>,
    alpha_l_deque: VecDeque<(usize, LowerBound)>,
    alpha_u_deque: VecDeque<(usize, UpperBound)>,
    heap_by_u: BinaryHeap<Reverse<(UpperOrd, usize)>>,
    heap_by_l: BinaryHeap<(LowerOrd, usize)>,
    mature_alive_count: usize,
    retired_heap_nodes: usize,
}

impl TwoSidedSharedSince {
    pub fn new(interval: Interval) -> Self {
        Self::with_id_high_water(interval, DEFAULT_STEP_ID_HIGH_WATER)
    }

    pub fn try_new(interval: Interval) -> Option<Self> {
        Self::try_with_id_high_water(interval, DEFAULT_STEP_ID_HIGH_WATER)
    }

    pub fn with_id_high_water(interval: Interval, id_high_water: usize) -> Self {
        assert!(interval.is_well_formed(), "interval must be well-formed");
        Self {
            interval,
            next_step_id: 0,
            base_id: 0,
            j_cut: 0,
            id_high_water,
            rebase_count: 0,
            slots: VecDeque::new(),
            pending: VecDeque::new(),
            alpha_l_deque: VecDeque::new(),
            alpha_u_deque: VecDeque::new(),
            heap_by_u: BinaryHeap::new(),
            heap_by_l: BinaryHeap::new(),
            mature_alive_count: 0,
            retired_heap_nodes: 0,
        }
    }

    pub fn try_with_id_high_water(interval: Interval, id_high_water: usize) -> Option<Self> {
        if !interval.is_well_formed() {
            return None;
        }
        Some(Self::with_id_high_water(interval, id_high_water))
    }

    pub fn set_id_high_water(&mut self, id_high_water: usize) {
        self.id_high_water = id_high_water;
    }

    pub fn interval(&self) -> &Interval {
        &self.interval
    }

    pub fn heap_len(&self) -> usize {
        self.heap_by_u.len() + self.heap_by_l.len()
    }

    pub fn allocated_capacity(&self) -> usize {
        self.slots.capacity()
            + self.pending.capacity()
            + self.alpha_l_deque.capacity()
            + self.alpha_u_deque.capacity()
            + self.heap_by_u.capacity()
            + self.heap_by_l.capacity()
    }

    pub fn step_id(&self) -> usize {
        self.next_step_id
    }

    pub fn base_id(&self) -> usize {
        self.base_id
    }

    pub fn rebase_count(&self) -> usize {
        self.rebase_count
    }

    /// Test helper: fast-forwards `next_step_id` while retaining an anchored slot at `step_idx == 0`
    /// so unit tests can exercise both high-water rebasing and extreme `checked_add(1)` overflow.
    #[doc(hidden)]
    pub fn test_set_step_id_with_anchored_slot0(&mut self, next_step_id: usize) -> bool {
        if self.slots.is_empty() || self.j_cut != 0 {
            return false;
        }
        let max_slot = self.slots.iter().map(|s| s.step_idx).max().unwrap_or(0);
        let max_al = self.alpha_l_deque.iter().map(|(k, _)| *k).max().unwrap_or(0);
        let max_au = self.alpha_u_deque.iter().map(|(k, _)| *k).max().unwrap_or(0);
        if next_step_id <= max_slot.max(max_al).max(max_au) {
            return false;
        }
        self.next_step_id = next_step_id;
        true
    }

    fn reset_zero_ids(&mut self) {
        self.next_step_id = 0;
        self.base_id = 0;
        self.j_cut = 0;
    }

    fn shrink_buffers(&mut self) {
        shrink_vecdeque_hysteresis(&mut self.slots);
        shrink_vecdeque_hysteresis(&mut self.pending);
        shrink_vecdeque_hysteresis(&mut self.alpha_l_deque);
        shrink_vecdeque_hysteresis(&mut self.alpha_u_deque);
        shrink_heap_hysteresis(&mut self.heap_by_u);
        shrink_heap_hysteresis(&mut self.heap_by_l);
    }

    fn rebuild_heaps(&mut self) {
        let mut u_items = Vec::with_capacity(self.slots.len());
        let mut l_items = Vec::with_capacity(self.slots.len());
        for (off, slot) in self.slots.iter().enumerate() {
            if slot.alive {
                let id = self.base_id + off;
                u_items.push(Reverse((UpperOrd(slot.hi.clone()), id)));
                l_items.push((LowerOrd(slot.lo.clone()), id));
            }
        }
        self.heap_by_u = BinaryHeap::from(u_items);
        self.heap_by_l = BinaryHeap::from(l_items);
        self.retired_heap_nodes = 0;
    }

    /// Compacts dead slots, rebuilds heaps, coalesces redundant alpha prefixes, and applies
    /// dense order-preserving rank compression over active step IDs.
    ///
    /// Worst-case time complexity: `O(|W| log |W|)` (sorting active step IDs and rank binary search);
    /// amortized cost across steps depends on `id_high_water` staying comfortably above `|W|`.
    fn rebase_ids(&mut self) {
        if self.slots.is_empty() {
            self.alpha_l_deque.clear();
            self.alpha_u_deque.clear();
            self.pending.clear();
            self.heap_by_u.clear();
            self.heap_by_l.clear();
            self.mature_alive_count = 0;
            self.retired_heap_nodes = 0;
            self.reset_zero_ids();
            return;
        }

        let old_base = self.base_id;
        let old_slots_len = self.slots.len();
        let has_dead_slots = self.slots.iter().any(|s| !s.alive);
        if old_base > 0 || has_dead_slots {
            let mut new_off: Vec<Option<usize>> = Vec::with_capacity(old_slots_len);
            let mut new_slots = VecDeque::with_capacity(old_slots_len);
            for slot in self.slots.drain(..) {
                if slot.alive {
                    new_off.push(Some(new_slots.len()));
                    new_slots.push_back(slot);
                } else {
                    new_off.push(None);
                }
            }
            if new_slots.is_empty() {
                self.alpha_l_deque.clear();
                self.alpha_u_deque.clear();
                self.pending.clear();
                self.heap_by_u.clear();
                self.heap_by_l.clear();
                self.mature_alive_count = 0;
                self.retired_heap_nodes = 0;
                self.reset_zero_ids();
                self.rebase_count = self.rebase_count.saturating_add(1);
                return;
            }
            let mut new_pending = VecDeque::with_capacity(self.pending.len().min(new_slots.len()));
            for id in self.pending.drain(..) {
                if id >= old_base {
                    let off = id - old_base;
                    if off < new_off.len() {
                        if let Some(no) = new_off[off] {
                            new_pending.push_back(no);
                        }
                    }
                }
            }
            self.slots = new_slots;
            self.pending = new_pending;
            self.base_id = 0;
            self.rebuild_heaps();
        }

        if let Some(oldest) = self.slots.front() {
            self.j_cut = self.j_cut.max(oldest.step_idx);
            while self
                .alpha_l_deque
                .front()
                .is_some_and(|(k, _)| *k <= self.j_cut)
            {
                self.alpha_l_deque.pop_front();
            }
            while self
                .alpha_u_deque
                .front()
                .is_some_and(|(k, _)| *k <= self.j_cut)
            {
                self.alpha_u_deque.pop_front();
            }
        }

        // Coalesce consecutive `alpha_*_deque` entries covering identical live-slot prefixes:
        // earlier entries carry strictly tighter bounds on the exact same surviving slot set.
        let old_al_len = self.alpha_l_deque.len();
        if old_al_len > 1 {
            let mut coalesced_l = VecDeque::with_capacity(old_al_len.min(self.slots.len()));
            let mut si = 0usize;
            let mut last_bucket: Option<usize> = None;
            for (k, lo) in self.alpha_l_deque.drain(..) {
                while si < self.slots.len() && self.slots[si].step_idx < k {
                    si += 1;
                }
                if Some(si) != last_bucket {
                    last_bucket = Some(si);
                    coalesced_l.push_back((k, lo));
                }
            }
            self.alpha_l_deque = coalesced_l;
        }
        let old_au_len = self.alpha_u_deque.len();
        if old_au_len > 1 {
            let mut coalesced_u = VecDeque::with_capacity(old_au_len.min(self.slots.len()));
            let mut si = 0usize;
            let mut last_bucket: Option<usize> = None;
            for (k, hi) in self.alpha_u_deque.drain(..) {
                while si < self.slots.len() && self.slots[si].step_idx < k {
                    si += 1;
                }
                if Some(si) != last_bucket {
                    last_bucket = Some(si);
                    coalesced_u.push_back((k, hi));
                }
            }
            self.alpha_u_deque = coalesced_u;
        }

        // Dense order-preserving compression of all active logical step indices into `0..k`,
        // preventing live slots at step 0 from pinning step-ID reclamation (`Finding #7`).
        let mut uniq = Vec::with_capacity(
            1 + self.slots.len() + self.alpha_l_deque.len() + self.alpha_u_deque.len(),
        );
        uniq.push(self.j_cut);
        for slot in &self.slots {
            uniq.push(slot.step_idx);
        }
        for (k, _) in &self.alpha_l_deque {
            uniq.push(*k);
        }
        for (k, _) in &self.alpha_u_deque {
            uniq.push(*k);
        }
        uniq.sort_unstable();
        uniq.dedup();
        let compressed_next = uniq.len();
        let step_changed = compressed_next < self.next_step_id;
        if step_changed {
            let map_id = |x: usize| -> usize {
                uniq.binary_search(&x)
                    .expect("active step id must exist in dense compression table")
            };
            self.j_cut = map_id(self.j_cut);
            for slot in &mut self.slots {
                slot.step_idx = map_id(slot.step_idx);
            }
            for (k, _) in &mut self.alpha_l_deque {
                *k = map_id(*k);
            }
            for (k, _) in &mut self.alpha_u_deque {
                *k = map_id(*k);
            }
            self.next_step_id = compressed_next;
        }

        let compacted = old_slots_len != self.slots.len()
            || old_al_len != self.alpha_l_deque.len()
            || old_au_len != self.alpha_u_deque.len();
        if step_changed || old_base > 0 || compacted {
            self.rebase_count = self.rebase_count.saturating_add(1);
        }
    }

    pub fn try_step_in_place(&mut self, input: &SharedSinceInput) -> Result<bool, TwoSidedStepError> {
        let ell = eff_alpha_lo(input);
        let u = eff_alpha_hi(input);
        let alpha_ok = input.alpha_guard && bounds_nonempty(&ell, &u);
        let bl = eff_beta_lo(input);
        let bu = eff_beta_hi(input);
        let beta_ok = input.beta_guard && bounds_nonempty(&bl, &bu);

        if self.slots.is_empty() {
            self.reset_zero_ids();
        } else if alpha_ok
            && (self.next_step_id >= self.id_high_water
                || self.base_id >= self.id_high_water
                || self.next_step_id == usize::MAX
                || self.base_id.checked_add(self.slots.len()).is_none())
        {
            self.rebase_ids();
        }

        // Step 1: Persistence `alpha_i` conflict cutoff & boundary elimination (STRICTLY before Step 2).
        if !alpha_ok {
            self.slots.clear();
            self.pending.clear();
            self.alpha_l_deque.clear();
            self.alpha_u_deque.clear();
            self.heap_by_u.clear();
            self.heap_by_l.clear();
            self.mature_alive_count = 0;
            self.retired_heap_nodes = 0;
            self.reset_zero_ids();
        } else {
            // 1a. Advance `j_cut` using `alpha_l_deque` and `alpha_u_deque`.
            let mut new_j_cut = self.j_cut;
            while let Some((idx, prev_l)) = self.alpha_l_deque.front() {
                if bounds_nonempty(prev_l, &u) {
                    break;
                }
                new_j_cut = new_j_cut.max(*idx);
                self.alpha_l_deque.pop_front();
            }
            while let Some((idx, prev_u)) = self.alpha_u_deque.front() {
                if bounds_nonempty(&ell, prev_u) {
                    break;
                }
                new_j_cut = new_j_cut.max(*idx);
                self.alpha_u_deque.pop_front();
            }
            while let Some((idx, _)) = self.alpha_l_deque.front() {
                if *idx > new_j_cut {
                    break;
                }
                self.alpha_l_deque.pop_front();
            }
            while let Some((idx, _)) = self.alpha_u_deque.front() {
                if *idx > new_j_cut {
                    break;
                }
                self.alpha_u_deque.pop_front();
            }
            self.j_cut = new_j_cut;

            // Maintain monotone suffix `alpha` envelopes across retained unexpired events
            // (`j >= j_cut` within the upper-bound horizon), bounded in size by `|W|`.
            if self.j_cut < self.next_step_id {
                while self
                    .alpha_l_deque
                    .back()
                    .is_some_and(|(_, prev)| prev.le_bound(&ell))
                {
                    self.alpha_l_deque.pop_back();
                }
                self.alpha_l_deque.push_back((self.next_step_id, ell.clone()));

                while self
                    .alpha_u_deque
                    .back()
                    .is_some_and(|(_, prev)| u.le_bound(prev))
                {
                    self.alpha_u_deque.pop_back();
                }
                self.alpha_u_deque.push_back((self.next_step_id, u.clone()));
            }

            // Retire strictly `slot.step_idx < self.j_cut` (NEVER `<=`).
            while let Some(front) = self.slots.front() {
                if front.step_idx >= self.j_cut {
                    break;
                }
                let popped = self.slots.pop_front().unwrap();
                self.base_id = self
                    .base_id
                    .checked_add(1)
                    .ok_or(TwoSidedStepError::StepIdOverflow)?;
                if popped.alive {
                    self.retired_heap_nodes += 2;
                    if popped.is_mature {
                        self.mature_alive_count -= 1;
                    }
                }
            }

            // 1b. Eliminate anchors whose upper bound is breached by `ell`.
            while let Some(Reverse((UpperOrd(top_u), _))) = self.heap_by_u.peek() {
                if bounds_nonempty(&ell, top_u) {
                    break;
                }
                let Reverse((_, id)) = self.heap_by_u.pop().unwrap();
                if id >= self.base_id {
                    let off = id - self.base_id;
                    if off < self.slots.len() && self.slots[off].alive {
                        self.slots[off].alive = false;
                        if self.slots[off].is_mature {
                            self.mature_alive_count -= 1;
                        }
                        self.retired_heap_nodes += 1;
                    } else {
                        self.retired_heap_nodes = self.retired_heap_nodes.saturating_sub(1);
                    }
                } else {
                    self.retired_heap_nodes = self.retired_heap_nodes.saturating_sub(1);
                }
            }

            // 1c. Eliminate anchors whose lower bound is breached by `u`.
            while let Some((LowerOrd(top_l), _)) = self.heap_by_l.peek() {
                if bounds_nonempty(top_l, &u) {
                    break;
                }
                let (_, id) = self.heap_by_l.pop().unwrap();
                if id >= self.base_id {
                    let off = id - self.base_id;
                    if off < self.slots.len() && self.slots[off].alive {
                        self.slots[off].alive = false;
                        if self.slots[off].is_mature {
                            self.mature_alive_count -= 1;
                        }
                        self.retired_heap_nodes += 1;
                    } else {
                        self.retired_heap_nodes = self.retired_heap_nodes.saturating_sub(1);
                    }
                } else {
                    self.retired_heap_nodes = self.retired_heap_nodes.saturating_sub(1);
                }
            }
        }

        // Step 2: Anchor `beta_i` injection (tied timestamps at `i` are NOT constrained by `alpha_i`).
        if beta_ok {
            if self.base_id.checked_add(self.slots.len()).is_none() {
                self.rebase_ids();
            }
            let id = self
                .base_id
                .checked_add(self.slots.len())
                .ok_or(TwoSidedStepError::StepIdOverflow)?;
            self.slots.push_back(AnchorSlot {
                step_idx: self.next_step_id,
                ts: input.ts.clone(),
                lo: bl.clone(),
                hi: bu.clone(),
                alive: true,
                is_mature: false,
            });
            self.pending.push_back(id);
            self.heap_by_u.push(Reverse((UpperOrd(bu), id)));
            self.heap_by_l.push((LowerOrd(bl), id));
        }

        // Step 3: Delayed activation `pending -> mature`.
        while let Some(&id) = self.pending.front() {
            if id < self.base_id {
                self.pending.pop_front();
                continue;
            }
            let off = id - self.base_id;
            let delta = input.ts.sub(&self.slots[off].ts);
            if !self.interval.lower_ok(&delta) {
                break;
            }
            self.pending.pop_front();
            if self.slots[off].alive && !self.slots[off].is_mature {
                self.slots[off].is_mature = true;
                self.mature_alive_count += 1;
            }
        }

        // Step 4: Upper-bound expiry, dead-prefix ring reclamation, and alpha deque pruning.
        while let Some(front) = self.slots.front() {
            let delta = input.ts.sub(&front.ts);
            if self.interval.upper_ok(&delta) {
                break;
            }
            let popped = self.slots.pop_front().unwrap();
            self.base_id = self
                .base_id
                .checked_add(1)
                .ok_or(TwoSidedStepError::StepIdOverflow)?;
            if popped.alive {
                self.retired_heap_nodes += 2;
                if popped.is_mature {
                    self.mature_alive_count -= 1;
                }
            }
        }
        while self.slots.front().is_some_and(|s| !s.alive) {
            let _ = self.slots.pop_front();
            self.base_id = self
                .base_id
                .checked_add(1)
                .ok_or(TwoSidedStepError::StepIdOverflow)?;
        }
        if let Some(oldest) = self.slots.front() {
            let min_step = oldest.step_idx;
            self.j_cut = self.j_cut.max(min_step);
            while self
                .alpha_l_deque
                .front()
                .is_some_and(|(k, _)| *k <= self.j_cut)
            {
                self.alpha_l_deque.pop_front();
            }
            while self
                .alpha_u_deque
                .front()
                .is_some_and(|(k, _)| *k <= self.j_cut)
            {
                self.alpha_u_deque.pop_front();
            }
            if self.pending.len() >= 2 * self.slots.len().max(64) {
                let base_id = self.base_id;
                let slots = &self.slots;
                self.pending
                    .retain(|&id| id >= base_id && slots[id - base_id].alive);
            }
            // Step 5: Periodic heap compaction + dense rebase fallback before checked step increment.
            if self.retired_heap_nodes >= 2 * self.slots.len().max(64) {
                self.rebuild_heaps();
            }
            if self.next_step_id.checked_add(1).is_none() {
                self.rebase_ids();
            }
            self.next_step_id = self
                .next_step_id
                .checked_add(1)
                .ok_or(TwoSidedStepError::StepIdOverflow)?;
        } else {
            self.alpha_l_deque.clear();
            self.alpha_u_deque.clear();
            self.pending.clear();
            self.heap_by_u.clear();
            self.heap_by_l.clear();
            self.retired_heap_nodes = 0;
            self.reset_zero_ids();
        }

        self.shrink_buffers();
        Ok(self.mature_alive_count > 0)
    }

    /// Mutating online transition (amortized `O(log |W|)` when `id_high_water >> |W|`, or
    /// `O(|W| log |W|)` worst-case when frequent dense rebases trigger) automatically reclaiming IDs;
    /// falls back to panic only at the unreachable `usize::MAX` distinct-live-step hardware limit.
    /// Fallible callers (such as `online_router`) should prefer `try_step_in_place`.
    pub fn step_in_place(&mut self, input: &SharedSinceInput) -> bool {
        self.try_step_in_place(input)
            .expect("TwoSidedSharedSince step counter overflow")
    }
}

impl OnlineStepMonitor<SharedSinceInput> for TwoSidedSharedSince {
    fn step(&mut self, input: &SharedSinceInput) -> bool {
        self.step_in_place(input)
    }

    fn active_len(&self) -> usize {
        self.slots
            .len()
            .max(self.alpha_l_deque.len())
            .max(self.alpha_u_deque.len())
            .max(self.pending.len())
    }
}
