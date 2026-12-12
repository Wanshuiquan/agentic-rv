//! Three-tier Window-Local Restricted Quantifier Collapse (RQC):
//! - Tier 1: `sign_split_bound` (`CrvBlock2/SignSplit.lean`)
//! - Tier 2: `helly_decide` with tight lexicographic bounds (`CrvBlock2/HellyRQC.lean`)
//! - Tier 3: `build_sample_points` and `BoolLRA` cell evaluation (`CrvBlock3/SortedCells.lean`, `CrvBlock3/RQCTiers.lean`)

use vstd::prelude::*;

use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_le, rat_lt, rat_zero};

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub open spec fn eval_rat_spec(self, x: (int, int), y: (int, int)) -> bool {
        match self {
            CmpOp::Eq => rat_eq(x, y),
            CmpOp::Ne => !rat_eq(x, y),
            CmpOp::Lt => rat_lt(x, y),
            CmpOp::Le => rat_le(x, y),
            CmpOp::Gt => rat_lt(y, x),
            CmpOp::Ge => rat_le(y, x),
        }
    }

    pub open spec fn rev_spec(self) -> CmpOp {
        match self {
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::Ne => CmpOp::Ne,
            CmpOp::Lt => CmpOp::Gt,
            CmpOp::Le => CmpOp::Ge,
            CmpOp::Gt => CmpOp::Lt,
            CmpOp::Ge => CmpOp::Le,
        }
    }

    pub fn rev(self) -> (res: CmpOp)
        ensures
            res == self.rev_spec(),
    {
        match self {
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::Ne => CmpOp::Ne,
            CmpOp::Lt => CmpOp::Gt,
            CmpOp::Le => CmpOp::Ge,
            CmpOp::Gt => CmpOp::Lt,
            CmpOp::Ge => CmpOp::Le,
        }
    }

    pub fn eval_rat(self, x: &ExactRat, y: &ExactRat) -> (b: bool)
        requires
            x.wf(),
            y.wf(),
        ensures
            b == self.eval_rat_spec(x.view_rat(), y.view_rat()),
    {
        match self {
            CmpOp::Eq => x.eq_rat(y),
            CmpOp::Ne => !x.eq_rat(y),
            CmpOp::Lt => x.lt_rat(y),
            CmpOp::Le => x.le_rat(y),
            CmpOp::Gt => y.lt_rat(x),
            CmpOp::Ge => y.le_rat(x),
        }
    }
}

/// Tier 1 result of solving `A * z op B` for `z`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum SignSplitBound {
    Guard(bool),
    Bound { op: CmpOp, threshold: ExactRat },
}

impl SignSplitBound {
    pub open spec fn wf(&self) -> bool {
        match *self {
            SignSplitBound::Guard(_) => true,
            SignSplitBound::Bound { threshold, .. } => threshold.wf(),
        }
    }

    pub open spec fn holds_rat_spec(&self, z: (int, int)) -> bool {
        match *self {
            SignSplitBound::Guard(flag) => flag,
            SignSplitBound::Bound { op, threshold } => op.eval_rat_spec(z, threshold.view_rat()),
        }
    }
}

/// Relational interpretation of CRV.signSplitBoundQ on the exact rational view.
pub open spec fn sign_split_bound_spec(a: (int, int), b: (int, int), op: CmpOp, res: SignSplitBound) -> bool {
    if rat_eq(a, rat_zero()) {
        match res {
            SignSplitBound::Guard(flag) => flag == op.eval_rat_spec(rat_zero(), b),
            _ => false,
        }
    } else {
        match res {
            SignSplitBound::Bound { op: o, threshold } => {
                let q = threshold.view_rat();
                (o == (if rat_lt(rat_zero(), a) {
                    op
                } else {
                    op.rev_spec()
                })) && (if rat_eq(a, rat_zero()) {
                    rat_eq(q, rat_zero())
                } else {
                    q.0 * a.0 * b.1 == b.0 * a.1 * q.1
                })
            }
            _ => false,
        }
    }
}

/// Tier 1 Sign-Split normalizing `A * z op B`.
/// Mirrors `CRV.signSplitBoundQ` and `CRV.signSplitBoundQ_sound`.
pub fn sign_split_bound(a: &ExactRat, b: &ExactRat, op: CmpOp) -> (res: SignSplitBound)
    requires
        a.wf(),
        b.wf(),
    ensures
        res.wf(),
        sign_split_bound_spec(a.view_rat(), b.view_rat(), op, res),
{
    if a.is_zero() {
        let zero = ExactRat::zero();
        SignSplitBound::Guard(op.eval_rat(&zero, b))
    } else {
        let q = match b.div_checked(a) {
            Some(v) => v,
            None => ExactRat::zero(),
        };
        let norm_op = if a.is_positive() { op } else { op.rev() };
        SignSplitBound::Bound {
            op: norm_op,
            threshold: q,
        }
    }
}

/// Tier 2 Helly lower bound (`-∞`, `z > val`, `z >= val`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum LowerBound {
    NegInf,
    Finite { val: ExactRat, strict: bool },
}

/// Tier 2 Helly upper bound (`+∞`, `z < val`, `z <= val`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum UpperBound {
    PosInf,
    Finite { val: ExactRat, strict: bool },
}

impl LowerBound {
    pub open spec fn wf(&self) -> bool {
        match *self {
            LowerBound::NegInf => true,
            LowerBound::Finite { val, .. } => val.wf(),
        }
    }

    pub open spec fn satisfies_spec(&self, z: (int, int)) -> bool {
        match *self {
            LowerBound::NegInf => true,
            LowerBound::Finite { val, strict } => {
                if strict {
                    rat_lt(val.view_rat(), z)
                } else {
                    rat_le(val.view_rat(), z)
                }
            }
        }
    }

    /// Total order mirroring `CRV.leLower` (`NegInf <= Finite`, and at equal `val`, `false <= true`).
    pub open spec fn le_spec(&self, rhs: &Self) -> bool {
        match (*self, *rhs) {
            (LowerBound::NegInf, LowerBound::NegInf) => true,
            (LowerBound::NegInf, LowerBound::Finite { .. }) => true,
            (LowerBound::Finite { .. }, LowerBound::NegInf) => false,
            (LowerBound::Finite { val: val0, strict: strict0 }, LowerBound::Finite { val: val1, strict: strict1 }) => rat_lt(val0.view_rat(), val1.view_rat()) || (rat_eq(val0.view_rat(), val1.view_rat()) && (!strict0 || strict1)),
        }
    }

    pub fn le_bound(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == self.le_spec(rhs),
    {
        match (self, rhs) {
            (LowerBound::NegInf, _) => true,
            (LowerBound::Finite { .. }, LowerBound::NegInf) => false,
            (LowerBound::Finite { val: a, strict: sa }, LowerBound::Finite { val: b, strict: sb }) => {
                if a.lt_rat(b) {
                    true
                } else {
                    a.eq_rat(b) && (!*sa || *sb)
                }
            }
        }
    }

    pub fn clone_bound(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res == *self,
    {
        match self {
            LowerBound::NegInf => LowerBound::NegInf,
            LowerBound::Finite { val, strict } => LowerBound::Finite {
                val: val.clone_rat(),
                strict: *strict,
            },
        }
    }

    pub fn max_bound(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            res == (if self.le_spec(rhs) {
                *rhs
            } else {
                *self
            }),
    {
        if self.le_bound(rhs) {
            rhs.clone_bound()
        } else {
            self.clone_bound()
        }
    }
}

impl UpperBound {
    pub open spec fn wf(&self) -> bool {
        match *self {
            UpperBound::PosInf => true,
            UpperBound::Finite { val, .. } => val.wf(),
        }
    }

    pub open spec fn satisfies_spec(&self, z: (int, int)) -> bool {
        match *self {
            UpperBound::PosInf => true,
            UpperBound::Finite { val, strict } => {
                if strict {
                    rat_lt(z, val.view_rat())
                } else {
                    rat_le(z, val.view_rat())
                }
            }
        }
    }

    /// Total order mirroring `CRV.leUpper` (`Finite <= PosInf`, and at equal `val`, `true <= false`).
    pub open spec fn le_spec(&self, rhs: &Self) -> bool {
        match (*self, *rhs) {
            (UpperBound::PosInf, UpperBound::PosInf) => true,
            (UpperBound::PosInf, UpperBound::Finite { .. }) => false,
            (UpperBound::Finite { .. }, UpperBound::PosInf) => true,
            (UpperBound::Finite { val: val0, strict: strict0 }, UpperBound::Finite { val: val1, strict: strict1 }) => rat_lt(val0.view_rat(), val1.view_rat()) || (rat_eq(val0.view_rat(), val1.view_rat()) && (!strict1 || strict0)),
        }
    }

    pub fn le_bound(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == self.le_spec(rhs),
    {
        match (self, rhs) {
            (_, UpperBound::PosInf) => true,
            (UpperBound::PosInf, UpperBound::Finite { .. }) => false,
            (UpperBound::Finite { val: a, strict: sa }, UpperBound::Finite { val: b, strict: sb }) => {
                if a.lt_rat(b) {
                    true
                } else {
                    a.eq_rat(b) && (!*sb || *sa)
                }
            }
        }
    }

    pub fn clone_bound(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res == *self,
    {
        match self {
            UpperBound::PosInf => UpperBound::PosInf,
            UpperBound::Finite { val, strict } => UpperBound::Finite {
                val: val.clone_rat(),
                strict: *strict,
            },
        }
    }

    pub fn min_bound(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            res == (if self.le_spec(rhs) {
                *self
            } else {
                *rhs
            }),
    {
        if self.le_bound(rhs) {
            self.clone_bound()
        } else {
            rhs.clone_bound()
        }
    }
}

pub proof fn lemma_le_lower_trans(a: LowerBound, b: LowerBound, c: LowerBound)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
        a.le_spec(&b),
        b.le_spec(&c),
    ensures
        a.le_spec(&c),
{
    match (a, b, c) {
        (LowerBound::NegInf, _, _) => {}
        (
            LowerBound::Finite { val: va, strict: sa },
            LowerBound::Finite { val: vb, strict: sb },
            LowerBound::Finite { val: vc, strict: sc },
        ) => {
            if rat_lt(va.view_rat(), vb.view_rat()) {
                crate::num::ExactRat::lemma_rat_lt_le_trans(va.view_rat(), vb.view_rat(), vc.view_rat());
            } else if rat_lt(vb.view_rat(), vc.view_rat()) {
                crate::num::ExactRat::lemma_rat_le_lt_trans(va.view_rat(), vb.view_rat(), vc.view_rat());
            } else {
                crate::num::ExactRat::lemma_rat_eq_trans(va.view_rat(), vb.view_rat(), vc.view_rat());
            }
        }
        _ => {}
    }
}

pub proof fn lemma_le_upper_trans(a: UpperBound, b: UpperBound, c: UpperBound)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
        a.le_spec(&b),
        b.le_spec(&c),
    ensures
        a.le_spec(&c),
{
    match (a, b, c) {
        (_, _, UpperBound::PosInf) => {}
        (
            UpperBound::Finite { val: va, strict: sa },
            UpperBound::Finite { val: vb, strict: sb },
            UpperBound::Finite { val: vc, strict: sc },
        ) => {
            if rat_lt(va.view_rat(), vb.view_rat()) {
                crate::num::ExactRat::lemma_rat_lt_le_trans(va.view_rat(), vb.view_rat(), vc.view_rat());
            } else if rat_lt(vb.view_rat(), vc.view_rat()) {
                crate::num::ExactRat::lemma_rat_le_lt_trans(va.view_rat(), vb.view_rat(), vc.view_rat());
            } else {
                crate::num::ExactRat::lemma_rat_eq_trans(va.view_rat(), vb.view_rat(), vc.view_rat());
            }
        }
        _ => {}
    }
}

pub open spec fn contains_rat_elem(excl: Seq<ExactRat>, target: (int, int)) -> bool {
    exists|i: int| 0 <= i < excl.len() && rat_eq((#[trigger] excl[i]).view_rat(), target)
}

pub open spec fn is_closed_singleton_spec(lo: LowerBound, hi: UpperBound) -> bool {
    match (lo, hi) {
        (LowerBound::NegInf, UpperBound::PosInf) => false,
        (LowerBound::NegInf, UpperBound::Finite { .. }) => false,
        (LowerBound::Finite { .. }, UpperBound::PosInf) => false,
        (LowerBound::Finite { val: val0, strict: strict0 }, UpperBound::Finite { val: val1, strict: strict1 }) => rat_eq(val0.view_rat(), val1.view_rat()) && (!strict0 && !strict1),
    }
}

pub open spec fn helly_decide_bounds_spec(lo: LowerBound, hi: UpperBound, excl: Seq<ExactRat>) -> bool {
    match (lo, hi) {
        (LowerBound::NegInf, UpperBound::PosInf) => true,
        (LowerBound::NegInf, UpperBound::Finite { .. }) => true,
        (LowerBound::Finite { .. }, UpperBound::PosInf) => true,
        (LowerBound::Finite { val: val0, strict: strict0 }, UpperBound::Finite { val: val1, strict: strict1 }) => {
            if rat_lt(val0.view_rat(), val1.view_rat()) {
                true
            } else if rat_lt(val1.view_rat(), val0.view_rat()) {
                false
            } else if strict0 || strict1 {
                false
            } else {
                !contains_rat_elem(excl, val0.view_rat())
            }
        }
    }
}

pub open spec fn fold_max_lower_spec(lowers: Seq<LowerBound>) -> LowerBound
    decreases lowers.len(),
{
    if lowers.len() == 0 {
        LowerBound::NegInf
    } else {
        let prev = fold_max_lower_spec(lowers.drop_last());
        let last = lowers.last();
        if prev.le_spec(&last) { last } else { prev }
    }
}

pub open spec fn fold_min_upper_spec(uppers: Seq<UpperBound>) -> UpperBound
    decreases uppers.len(),
{
    if uppers.len() == 0 {
        UpperBound::PosInf
    } else {
        let prev = fold_min_upper_spec(uppers.drop_last());
        let last = uppers.last();
        if prev.le_spec(&last) { prev } else { last }
    }
}

pub open spec fn helly_spec(
    guards: bool,
    lowers: Seq<LowerBound>,
    uppers: Seq<UpperBound>,
    excl: Seq<ExactRat>,
) -> bool {
    guards && helly_decide_bounds_spec(fold_max_lower_spec(lowers), fold_min_upper_spec(uppers), excl)
}

/// Core Tier 2 Helly endpoint decision.
/// Mirrors `CRV.hellyDecideBounds` and `CRV.hellyEvalWithCost_skips_E_when_open`:
/// skips scanning `excluded` unless `lo` and `hi` form a closed singleton `[l, l]`.
pub fn helly_decide_bounds(
    lo: &LowerBound,
    hi: &UpperBound,
    excluded: &[ExactRat],
) -> (res: (bool, bool))
    requires
        lo.wf(),
        hi.wf(),
        forall|i: int| 0 <= i < excluded@.len() ==> (#[trigger] excluded@[i]).wf(),
    ensures
        res.0 == helly_decide_bounds_spec(*lo, *hi, excluded@),
        res.1 == is_closed_singleton_spec(*lo, *hi),
{
    match (lo, hi) {
        (LowerBound::NegInf, _) => (true, false),
        (_, UpperBound::PosInf) => (true, false),
        (LowerBound::Finite { val: l, strict: ls }, UpperBound::Finite { val: u, strict: us }) => {
            if l.lt_rat(u) {
                (true, false)
            } else if u.lt_rat(l) {
                (false, false)
            } else if *ls || *us {
                (false, false)
            } else {
                proof {
                    crate::num::ExactRat::lemma_rat_order_total(l.view_rat(), u.view_rat());
                }
                let mut idx: usize = 0;
                let mut found_excl = false;
                while idx < excluded.len() && !found_excl
                    invariant
                        0 <= idx <= excluded@.len(),
                        l.wf(),
                        u.wf(),
                        !*ls && !*us,
                        !rat_lt(l.view_rat(), u.view_rat()),
                        !rat_lt(u.view_rat(), l.view_rat()),
                        rat_eq(l.view_rat(), u.view_rat()),
                        forall|k: int| 0 <= k < excluded@.len() ==> (#[trigger] excluded@[k]).wf(),
                        !found_excl ==> forall|k: int| 0 <= k < idx ==> !rat_eq((#[trigger] excluded@[k]).view_rat(), l.view_rat()),
                        found_excl ==> contains_rat_elem(excluded@, l.view_rat()),
                    decreases (if !found_excl { 1int } else { 0int }), excluded@.len() - idx,
                {
                    if excluded[idx].eq_rat(l) {
                        proof {
                            assert(rat_eq(excluded@[idx as int].view_rat(), l.view_rat()));
                        }
                        found_excl = true;
                    } else {
                        idx += 1;
                    }
                }
                (!found_excl, true)
            }
        }
    }
}

/// Executes Tier 2 Helly intersection decision, returning `(sat, Ghost(scanned_excl))`.
/// Mirrors `CRV.hellyDecideQ` & `CRV.hellyDecideQ_iff_exists_real`.
pub fn helly_decide(
    guards: bool,
    lowers: &[LowerBound],
    uppers: &[UpperBound],
    excluded: &[ExactRat],
) -> (res: (bool, Ghost<bool>))
    requires
        forall|i: int| 0 <= i < lowers@.len() ==> (#[trigger] lowers@[i]).wf(),
        forall|i: int| 0 <= i < uppers@.len() ==> (#[trigger] uppers@[i]).wf(),
        forall|i: int| 0 <= i < excluded@.len() ==> (#[trigger] excluded@[i]).wf(),
    ensures
        res.0 == helly_spec(guards, lowers@, uppers@, excluded@),
        res.1@ == (guards && is_closed_singleton_spec(fold_max_lower_spec(lowers@), fold_min_upper_spec(uppers@))),
{
    if !guards {
        return (false, Ghost(false));
    }

    let mut lo = LowerBound::NegInf;
    let mut i: usize = 0;
    while i < lowers.len()
        invariant
            0 <= i <= lowers@.len(),
            lo.wf(),
            forall|k: int| 0 <= k < lowers@.len() ==> (#[trigger] lowers@[k]).wf(),
            lo == fold_max_lower_spec(lowers@.take(i as int)),
        decreases lowers@.len() - i,
    {
        proof {
            assert(lowers@.take((i + 1) as int).drop_last() =~= lowers@.take(i as int));
        }
        lo = lo.max_bound(&lowers[i]);
        i += 1;
    }
    proof {
        assert(lowers@.take(lowers@.len() as int) =~= lowers@);
    }

    let mut hi = UpperBound::PosInf;
    let mut j: usize = 0;
    while j < uppers.len()
        invariant
            0 <= j <= uppers@.len(),
            hi.wf(),
            forall|k: int| 0 <= k < uppers@.len() ==> (#[trigger] uppers@[k]).wf(),
            hi == fold_min_upper_spec(uppers@.take(j as int)),
        decreases uppers@.len() - j,
    {
        proof {
            assert(uppers@.take((j + 1) as int).drop_last() =~= uppers@.take(j as int));
        }
        hi = hi.min_bound(&uppers[j]);
        j += 1;
    }
    proof {
        assert(uppers@.take(uppers@.len() as int) =~= uppers@);
    }

    let (sat, _scanned) = helly_decide_bounds(&lo, &hi, excluded);
    (sat, Ghost(_scanned))
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ConjBounds {
    pub guards: bool,
    pub lowers: Vec<LowerBound>,
    pub uppers: Vec<UpperBound>,
    pub excluded: Vec<ExactRat>,
}

impl ConjBounds {
    pub fn empty_true() -> (res: Self)
        ensures
            res.guards == true,
            res.lowers@ =~= Seq::<LowerBound>::empty(),
            res.uppers@ =~= Seq::<UpperBound>::empty(),
            res.excluded@ =~= Seq::<ExactRat>::empty(),
    {
        Self {
            guards: true,
            lowers: Vec::new(),
            uppers: Vec::new(),
            excluded: Vec::new(),
        }
    }

    pub fn push_sign_split(&mut self, b: SignSplitBound)
        ensures
            match b {
                SignSplitBound::Guard(flag) => {
                    final(self).guards == (old(self).guards && flag)
                        && final(self).lowers@ =~= old(self).lowers@
                        && final(self).uppers@ =~= old(self).uppers@
                        && final(self).excluded@ =~= old(self).excluded@
                }
                SignSplitBound::Bound { op, threshold } => match op {
                    CmpOp::Eq => {
                        final(self).guards == old(self).guards
                            && final(self).lowers@ =~= old(self).lowers@.push(LowerBound::Finite { val: threshold, strict: false })
                            && final(self).uppers@ =~= old(self).uppers@.push(UpperBound::Finite { val: threshold, strict: false })
                            && final(self).excluded@ =~= old(self).excluded@
                    }
                    CmpOp::Ne => {
                        final(self).guards == old(self).guards
                            && final(self).lowers@ =~= old(self).lowers@
                            && final(self).uppers@ =~= old(self).uppers@
                            && final(self).excluded@ =~= old(self).excluded@.push(threshold)
                    }
                    CmpOp::Lt => {
                        final(self).guards == old(self).guards
                            && final(self).lowers@ =~= old(self).lowers@
                            && final(self).uppers@ =~= old(self).uppers@.push(UpperBound::Finite { val: threshold, strict: true })
                            && final(self).excluded@ =~= old(self).excluded@
                    }
                    CmpOp::Le => {
                        final(self).guards == old(self).guards
                            && final(self).lowers@ =~= old(self).lowers@
                            && final(self).uppers@ =~= old(self).uppers@.push(UpperBound::Finite { val: threshold, strict: false })
                            && final(self).excluded@ =~= old(self).excluded@
                    }
                    CmpOp::Gt => {
                        final(self).guards == old(self).guards
                            && final(self).lowers@ =~= old(self).lowers@.push(LowerBound::Finite { val: threshold, strict: true })
                            && final(self).uppers@ =~= old(self).uppers@
                            && final(self).excluded@ =~= old(self).excluded@
                    }
                    CmpOp::Ge => {
                        final(self).guards == old(self).guards
                            && final(self).lowers@ =~= old(self).lowers@.push(LowerBound::Finite { val: threshold, strict: false })
                            && final(self).uppers@ =~= old(self).uppers@
                            && final(self).excluded@ =~= old(self).excluded@
                    }
                }
            },
    {
        match b {
            SignSplitBound::Guard(g) => {
                self.guards = self.guards && g;
            }
            SignSplitBound::Bound { op, threshold } => match op {
                CmpOp::Eq => {
                    self.lowers.push(LowerBound::Finite {
                        val: threshold.clone_rat(),
                        strict: false,
                    });
                    self.uppers.push(UpperBound::Finite {
                        val: threshold,
                        strict: false,
                    });
                }
                CmpOp::Ne => self.excluded.push(threshold),
                CmpOp::Lt => self.uppers.push(UpperBound::Finite {
                    val: threshold,
                    strict: true,
                }),
                CmpOp::Le => self.uppers.push(UpperBound::Finite {
                    val: threshold,
                    strict: false,
                }),
                CmpOp::Gt => self.lowers.push(LowerBound::Finite {
                    val: threshold,
                    strict: true,
                }),
                CmpOp::Ge => self.lowers.push(LowerBound::Finite {
                    val: threshold,
                    strict: false,
                }),
            },
        }
    }

    pub fn combine(self, other: Self) -> (res: Self)
        ensures
            res.guards == (self.guards && other.guards),
            res.lowers@ =~= self.lowers@ + other.lowers@,
            res.uppers@ =~= self.uppers@ + other.uppers@,
            res.excluded@ =~= self.excluded@ + other.excluded@,
    {
        let mut lhs = self;
        let mut rhs = other;
        lhs.guards = lhs.guards && rhs.guards;
        lhs.lowers.append(&mut rhs.lowers);
        lhs.uppers.append(&mut rhs.uppers);
        lhs.excluded.append(&mut rhs.excluded);
        lhs
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct LinearAtom1D {
    pub a: ExactRat,
    pub b: ExactRat,
    pub op: CmpOp,
}

impl LinearAtom1D {
    pub open spec fn wf(&self) -> bool {
        self.a.wf() && self.b.wf()
    }

    pub fn eval_rat(&self, z: &ExactRat) -> (res: bool)
        requires
            self.wf(),
            z.wf(),
        ensures
            exists|r: (int, int)| #[trigger] crate::num::rat_wf(r)
                && rat_eq(r, crate::num::rat_mul(self.a.view_rat(), z.view_rat()))
                && res == self.op.eval_rat_spec(r, self.b.view_rat()),
    {
        let prod = self.a.mul(z);
        let ans = self.op.eval_rat(&prod, &self.b);
        proof {
            assert(crate::num::rat_wf(prod.view_rat()));
        }
        ans
    }

    pub fn root(&self) -> (res: Option<ExactRat>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> !rat_eq(self.a.view_rat(), rat_zero()),
            match res {
                Some(r) => r.wf()
                    && r.view_rat().0 * self.a.view_rat().0 * self.b.view_rat().1 == self.b.view_rat().0 * self.a.view_rat().1 * r.view_rat().1,
                None => true,
            },
    {
        if self.a.is_zero() {
            None
        } else {
            self.b.div_checked(&self.a)
        }
    }
}

pub open spec fn strictly_increasing_spec(xs: Seq<ExactRat>) -> bool {
    (forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).wf())
        && (forall|i: int, j: int|
            0 <= i < j < xs.len() ==> rat_lt((#[trigger] xs[i]).view_rat(), (#[trigger] xs[j]).view_rat()))
}

spec fn root_index_value(roots: Seq<ExactRat>, index: usize) -> (int, int) {
    roots[index as int].view_rat()
}

spec fn root_index_bounds(ids: Seq<usize>, from: int, to: int, lo: int, hi: int) -> bool {
    forall |p: int| from <= p < to ==> lo <= #[trigger] ids[p] < hi
}

spec fn root_indices_sorted(roots: Seq<ExactRat>, ids: Seq<usize>, lo: int, hi: int) -> bool {
    forall |p: int, q: int| lo <= p < q < hi ==>
        rat_le(root_index_value(roots, #[trigger] ids[p]), root_index_value(roots, #[trigger] ids[q]))
}

spec fn root_run_contains(ids: Seq<usize>, lo: int, hi: int, index: int) -> bool {
    exists |pos: int| lo <= pos < hi && (#[trigger] ids[pos]) == index
}

spec fn root_indices_cover(ids: Seq<usize>, lo: int, hi: int) -> bool {
    forall |index: int| lo <= index < hi ==> #[trigger] root_run_contains(ids, lo, hi, index)
}

spec fn root_has_source(roots: Seq<ExactRat>, representative: ExactRat) -> bool {
    exists |p: int| 0 <= p < roots.len() && (#[trigger] roots[p]) == representative
}

spec fn root_index_run(roots: Seq<ExactRat>, ids: Seq<usize>, lo: int, hi: int) -> bool {
    root_index_bounds(ids, lo, hi, lo, hi)
        && root_indices_sorted(roots, ids, lo, hi)
        && root_indices_cover(ids, lo, hi)
}

spec fn root_indices_wf(roots: Seq<ExactRat>) -> bool {
    forall |p: int| 0 <= p < roots.len() ==> (#[trigger] roots[p]).wf()
}

spec fn root_merge_covered(
    ids: Seq<usize>, scratch: Seq<usize>, lo: int, mid: int, i: int, j: int, written: int,
) -> bool {
    forall |p: int| (lo <= p < i || mid <= p < j) ==>
        root_run_contains(scratch, lo, written, #[trigger] ids[p] as int)
}

spec fn root_merge_frontier(
    roots: Seq<ExactRat>, ids: Seq<usize>, scratch: Seq<usize>,
    lo: int, mid: int, hi: int, i: int, j: int, written: int,
) -> bool {
    forall |q: int| lo <= q < written ==>
        (i < mid ==> rat_le(root_index_value(roots, #[trigger] scratch[q]), root_index_value(roots, ids[i])))
        && (j < hi ==> rat_le(root_index_value(roots, scratch[q]), root_index_value(roots, ids[j])))
}

fn root_merge_runs(
    roots: &[ExactRat], ids: &Vec<usize>, scratch: &mut Vec<usize>,
    lo: usize, mid: usize, hi: usize,
)
    requires
        ids@.len() == roots@.len(),
        old(scratch)@.len() == ids@.len(),
        0 <= lo <= mid <= hi <= ids@.len(),
        root_indices_wf(roots@),
        root_index_run(roots@, ids@, lo as int, mid as int),
        root_index_run(roots@, ids@, mid as int, hi as int),
    ensures
        final(scratch)@.len() == old(scratch)@.len(),
        root_index_run(roots@, final(scratch)@, lo as int, hi as int),
{
    let mut i = lo;
    let mut j = mid;
    let mut written = lo;

    while written < hi
        invariant
            ids@.len() == roots@.len(),
            scratch@.len() == ids@.len(),
            lo <= i <= mid <= j <= hi <= ids@.len(),
            lo <= written <= hi,
            written - lo == (i - lo) + (j - mid),
            root_indices_wf(roots@),
            root_index_run(roots@, ids@, lo as int, mid as int),
            root_index_run(roots@, ids@, mid as int, hi as int),
            root_index_bounds(scratch@, lo as int, written as int, lo as int, hi as int),
            root_indices_sorted(roots@, scratch@, lo as int, written as int),
            root_merge_covered(ids@, scratch@, lo as int, mid as int, i as int, j as int, written as int),
            root_merge_frontier(
                roots@, ids@, scratch@, lo as int, mid as int, hi as int, i as int, j as int, written as int,
            ),
        decreases hi - written,
    {
        let ghost prior = scratch@;
        let ghost old_i = i as int;
        let ghost old_j = j as int;
        proof {
            if i < mid {
                assert(lo <= ids@[i as int] < mid);
                assert(roots@[ids@[i as int] as int].wf());
            }
            if j < hi {
                assert(mid <= ids@[j as int] < hi);
                assert(roots@[ids@[j as int] as int].wf());
            }
        }
        // Equal values take the left index, preserving input order.
        let take_left = j == hi || (i < mid && roots[ids[i]].le_rat(&roots[ids[j]]));
        let source = if take_left { i } else { j };
        let index = ids[source];
        if take_left {
            i += 1;
        } else {
            j += 1;
        }
        scratch.set(written, index);

        proof {
            let from = lo as int;
            let split = mid as int;
            let end = hi as int;
            let at = written as int;
            let rs = roots@;
            let order = ids@;
            let dest = scratch@;
            let candidate = root_index_value(rs, index);
            assert(dest[at] == index);
            assert(forall |p: int| lo <= p < at ==> #[trigger] dest[p] == prior[p]);
            assert(lo <= index < hi);
            assert(rs[index as int].wf());

            // The chosen head is no greater than either new head.
            if i < mid {
                assert(lo <= order[i as int] < mid);
                if take_left {
                    assert(rat_le(candidate, root_index_value(rs, order[i as int])));
                } else {
                    assert(!rat_le(root_index_value(rs, order[i as int]), candidate));
                    assert(rat_le(candidate, root_index_value(rs, order[i as int])));
                }
            }
            if j < hi {
                assert(mid <= order[j as int] < hi);
                assert(rat_le(candidate, root_index_value(rs, order[j as int])));
            }

            assert forall |p: int| from <= p < at implies
                rat_le(root_index_value(rs, #[trigger] dest[p]), candidate) by {
                assert(dest[p] == prior[p]);
                assert(lo <= prior[p] < hi);
                if take_left {
                    assert(old_i < mid);
                    assert(index == order[old_i]);
                } else {
                    assert(old_j < hi);
                    assert(index == order[old_j]);
                }
            }
            assert forall |p: int, q: int| from <= p < q < at + 1 implies
                rat_le(root_index_value(rs, #[trigger] dest[p]), root_index_value(rs, #[trigger] dest[q])) by {
                assert(dest[p] == prior[p]);
                if q < at {
                    assert(dest[q] == prior[q]);
                } else {
                    assert(dest[q] == index);
                }
            }
            assert forall |q: int| from <= q < at + 1 implies
                (i < mid ==> rat_le(root_index_value(rs, #[trigger] dest[q]), root_index_value(rs, order[i as int])))
                && (j < hi ==> rat_le(root_index_value(rs, dest[q]), root_index_value(rs, order[j as int]))) by {
                let v = root_index_value(rs, dest[q]);
                if q < at {
                    assert(dest[q] == prior[q]);
                    assert(lo <= prior[q] < hi);
                    assert(rs[prior[q] as int].wf());
                    assert(rat_le(v, candidate));
                    if i < mid {
                        assert(rs[order[i as int] as int].wf());
                        ExactRat::lemma_rat_le_trans(v, candidate, root_index_value(rs, order[i as int]));
                    }
                    if j < hi {
                        assert(rs[order[j as int] as int].wf());
                        ExactRat::lemma_rat_le_trans(v, candidate, root_index_value(rs, order[j as int]));
                    }
                } else {
                    assert(dest[q] == index);
                }
            }
            assert forall |p: int| (from <= p < i || split <= p < j) implies
                root_run_contains(dest, from, at + 1, #[trigger] order[p] as int) by {
                if p == source {
                    assert(dest[at] == order[p]);
                } else {
                    assert(from <= p < old_i || split <= p < old_j);
                    assert(root_run_contains(prior, from, at, order[p] as int));
                    let q = choose |q: int| from <= q < at && prior[q] == order[p];
                    assert(dest[q] == order[p]);
                }
            }
            assert(root_index_bounds(dest, from, at + 1, from, end));
            assert(root_indices_sorted(rs, dest, from, at + 1));
            assert(root_merge_frontier(rs, order, dest, from, split, end, i as int, j as int, at + 1));
            assert(root_merge_covered(order, dest, from, split, i as int, j as int, at + 1));
        }
        written += 1;
    }

    proof {
        assert(i == mid && j == hi);
        assert forall |k: int| lo <= k < hi implies
            #[trigger] root_run_contains(scratch@, lo as int, hi as int, k) by {
            let p = if k < mid {
                assert(root_run_contains(ids@, lo as int, mid as int, k));
                choose |p: int| lo <= p < mid && ids@[p] == k
            } else {
                assert(root_run_contains(ids@, mid as int, hi as int, k));
                choose |p: int| mid <= p < hi && ids@[p] == k
            };
            assert(lo <= p < i || mid <= p < j);
            assert(root_run_contains(scratch@, lo as int, hi as int, ids@[p] as int));
        }
    }
}

proof fn lemma_root_index_runs_join(
    roots: Seq<ExactRat>, ids: Seq<usize>, lo: int, mid: int, hi: int,
)
    requires
        ids.len() == roots.len(),
        0 <= lo < mid < hi <= ids.len(),
        root_indices_wf(roots),
        root_index_run(roots, ids, lo, mid),
        root_index_run(roots, ids, mid, hi),
        rat_le(root_index_value(roots, ids[mid - 1]), root_index_value(roots, ids[mid])),
    ensures
        root_index_run(roots, ids, lo, hi),
{
    assert forall |p: int| lo <= p < hi implies lo <= #[trigger] ids[p] < hi by {
        if p < mid {
            assert(lo <= ids[p] < mid);
        } else {
            assert(mid <= ids[p] < hi);
        }
    }
    assert forall |k: int| lo <= k < hi implies #[trigger] root_run_contains(ids, lo, hi, k) by {
        let p = if k < mid {
            assert(root_run_contains(ids, lo, mid, k));
            choose |p: int| lo <= p < mid && (#[trigger] ids[p]) == k
        } else {
            assert(root_run_contains(ids, mid, hi, k));
            choose |p: int| mid <= p < hi && (#[trigger] ids[p]) == k
        };
        assert(lo <= p < hi && ids[p] == k);
    }
    assert forall |p: int, q: int| lo <= p < q < hi implies
        rat_le(root_index_value(roots, #[trigger] ids[p]), root_index_value(roots, #[trigger] ids[q])) by {
        if p < mid <= q {
            let lhs = root_index_value(roots, ids[p]);
            let left_tail = root_index_value(roots, ids[mid - 1]);
            let right_head = root_index_value(roots, ids[mid]);
            let rhs = root_index_value(roots, ids[q]);
            assert(roots[ids[p] as int].wf() && roots[ids[q] as int].wf());
            assert(roots[ids[mid - 1] as int].wf() && roots[ids[mid] as int].wf());
            assert(rat_le(lhs, left_tail));
            assert(rat_le(right_head, rhs));
            ExactRat::lemma_rat_le_trans(lhs, left_tail, right_head);
            ExactRat::lemma_rat_le_trans(lhs, right_head, rhs);
        }
    }
}

fn root_sort_indices(
    roots: &[ExactRat], ids: &mut Vec<usize>, scratch: &mut Vec<usize>, lo: usize, hi: usize,
)
    requires
        old(ids)@.len() == roots@.len(),
        old(scratch)@.len() == old(ids)@.len(),
        0 <= lo <= hi <= old(ids)@.len(),
        root_indices_wf(roots@),
        forall |p: int| lo <= p < hi ==> #[trigger] old(ids)@[p] == p,
    ensures
        final(ids)@.len() == old(ids)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        forall |p: int| 0 <= p < final(ids)@.len() && !(lo <= p < hi) ==>
            #[trigger] final(ids)@[p] == old(ids)@[p],
        root_index_run(roots@, final(ids)@, lo as int, hi as int),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        proof {
            assert forall |p: int| lo <= p < hi implies
                #[trigger] root_run_contains(ids@, lo as int, hi as int, p) by {
                assert(ids@[p] == p);
            }
        }
        return;
    }
    let mid = lo + (hi - lo) / 2;
    let ghost initial = ids@;
    root_sort_indices(roots, ids, scratch, lo, mid);
    let ghost left_sorted = ids@;
    root_sort_indices(roots, ids, scratch, mid, hi);
    proof {
        assert forall |p: int| lo <= p < mid implies #[trigger] ids@[p] == left_sorted[p] by {
            assert(!(mid <= p < hi));
        }
        assert forall |k: int| lo <= k < mid implies
            #[trigger] root_run_contains(ids@, lo as int, mid as int, k) by {
            assert(root_run_contains(left_sorted, lo as int, mid as int, k));
            let p = choose |p: int| lo <= p < mid && left_sorted[p] == k;
            assert(ids@[p] == k);
        }
        assert(root_index_run(roots@, ids@, lo as int, mid as int));
    }
    // The boundary check avoids merging runs that are already in order,
    // including inputs whose values are all equal.
    let left_tail = ids[mid - 1];
    let right_head = ids[mid];
    assert(lo <= left_tail < mid && mid <= right_head < hi);
    assert(roots@[left_tail as int].wf() && roots@[right_head as int].wf());
    if roots[left_tail].le_rat(&roots[right_head]) {
        proof { lemma_root_index_runs_join(roots@, ids@, lo as int, mid as int, hi as int); }
        return;
    }
    root_merge_runs(roots, ids, scratch, lo, mid, hi);

    let mut p = lo;
    while p < hi
        invariant
            lo <= p <= hi <= ids@.len(),
            ids@.len() == scratch@.len() == initial.len(),
            forall |k: int| lo <= k < p ==> #[trigger] ids@[k] == scratch@[k],
            forall |k: int| 0 <= k < initial.len() && !(lo <= k < hi) ==> #[trigger] ids@[k] == initial[k],
        decreases hi - p,
    {
        ids.set(p, scratch[p]);
        p += 1;
    }
    proof {
        assert forall |k: int| lo <= k < hi implies
            #[trigger] root_run_contains(ids@, lo as int, hi as int, k) by {
            assert(root_run_contains(scratch@, lo as int, hi as int, k));
            let q = choose |q: int| lo <= q < hi && scratch@[q] == k;
            assert(ids@[q] == k);
        }
    }
}

#[verifier::spinoff_prover]
fn root_sort_pair(roots: &[ExactRat]) -> (res: Vec<ExactRat>)
    requires
        roots@.len() == 2,
        root_indices_wf(roots@),
    ensures
        res@.len() <= roots@.len(),
        strictly_increasing_spec(res@),
        forall|i: int| 0 <= i < roots@.len() ==> contains_rat_elem(res@, (#[trigger] roots@[i]).view_rat()),
        forall|i: int| 0 <= i < res@.len() ==> contains_rat_elem(roots@, (#[trigger] res@[i]).view_rat()),
{
    let mut out: Vec<ExactRat> = Vec::new();
    use std::cmp::Ordering;

    let cmp = roots[0].cmp_rat(&roots[1]);
    let first = if matches!(cmp, Ordering::Greater) { 1usize } else { 0usize };
    let second = 1 - first;
    out.push(roots[first].clone_rat());
    if !matches!(cmp, Ordering::Equal) {
        out.push(roots[second].clone_rat());
    }
    proof {
        assert(out@[0] == roots@[first as int]);
        assert forall |p: int| 0 <= p < out@.len() implies
            (#[trigger] out@[p]).wf()
                && contains_rat_elem(roots@, out@[p].view_rat()) by {
            let source = if p == 0 { first } else { second };
            assert(out@[p] == roots@[source as int]);
            assert(rat_eq(roots@[source as int].view_rat(), out@[p].view_rat()));
        }
        if out@.len() == 2 {
            assert(out@[1] == roots@[second as int]);
            assert(rat_lt(out@[0].view_rat(), out@[1].view_rat()));
        }
        assert forall |p: int| 0 <= p < roots@.len() implies
            contains_rat_elem(out@, (#[trigger] roots@[p]).view_rat()) by {
            if p == first || out@.len() == 1 {
                assert(rat_eq(out@[0].view_rat(), roots@[p].view_rat()));
            } else {
                assert(rat_eq(out@[1].view_rat(), roots@[p].view_rat()));
            }
        }
    }
    out
}

spec fn roots_strictly_descending(roots: Seq<ExactRat>, end: int) -> bool {
    forall |i: int, j: int| 0 <= i < j < end ==>
        rat_lt((#[trigger] roots[j]).view_rat(), (#[trigger] roots[i]).view_rat())
}

fn root_is_strictly_descending(roots: &[ExactRat]) -> (descending: bool)
    requires
        roots@.len() >= 2,
        root_indices_wf(roots@),
    ensures
        descending ==> roots_strictly_descending(roots@, roots@.len() as int),
{
    let n = roots.len();
    let mut i = 1usize;
    while i < n
        invariant
            n == roots@.len(),
            1 <= i <= n,
            root_indices_wf(roots@),
            roots_strictly_descending(roots@, i as int),
        decreases n - i,
    {
        if !roots[i].lt_rat(&roots[i - 1]) {
            return false;
        }
        proof {
            let at = i as int;
            assert forall |p: int, q: int| 0 <= p < q < at + 1 implies
                rat_lt((#[trigger] roots@[q]).view_rat(), (#[trigger] roots@[p]).view_rat()) by {
                if q == at && p < at - 1 {
                    let a = roots@[q].view_rat();
                    let b = roots@[at - 1].view_rat();
                    let c = roots@[p].view_rat();
                    assert(rat_lt(b, c));
                    assert(roots@[q].wf() && roots@[at - 1].wf() && roots@[p].wf());
                    ExactRat::lemma_rat_lt_trans(a, b, c);
                }
            }
        }
        i += 1;
    }
    true
}

fn root_clone_reversed(roots: &[ExactRat]) -> (res: Vec<ExactRat>)
    requires
        root_indices_wf(roots@),
        roots_strictly_descending(roots@, roots@.len() as int),
    ensures
        res@.len() == roots@.len(),
        strictly_increasing_spec(res@),
        forall|i: int| 0 <= i < roots@.len() ==> contains_rat_elem(res@, (#[trigger] roots@[i]).view_rat()),
        forall|i: int| 0 <= i < res@.len() ==> contains_rat_elem(roots@, (#[trigger] res@[i]).view_rat()),
{
    let n = roots.len();
    let mut out: Vec<ExactRat> = Vec::with_capacity(n);
    let mut remaining = n;
    while remaining > 0
        invariant
            remaining <= n == roots@.len(),
            out@.len() == n - remaining,
            forall |p: int| 0 <= p < out@.len() ==>
                #[trigger] out@[p] == roots@[n as int - 1 - p],
        decreases remaining,
    {
        remaining -= 1;
        out.push(roots[remaining].clone_rat());
    }
    proof {
        assert forall |p: int| 0 <= p < out@.len() implies
            (#[trigger] out@[p]).wf()
                && contains_rat_elem(roots@, out@[p].view_rat()) by {
            let source = n as int - 1 - p;
            assert(out@[p] == roots@[source]);
            assert(roots@[source].wf());
            assert(rat_eq(roots@[source].view_rat(), out@[p].view_rat()));
        }
        assert forall |p: int, q: int| 0 <= p < q < out@.len() implies
            rat_lt((#[trigger] out@[p]).view_rat(), (#[trigger] out@[q]).view_rat()) by {
            let a = n as int - 1 - p;
            let b = n as int - 1 - q;
            assert(out@[p] == roots@[a] && out@[q] == roots@[b]);
            assert(rat_lt(roots@[a].view_rat(), roots@[b].view_rat()));
        }
        assert forall |p: int| 0 <= p < roots@.len() implies
            contains_rat_elem(out@, (#[trigger] roots@[p]).view_rat()) by {
            let q = n as int - 1 - p;
            assert(out@[q] == roots@[p]);
            assert(rat_eq(out@[q].view_rat(), roots@[p].view_rat()));
        }
    }
    out
}

/// Return the original indices in nondecreasing rational-value order.
pub(crate) fn sorted_root_indices(roots: &[ExactRat]) -> (ids: Vec<usize>)
    requires
        forall|p: int| 0 <= p < roots@.len() ==> (#[trigger] roots@[p]).wf(),
    ensures
        ids@.len() == roots@.len(),
        forall|p: int| 0 <= p < ids@.len() ==> (#[trigger] ids@[p]) < roots@.len(),
        forall|index: usize| index < roots@.len() ==> #[trigger] ids@.contains(index),
        forall|p: int, q: int| 0 <= p < q < ids@.len() ==>
            rat_le(roots@[(#[trigger] ids@[p]) as int].view_rat(), roots@[(#[trigger] ids@[q]) as int].view_rat()),
{
    let n = roots.len();
    let mut ids = Vec::<usize>::with_capacity(n);
    {
        let mut scratch = Vec::<usize>::with_capacity(n);
        let mut len = 0usize;
        while len < n
            invariant
                len <= n,
                ids@.len() == len,
                scratch@.len() == len,
                forall |p: int| 0 <= p < len ==> #[trigger] ids@[p] == p,
            decreases n - len,
        {
            ids.push(len);
            scratch.push(0);
            len += 1;
        }
        root_sort_indices(roots, &mut ids, &mut scratch, 0, n);
    }
    proof {
        assert forall |index: usize| index < roots@.len() implies #[trigger] ids@.contains(index) by {
            assert(root_run_contains(ids@, 0, n as int, index as int));
            let p = choose |p: int| 0 <= p < ids@.len() && (#[trigger] ids@[p]) == index;
            assert(ids@[p] == index);
        }
    }
    ids
}

fn sort_and_dedup_roots(roots: &[ExactRat]) -> (res: Vec<ExactRat>)
    requires
        forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf(),
    ensures
        res@.len() <= roots@.len(),
        strictly_increasing_spec(res@),
        forall|i: int| 0 <= i < roots@.len() ==> contains_rat_elem(res@, (#[trigger] roots@[i]).view_rat()),
        forall|i: int| 0 <= i < res@.len() ==> contains_rat_elem(roots@, (#[trigger] res@[i]).view_rat()),
{
    let n = roots.len();
    let mut out: Vec<ExactRat> = Vec::new();
    if n == 0 {
        return out;
    }
    if n == 1 {
        let first = roots[0].clone_rat();
        out.push(first);
        proof {
            assert(out@[0] == roots@[0]);
            assert(contains_rat_elem(out@, roots@[0].view_rat()));
            assert(contains_rat_elem(roots@, out@[0].view_rat()));
        }
        return out;
    }

    if n == 2 {
        return root_sort_pair(roots);
    }

    // Strict descent rules out ties, so reversal is already stable and deduplicated.
    if root_is_strictly_descending(roots) {
        return root_clone_reversed(roots);
    }

    // Sort only indices; copy each distinct representative exactly once.
    let ids = sorted_root_indices(roots);
    proof {
        assert forall |k: int| 0 <= k < n implies
            #[trigger] root_run_contains(ids@, 0, n as int, k) by {
            assert(k as usize == k);
            assert(ids@.contains(k as usize));
            let p = choose |p: int| 0 <= p < ids@.len() && (#[trigger] ids@[p]) == k as usize;
            assert(ids@[p] == k);
        }
        assert(root_index_run(roots@, ids@, 0, n as int));
    }

    let mut pos = 0usize;
    let ghost mut last_source = 0int;
    while pos < n
        invariant
            n == roots@.len() == ids@.len(),
            pos <= n,
            root_indices_wf(roots@),
            root_index_run(roots@, ids@, 0, n as int),
            out@.len() <= pos,
            (pos == 0) == (out@.len() == 0),
            pos > 0 ==> 0 <= last_source < pos && out@.last() == roots@[ids@[last_source as int] as int],
            strictly_increasing_spec(out@),
            forall |p: int| 0 <= p < pos ==>
                contains_rat_elem(out@, root_index_value(roots@, #[trigger] ids@[p])),
            forall |q: int| 0 <= q < out@.len() ==>
                root_has_source(roots@, #[trigger] out@[q]),
        decreases n - pos,
    {
        let index = ids[pos];
        assert(index < roots@.len());
        let candidate = &roots[index];
        let ghost before = out@;
        let ghost original = roots@;
        let ghost order = ids@;
        let ghost value = candidate.view_rat();
        proof {
            assert(candidate.wf());
            if pos > 0 {
                assert(out@.last().wf());
                assert(rat_le(out@.last().view_rat(), value));
            }
        }
        if pos == 0 || out[out.len() - 1].lt_rat(candidate) {
            out.push(candidate.clone_rat());
            proof {
                last_source = pos as int;
                assert(out@[before.len() as int] == original[index as int]);
                assert forall |q: int| 0 <= q < out@.len() implies
                    (#[trigger] out@[q]).wf() by {
                    if q < before.len() {
                        assert(out@[q] == before[q]);
                    }
                }
                assert forall |p: int, q: int| 0 <= p < q < out@.len() implies
                    rat_lt((#[trigger] out@[p]).view_rat(), (#[trigger] out@[q]).view_rat()) by {
                    assert(out@[p] == before[p]);
                    if q < before.len() {
                        assert(out@[q] == before[q]);
                    } else if p < before.len() - 1 {
                        assert(before.last() == before[(before.len() - 1) as int]);
                        assert(rat_lt(before[p].view_rat(), before.last().view_rat()));
                        ExactRat::lemma_rat_lt_trans(before[p].view_rat(), before.last().view_rat(), value);
                    } else {
                        assert(before[p] == before.last());
                    }
                }
                assert forall |p: int| 0 <= p < pos + 1 implies
                    contains_rat_elem(out@, root_index_value(original, #[trigger] order[p])) by {
                    let v = root_index_value(original, order[p]);
                    if p < pos {
                        let q = choose |q: int| 0 <= q < before.len() && rat_eq((#[trigger] before[q]).view_rat(), v);
                        assert(rat_eq(out@[q].view_rat(), v));
                    } else {
                        assert(rat_eq(out@[before.len() as int].view_rat(), v));
                    }
                }
                assert forall |q: int| 0 <= q < out@.len() implies
                    root_has_source(original, #[trigger] out@[q]) by {
                    if q < before.len() {
                        assert(root_has_source(original, before[q]));
                        let j = choose |j: int| 0 <= j < original.len() && before[q] == original[j];
                        assert(out@[q] == original[j]);
                    } else {
                        assert(out@[q] == original[index as int]);
                    }
                }
            }
        } else {
            proof {
                let q = (out@.len() - 1) as int;
                assert(out@[q] == out@.last());
                assert(rat_eq(out@[q].view_rat(), value));
                assert(contains_rat_elem(out@, root_index_value(roots@, order[pos as int])));
            }
        }
        pos += 1;
    }
    proof {
        assert forall |index: int| 0 <= index < roots@.len() implies
            contains_rat_elem(out@, (#[trigger] roots@[index]).view_rat()) by {
            assert(root_run_contains(ids@, 0, n as int, index));
            let p = choose |p: int| 0 <= p < n && ids@[p] == index;
            assert(contains_rat_elem(out@, root_index_value(roots@, ids@[p])));
        }
        assert forall |q: int| 0 <= q < out@.len() implies
            contains_rat_elem(roots@, (#[trigger] out@[q]).view_rat()) by {
            let j = choose |j: int| 0 <= j < roots@.len() && out@[q] == roots@[j];
            assert(rat_eq(roots@[j].view_rat(), out@[q].view_rat()));
        }
    }
    out
}

/// Tier 3 Sorted-Cell canonical sample-point construction.
/// Mirrors `CRV.samplePointsQ`, `CRV.samplePointsQ_nonempty`, `CRV.samplePointsQ_length_le`,
/// `CRV.samplePointsQ_strictMono`, and `CRV.mem_samplePointsQ_of_mem`.
#[verifier::spinoff_prover]
pub fn build_sample_points(roots: &[ExactRat]) -> (samples: Vec<ExactRat>)
    requires
        forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf(),
    ensures
        samples@.len() > 0,
        samples@.len() <= ((2 * roots@.len()) + 1),
        strictly_increasing_spec(samples@),
        forall|i: int| 0 <= i < roots@.len() ==> contains_rat_elem(samples@, (#[trigger] roots@[i]).view_rat()),
{
    let dedup = sort_and_dedup_roots(roots);
    if dedup.len() == 0 {
        proof {
            if roots@.len() > 0 {
                assert(contains_rat_elem(dedup@, roots@[0].view_rat()));
            }
        }
        let mut samples: Vec<ExactRat> = Vec::new();
        samples.push(ExactRat::zero());
        return samples;
    }

    let one = ExactRat::one();
    let mut samples: Vec<ExactRat> = Vec::new();
    let first = dedup[0].sub(&one);
    proof {
        ExactRat::lemma_rat_sub_one_lt(dedup@[0].view_rat(), first.view_rat());
    }
    samples.push(first);

    let mut i: usize = 0;
    while i < dedup.len()
        invariant
            0 <= i <= dedup@.len(),
            dedup@.len() > 0,
            dedup@.len() <= roots@.len(),
            strictly_increasing_spec(dedup@),
            one.wf(),
            one.view_rat() == (1int, 1int),
            samples@.len() == 2 * (i as int) + 1,
            strictly_increasing_spec(samples@),
            i < dedup@.len() ==> rat_lt(samples@[2 * (i as int)].view_rat(), dedup@[i as int].view_rat()),
            forall|k: int| 0 <= k < i ==> (#[trigger] samples@[2 * k + 1]) == dedup@[k],
        decreases dedup@.len() - i,
    {
        let ghost pre_len: int = samples@.len() as int;
        let ghost prev_tail = samples@[pre_len - 1];
        let cur = dedup[i].clone_rat();
        samples.push(cur);
        proof {
            assert forall|a: int| 0 <= a < pre_len
                implies rat_lt((#[trigger] samples@[a]).view_rat(), samples@[pre_len].view_rat()) by {
                if a < pre_len - 1 {
                    ExactRat::lemma_rat_lt_trans(
                        samples@[a].view_rat(),
                        prev_tail.view_rat(),
                        cur.view_rat(),
                    );
                }
            };
        }

        let ghost mid_len: int = samples@.len() as int;
        let next_pt = if i + 1 < dedup.len() {
            let m = dedup[i].midpoint(&dedup[i + 1]);
            proof {
                ExactRat::lemma_rat_mid_between(
                    dedup@[i as int].view_rat(),
                    dedup@[(i + 1) as int].view_rat(),
                    m.view_rat(),
                );
            }
            m
        } else {
            let a = dedup[i].add(&one);
            proof {
                ExactRat::lemma_rat_lt_add_one(dedup@[i as int].view_rat(), a.view_rat());
            }
            a
        };
        samples.push(next_pt);
        proof {
            assert forall|a: int| 0 <= a < mid_len
                implies rat_lt((#[trigger] samples@[a]).view_rat(), samples@[mid_len].view_rat()) by {
                if a < mid_len - 1 {
                    ExactRat::lemma_rat_lt_trans(
                        samples@[a].view_rat(),
                        cur.view_rat(),
                        next_pt.view_rat(),
                    );
                }
            };
        }
        i += 1;
    }

    proof {
        assert forall|r_idx: int| 0 <= r_idx < roots@.len()
            implies contains_rat_elem(samples@, (#[trigger] roots@[r_idx]).view_rat()) by {
            assert(contains_rat_elem(dedup@, roots@[r_idx].view_rat()));
            let k = choose|k: int| 0 <= k < dedup@.len() && rat_eq(dedup@[k].view_rat(), roots@[r_idx].view_rat());
            assert(samples@[2 * k + 1] == dedup@[k]);
            assert(rat_eq(samples@[2 * k + 1].view_rat(), roots@[r_idx].view_rat()));
        };
    }
    samples
}

} // verus!

/// 1-variable Boolean LRA combination compiled by `tiered_decide_1`.
pub enum BoolLRA {
    Atom(LinearAtom1D),
    Guard(bool),
    Neg(Box<BoolLRA>),
    Conj(Box<BoolLRA>, Box<BoolLRA>),
    Disj(Box<BoolLRA>, Box<BoolLRA>),
}

impl_iter_ast! {
    ty: BoolLRA,
    eq: true,
    dummy: BoolLRA::Guard(false),
    leaves_tuple: [Atom, Guard],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RqcTierUsed {
    Helly { scanned_excl: bool },
    SortedCell { sample_count: usize },
}

impl BoolLRA {
    pub fn eval_rat(&self, z: &ExactRat) -> bool {
        enum Op<'a> {
            Enter(&'a BoolLRA),
            ExitNeg,
            AfterConjLeft(&'a BoolLRA),
            AfterDisjLeft(&'a BoolLRA),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    BoolLRA::Atom(a) => vals.push(a.eval_rat(z)),
                    BoolLRA::Guard(b) => vals.push(*b),
                    BoolLRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    BoolLRA::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    BoolLRA::Disj(p, q) => {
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
        vals.pop().unwrap()
    }

    pub fn roots_of(&self) -> Vec<ExactRat> {
        let mut out = Vec::new();
        self.collect_roots(&mut out);
        out
    }

    fn collect_roots(&self, out: &mut Vec<ExactRat>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolLRA::Atom(a) => {
                    if let Some(r) = a.root() {
                        out.push(r);
                    }
                }
                BoolLRA::Guard(_) => {}
                BoolLRA::Neg(p) => stack.push(p),
                BoolLRA::Conj(p, q) | BoolLRA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    pub fn collect_conj(&self, acc: &mut ConjBounds) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolLRA::Atom(a) => acc.push_sign_split(sign_split_bound(&a.a, &a.b, a.op)),
                BoolLRA::Guard(b) => acc.guards = acc.guards && *b,
                BoolLRA::Conj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                BoolLRA::Neg(_) | BoolLRA::Disj(_, _) => return false,
            }
        }
        true
    }

    pub fn flatten_conj(&self) -> Option<ConjBounds> {
        let mut acc = ConjBounds::empty_true();
        if self.collect_conj(&mut acc) {
            Some(acc)
        } else {
            None
        }
    }
}

/// Decide `∃z ∈ ℝ. p(z)` using Tier 1/2 (`helly_decide`) for conjunctive queries
/// and Tier 3 (`build_sample_points`) when negations or disjunctions appear.
/// Mirrors `CRV.tieredDecide1` & `CRV.tieredDecide1_sound` in `CrvBlock3/RQCTiers.lean`.
pub fn tiered_decide_1(p: &BoolLRA) -> (bool, RqcTierUsed) {
    if let Some(b) = p.flatten_conj() {
        let (ans, scanned_ghost) = helly_decide(b.guards, &b.lowers, &b.uppers, &b.excluded);
        let scanned_excl = match (
            b.lowers.iter().fold(LowerBound::NegInf, |acc, x| acc.max_bound(x)),
            b.uppers.iter().fold(UpperBound::PosInf, |acc, x| acc.min_bound(x)),
        ) {
            (
                LowerBound::Finite { val: l, strict: ls },
                UpperBound::Finite { val: u, strict: us },
            ) => b.guards && !ls && !us && l.eq_rat(&u),
            _ => false,
        };
        let _ = scanned_ghost;
        (ans, RqcTierUsed::Helly { scanned_excl })
    } else {
        let samples = build_sample_points(&p.roots_of());
        let sample_count = samples.len();
        let ans = samples.iter().any(|q| p.eval_rat(q));
        (ans, RqcTierUsed::SortedCell { sample_count })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::num::BigRat;
    use num_bigint::BigInt;
    use num_rational::BigRational;

    #[test]
    fn sort_roots_reverses_strict_descent_and_keeps_stable_ties() {
        let descending = [
            ExactRat::from_i64(3),
            ExactRat::from_i64(2),
            ExactRat::from_i64(1),
            ExactRat::from_i64(0),
        ];
        assert!(root_is_strictly_descending(&descending));
        assert!(
            sort_and_dedup_roots(&descending)
                .iter()
                .eq(descending.iter().rev())
        );

        let tied = [
            ExactRat::from_i64(3),
            ExactRat::Small { num: 2, den: 4 },
            ExactRat::Small { num: 1, den: 2 },
            ExactRat::from_i64(0),
        ];
        assert!(!root_is_strictly_descending(&tied));
        let sorted = sort_and_dedup_roots(&tied);
        assert!(matches!(
            sorted.as_slice(),
            [
                ExactRat::Small { num: 0, den: 1 },
                ExactRat::Small { num: 2, den: 4 },
                ExactRat::Small { num: 3, den: 1 },
            ]
        ));
    }

    #[test]
    fn sort_roots_preserves_first_representative_of_equal_values() {
        let scale = BigInt::from(1u8) << 144usize;
        let first_half =
            ExactRat::Big(BigRat(BigRational::new_raw(scale.clone(), scale << 1usize)));
        let half = ExactRat::Small { num: 1, den: 2 };
        let pair = sort_and_dedup_roots(&[first_half.clone(), half.clone()]);
        assert!(matches!(pair.as_slice(), [ExactRat::Big(_)]));

        let roots = [
            ExactRat::from_i64(3),
            first_half,
            ExactRat::from_i64(0),
            half,
            ExactRat::from_i64(-1),
            ExactRat::Small { num: 3, den: 6 },
            ExactRat::from_i64(-2),
        ];
        let sorted = sort_and_dedup_roots(&roots);
        assert!(matches!(
            sorted.as_slice(),
            [
                ExactRat::Small { num: -2, den: 1 },
                ExactRat::Small { num: -1, den: 1 },
                ExactRat::Small { num: 0, den: 1 },
                ExactRat::Big(_),
                ExactRat::Small { num: 3, den: 1 },
            ]
        ));
        assert!(sorted[3].eq_rat(&roots[3]));
    }
}
