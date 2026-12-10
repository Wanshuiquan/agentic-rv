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
            SignSplitBound::Bound { op: _, threshold } => threshold.wf(),
        }
    }

    pub open spec fn holds_rat_spec(&self, z: (int, int)) -> bool {
        match *self {
            SignSplitBound::Guard(b) => b,
            SignSplitBound::Bound { op, threshold } => op.eval_rat_spec(z, threshold.view_rat()),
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
            LowerBound::Finite { val, strict: _ } => val.wf(),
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
            (LowerBound::NegInf, _) => true,
            (LowerBound::Finite { .. }, LowerBound::NegInf) => false,
            (LowerBound::Finite { val: a, strict: sa }, LowerBound::Finite { val: b, strict: sb }) => {
                rat_lt(a.view_rat(), b.view_rat())
                    || (rat_eq(a.view_rat(), b.view_rat()) && (!sa || sb))
            }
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
            res == (if self.le_spec(rhs) { *rhs } else { *self }),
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
            UpperBound::Finite { val, strict: _ } => val.wf(),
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
            (_, UpperBound::PosInf) => true,
            (UpperBound::PosInf, UpperBound::Finite { .. }) => false,
            (UpperBound::Finite { val: a, strict: sa }, UpperBound::Finite { val: b, strict: sb }) => {
                rat_lt(a.view_rat(), b.view_rat())
                    || (rat_eq(a.view_rat(), b.view_rat()) && (!sb || sa))
            }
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
            res == (if self.le_spec(rhs) { *self } else { *rhs }),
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
        (LowerBound::Finite { val: l, strict: ls }, UpperBound::Finite { val: u, strict: us }) => {
            rat_eq(l.view_rat(), u.view_rat()) && !ls && !us
        }
        _ => false,
    }
}

pub open spec fn helly_decide_bounds_spec(lo: LowerBound, hi: UpperBound, excl: Seq<ExactRat>) -> bool {
    match (lo, hi) {
        (LowerBound::NegInf, _) => true,
        (_, UpperBound::PosInf) => true,
        (LowerBound::Finite { val: l, strict: ls }, UpperBound::Finite { val: u, strict: us }) => {
            if rat_lt(l.view_rat(), u.view_rat()) {
                true
            } else if rat_lt(u.view_rat(), l.view_rat()) {
                false
            } else if ls || us {
                false
            } else {
                !contains_rat_elem(excl, l.view_rat())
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
        res.1@ ==> (guards && is_closed_singleton_spec(fold_max_lower_spec(lowers@), fold_min_upper_spec(uppers@))),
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
    pub fn empty_true() -> Self {
        Self {
            guards: true,
            lowers: Vec::new(),
            uppers: Vec::new(),
            excluded: Vec::new(),
        }
    }

    pub fn push_sign_split(&mut self, b: SignSplitBound) {
        match b {
            SignSplitBound::Guard(g) => {
                self.guards = self.guards && g;
            }
            SignSplitBound::Bound { op, threshold } => match op {
                CmpOp::Eq => {
                    self.lowers.push(LowerBound::Finite {
                        val: threshold.clone(),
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

    pub fn combine(self, other: Self) -> Self {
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
                Some(r) => r.wf(),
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

#[verifier::external_body]
fn sort_and_dedup_roots(roots: &[ExactRat]) -> (res: Vec<ExactRat>)
    requires
        forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf(),
    ensures
        res@.len() <= roots@.len(),
        strictly_increasing_spec(res@),
        forall|i: int| 0 <= i < roots@.len() ==> contains_rat_elem(res@, (#[trigger] roots@[i]).view_rat()),
{
    let mut sorted = roots.to_vec();
    sorted.sort();
    let mut out: Vec<ExactRat> = Vec::new();
    for x in sorted {
        if out.last().is_none_or(|prev| !prev.eq_rat(&x)) {
            out.push(x);
        }
    }
    out
}

/// Tier 3 Sorted-Cell canonical sample-point construction.
/// Mirrors `CRV.samplePointsQ`, `CRV.samplePointsQ_nonempty`, `CRV.samplePointsQ_length_le`,
/// `CRV.samplePointsQ_strictMono`, and `CRV.mem_samplePointsQ_of_mem`.
pub fn build_sample_points(roots: &[ExactRat]) -> (samples: Vec<ExactRat>)
    requires
        forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] roots@[i]).wf(),
    ensures
        samples@.len() > 0,
        samples@.len() <= 2 * roots@.len() + 1,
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

impl Drop for BoolLRA {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &BoolLRA) -> bool {
            matches!(n, BoolLRA::Atom(_) | BoolLRA::Guard(_))
        }
        #[inline]
        fn all_children_leaves(n: &BoolLRA) -> bool {
            match n {
                BoolLRA::Atom(_) | BoolLRA::Guard(_) => true,
                BoolLRA::Neg(p) => is_leaf(p),
                BoolLRA::Conj(p, q) | BoolLRA::Disj(p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut BoolLRA, stack: &mut Vec<BoolLRA>) {
            match n {
                BoolLRA::Atom(_) | BoolLRA::Guard(_) => {}
                BoolLRA::Neg(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), BoolLRA::Guard(false)));
                    }
                }
                BoolLRA::Conj(p, q) | BoolLRA::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), BoolLRA::Guard(false)));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), BoolLRA::Guard(false)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<BoolLRA> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for BoolLRA {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a BoolLRA),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    BoolLRA::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    BoolLRA::Guard(b) => f.debug_tuple("Guard").field(b).finish()?,
                    BoolLRA::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    BoolLRA::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    BoolLRA::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for BoolLRA {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a BoolLRA),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolLRA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    BoolLRA::Atom(a) => vals.push(BoolLRA::Atom(a.clone())),
                    BoolLRA::Guard(b) => vals.push(BoolLRA::Guard(*b)),
                    BoolLRA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    BoolLRA::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    BoolLRA::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for BoolLRA {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (BoolLRA::Atom(a), BoolLRA::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (BoolLRA::Guard(a), BoolLRA::Guard(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (BoolLRA::Neg(p1), BoolLRA::Neg(p2)) => stack.push((p1, p2)),
                (BoolLRA::Conj(p1, q1), BoolLRA::Conj(p2, q2))
                | (BoolLRA::Disj(p1, q1), BoolLRA::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for BoolLRA {}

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
