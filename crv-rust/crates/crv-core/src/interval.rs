//! Rational intervals `I ⊆ [0, ∞)` and well-formedness / containment predicates
//! extracted from `formalization-final/EventSequence.lean` and `crv-lean/CrvBase.lean`.

use vstd::prelude::*;

use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_eq, rat_le, rat_lt, rat_zero};

verus! {

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum RightBound {
    Finite(ExactRat),
    Infinite,
}

impl RightBound {
    pub open spec fn wf(&self) -> bool {
        match *self {
            RightBound::Finite(u) => u.wf(),
            RightBound::Infinite => true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Interval {
    pub left: ExactRat,
    pub right: RightBound,
    pub left_open: bool,
    pub right_open: bool,
}

impl Interval {
    pub open spec fn wf(&self) -> bool {
        self.left.wf() && self.right.wf()
    }

    pub open spec fn well_formed_spec(&self) -> bool {
        self.wf()
            && (rat_le(rat_zero(), self.left.view_rat()) && match self.right {
                RightBound::Infinite => true,
                RightBound::Finite(u) => {
                    (rat_lt(self.left.view_rat(), u.view_rat()) || (rat_eq(self.left.view_rat(), u.view_rat()) && (!self.left_open && !self.right_open)))
                }
            })
    }

    pub open spec fn lower_ok_spec(&self, d: (int, int)) -> bool {
        if self.left_open {
            rat_lt(self.left.view_rat(), d)
        } else {
            rat_le(self.left.view_rat(), d)
        }
    }

    pub open spec fn upper_ok_spec(&self, d: (int, int)) -> bool {
        match self.right {
            RightBound::Infinite => true,
            RightBound::Finite(b) => {
                if self.right_open {
                    rat_lt(d, b.view_rat())
                } else {
                    rat_le(d, b.view_rat())
                }
            }
        }
    }

    pub open spec fn contains_rat_spec(&self, d: (int, int)) -> bool {
        self.lower_ok_spec(d) && self.upper_ok_spec(d)
    }

    pub fn closed_point(c: ExactRat) -> (res: Self)
        requires
            c.wf(),
            rat_le(rat_zero(), c.view_rat()),
        ensures
            res.well_formed_spec(),
            rat_eq(res.left.view_rat(), c.view_rat()),
            res.left_open == false,
            match res.right {
                RightBound::Finite(u) => rat_eq(u.view_rat(), c.view_rat()),
                RightBound::Infinite => false,
            },
            res.right_open == false,
    {
        let right = RightBound::Finite(c.clone_rat());
        Interval {
            left: c,
            right,
            left_open: false,
            right_open: false,
        }
    }

    pub fn closed(left: ExactRat, right: ExactRat) -> (res: Self)
        requires
            left.wf(),
            right.wf(),
        ensures
            res.wf(),
            rat_eq(res.left.view_rat(), left.view_rat()),
            res.left_open == false,
            match res.right {
                RightBound::Finite(u) => rat_eq(u.view_rat(), right.view_rat()),
                RightBound::Infinite => false,
            },
            res.right_open == false,
    {
        Interval {
            left,
            right: RightBound::Finite(right),
            left_open: false,
            right_open: false,
        }
    }

    pub fn unbounded(left: ExactRat, left_open: bool) -> (res: Self)
        requires
            left.wf(),
        ensures
            res.wf(),
            rat_eq(res.left.view_rat(), left.view_rat()),
            res.left_open == left_open,
            matches!(res.right, RightBound::Infinite),
            res.right_open == true,
    {
        Interval {
            left,
            right: RightBound::Infinite,
            left_open,
            right_open: true,
        }
    }

    pub fn clone_interval(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res == *self,
    {
        let right = match &self.right {
            RightBound::Infinite => RightBound::Infinite,
            RightBound::Finite(u) => RightBound::Finite(u.clone_rat()),
        };
        Interval {
            left: self.left.clone_rat(),
            right,
            left_open: self.left_open,
            right_open: self.right_open,
        }
    }

    pub fn is_well_formed(&self) -> (b: bool)
        ensures
            b == self.well_formed_spec(),
    {
        if !crate::trace::exact_rat_is_wf(&self.left) {
            return false;
        }
        let zero = ExactRat::zero();
        if !zero.le_rat(&self.left) {
            return false;
        }
        match &self.right {
            RightBound::Infinite => true,
            RightBound::Finite(u) => {
                if !crate::trace::exact_rat_is_wf(u) {
                    return false;
                }
                if self.left.lt_rat(u) {
                    true
                } else {
                    self.left.eq_rat(u) && !self.left_open && !self.right_open
                }
            }
        }
    }

    pub fn lower_ok(&self, d: &ExactRat) -> (b: bool)
        requires
            self.wf(),
            d.wf(),
        ensures
            b == self.lower_ok_spec(d.view_rat()),
    {
        if self.left_open {
            self.left.lt_rat(d)
        } else {
            self.left.le_rat(d)
        }
    }

    pub fn upper_ok(&self, d: &ExactRat) -> (b: bool)
        requires
            self.wf(),
            d.wf(),
        ensures
            b == self.upper_ok_spec(d.view_rat()),
    {
        match &self.right {
            RightBound::Infinite => true,
            RightBound::Finite(b) => {
                if self.right_open {
                    d.lt_rat(b)
                } else {
                    d.le_rat(b)
                }
            }
        }
    }

    pub fn contains(&self, d: &ExactRat) -> (b: bool)
        requires
            self.wf(),
            d.wf(),
        ensures
            b == self.contains_rat_spec(d.view_rat()),
    {
        self.lower_ok(d) && self.upper_ok(d)
    }

    /// Mirrors `CrvBlock4.upper_at_anti` from `CrvBlock4/SinceQueue.lean`.
    pub proof fn lemma_upper_ok_anti(&self, a: (int, int), b: (int, int))
        requires
            self.wf(),
            a.1 > 0,
            b.1 > 0,
            rat_le(a, b),
            self.upper_ok_spec(b),
        ensures
            self.upper_ok_spec(a),
    {
        match self.right {
            RightBound::Infinite => {}
            RightBound::Finite(u) => {
                assert(u.view_rat().1 > 0);
                if self.right_open {
                    assert(a.0 * u.view_rat().1 < u.view_rat().0 * a.1) by (nonlinear_arith)
                        requires
                            a.1 > 0,
                            b.1 > 0,
                            u.view_rat().1 > 0,
                            a.0 * b.1 <= b.0 * a.1,
                            b.0 * u.view_rat().1 < u.view_rat().0 * b.1;
                } else {
                    assert(a.0 * u.view_rat().1 <= u.view_rat().0 * a.1) by (nonlinear_arith)
                        requires
                            a.1 > 0,
                            b.1 > 0,
                            u.view_rat().1 > 0,
                            a.0 * b.1 <= b.0 * a.1,
                            b.0 * u.view_rat().1 <= u.view_rat().0 * b.1;
                }
            }
        }
    }

    /// Mirrors `CrvBlock4.lower_at_mono` from `CrvBlock4/SinceQueue.lean`.
    pub proof fn lemma_lower_ok_mono(&self, a: (int, int), b: (int, int))
        requires
            self.wf(),
            a.1 > 0,
            b.1 > 0,
            rat_le(a, b),
            self.lower_ok_spec(a),
        ensures
            self.lower_ok_spec(b),
    {
        assert(self.left.view_rat().1 > 0);
        if self.left_open {
            assert(self.left.view_rat().0 * b.1 < b.0 * self.left.view_rat().1) by (nonlinear_arith)
                requires
                    a.1 > 0,
                    b.1 > 0,
                    self.left.view_rat().1 > 0,
                    a.0 * b.1 <= b.0 * a.1,
                    self.left.view_rat().0 * a.1 < a.0 * self.left.view_rat().1;
        } else {
            assert(self.left.view_rat().0 * b.1 <= b.0 * self.left.view_rat().1) by (nonlinear_arith)
                requires
                    a.1 > 0,
                    b.1 > 0,
                    self.left.view_rat().1 > 0,
                    a.0 * b.1 <= b.0 * a.1,
                    self.left.view_rat().0 * a.1 <= a.0 * self.left.view_rat().1;
        }
    }
}

} // verus!
