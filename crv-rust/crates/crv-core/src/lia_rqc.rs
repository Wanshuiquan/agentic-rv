//! Three-tier Efficient Integer LIA RQC (`philly.pdf` §1.6.6 + `CrvBlock5/`):
//! - Tier 1: `lia_sign_split_bound` using Euclidean `floor`/`ceil` cuts (`CrvBlock5/LiaSignSplit.lean`)
//! - Tier 2: `lia_helly_decide_with_probe` with `O(1)` wide-interval skip (`CrvBlock5/LiaHelly.lean`)
//! - Tier 3: `build_lia_sample_points` (`O(|cuts| * (M + 1))`, zero pairwise midpoints) &
//!   `tiered_lia_decide_1` (`CrvBlock5/LiaCutSampling.lean`)

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use vstd::prelude::*;

use crate::int_num::{ExactInt, lcm_checked_usize};
use crate::lia_compiler::LiaCompileError;
use crate::rqc::CmpOp;

verus! {

/// Maximum congruence LCM period allowed for finite cut-neighborhood enumeration
/// on non-conjunctive Presburger formulas (`Disj`/`Neg` mixing congruences).
pub const MAX_LIA_ENUM_PERIOD: usize = 16_384;

pub open spec fn cmp_eval_int_spec(op: CmpOp, x: int, y: int) -> bool {
    match op {
        CmpOp::Eq => x == y,
        CmpOp::Ne => x != y,
        CmpOp::Lt => x < y,
        CmpOp::Le => x <= y,
        CmpOp::Gt => y < x,
        CmpOp::Ge => y <= x,
    }
}

pub fn cmp_eval_int(op: CmpOp, x: &ExactInt, y: &ExactInt) -> (b: bool)
    ensures
        b == cmp_eval_int_spec(op, x.view_int(), y.view_int()),
{
    match op {
        CmpOp::Eq => x.eq_int(y),
        CmpOp::Ne => !x.eq_int(y),
        CmpOp::Lt => x.lt_int(y),
        CmpOp::Le => x.le_int(y),
        CmpOp::Gt => y.lt_int(x),
        CmpOp::Ge => y.le_int(x),
    }
}

pub proof fn lemma_floor_div_pos_iff(b: int, d: int, q: int, r: int, z: int)
    requires
        d > 0,
        b == d * q + r,
        0 <= r && r < d,
    ensures
        (d * z <= b) <==> (z <= q),
{
    if z <= q {
        assert(d * z <= b) by (nonlinear_arith)
            requires
                d > 0,
                b == d * q + r,
                0 <= r,
                z <= q;
    } else {
        assert(d * z > b) by (nonlinear_arith)
            requires
                d > 0,
                b == d * q + r,
                r < d,
                z >= q + 1;
    }
}

pub proof fn lemma_ceil_div_pos_iff(b: int, d: int, q_neg: int, r_neg: int, z: int)
    requires
        d > 0,
        -b == d * q_neg + r_neg,
        0 <= r_neg && r_neg < d,
    ensures
        (b <= d * z) <==> (-q_neg <= z),
{
    lemma_floor_div_pos_iff(-b, d, q_neg, r_neg, -z);
    assert((b <= d * z) <==> (d * (-z) <= -b)) by (nonlinear_arith)
        requires
            true;
}

pub proof fn lemma_pos_mul_eq_iff(b: int, d: int, q: int, r: int, z: int)
    requires
        d > 0,
        b == d * q + r,
        0 <= r && r < d,
    ensures
        (d * z == b) <==> (r == 0 && z == q),
{
    if r == 0 && z == q {
        assert(d * z == b) by (nonlinear_arith)
            requires
                b == d * q + r,
                r == 0,
                z == q;
    }
    if d * z == b {
        if z < q {
            assert(d * z < b) by (nonlinear_arith)
                requires
                    d > 0,
                    b == d * q + r,
                    0 <= r,
                    z <= q - 1;
        } else if z > q {
            assert(d * z > b) by (nonlinear_arith)
                requires
                    d > 0,
                    b == d * q + r,
                    r < d,
                    z >= q + 1;
        } else {
            assert(r == 0 && z == q) by (nonlinear_arith)
                requires
                    d * z == b,
                    b == d * q + r,
                    z == q;
        }
    }
}

pub proof fn lemma_cmp_neg_flip(a: int, b: int, z: int, op: CmpOp)
    requires
        a < 0,
    ensures
        cmp_eval_int_spec(op.rev_spec(), -a * z, -b) <==> cmp_eval_int_spec(op, a * z, b),
{
    assert((-a) * z == -(a * z)) by (nonlinear_arith)
        requires
            a < 0;
}

/// Canonical unit-coefficient Tier-1 split result for integer constraints.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum LiaSplitBound {
    Guard(bool),
    Lower(ExactInt),
    Upper(ExactInt),
    Exact(ExactInt),
    Neq(ExactInt),
}

impl LiaSplitBound {
    pub open spec fn holds_int_spec(&self, z: int) -> bool {
        match *self {
            LiaSplitBound::Guard(b) => b,
            LiaSplitBound::Lower(l) => l.view_int() <= z,
            LiaSplitBound::Upper(u) => z <= u.view_int(),
            LiaSplitBound::Exact(c) => z == c.view_int(),
            LiaSplitBound::Neq(c) => z != c.view_int(),
        }
    }

    pub open spec fn has_cut_spec(&self) -> bool {
        !matches!(*self, LiaSplitBound::Guard(_))
    }
}

/// Floor division `floor(b / d)` for strictly positive `d > 0` (`CRV.floorDivPos`).
pub fn floor_div_pos(b: &ExactInt, d: &ExactInt) -> (res: ExactInt)
    requires
        d.view_int() > 0,
    ensures
        res.view_int() == b.view_int() / d.view_int(),
        d.view_int() * res.view_int() <= b.view_int(),
        b.view_int() < d.view_int() * (res.view_int() + 1),
{
    #[allow(unused_variables)]
    let (q, r) = b.div_rem_euclid_pos(d);
    proof {
        assert(d.view_int() * q.view_int() <= b.view_int()) by (nonlinear_arith)
            requires
                b.view_int() == d.view_int() * q.view_int() + r.view_int(),
                0 <= r.view_int();
        assert(b.view_int() < d.view_int() * (q.view_int() + 1)) by (nonlinear_arith)
            requires
                d.view_int() > 0,
                b.view_int() == d.view_int() * q.view_int() + r.view_int(),
                r.view_int() < d.view_int();
    }
    q
}

/// Ceiling division `ceil(b / d) = -floor((-b) / d)` for strictly positive `d > 0` (`CRV.ceilDivPos`).
pub fn ceil_div_pos(b: &ExactInt, d: &ExactInt) -> (res: ExactInt)
    requires
        d.view_int() > 0,
    ensures
        res.view_int() == -(-b.view_int() / d.view_int()),
        d.view_int() * (res.view_int() - 1) < b.view_int(),
        b.view_int() <= d.view_int() * res.view_int(),
{
    let neg_b = b.neg();
    #[allow(unused_variables)]
    let (q_neg, r_neg) = neg_b.div_rem_euclid_pos(d);
    let q = q_neg.neg();
    proof {
        assert(d.view_int() * (q.view_int() - 1) < b.view_int()) by (nonlinear_arith)
            requires
                d.view_int() > 0,
                -b.view_int() == d.view_int() * q_neg.view_int() + r_neg.view_int(),
                r_neg.view_int() < d.view_int(),
                q.view_int() == -q_neg.view_int();
        assert(b.view_int() <= d.view_int() * q.view_int()) by (nonlinear_arith)
            requires
                -b.view_int() == d.view_int() * q_neg.view_int() + r_neg.view_int(),
                0 <= r_neg.view_int(),
                q.view_int() == -q_neg.view_int();
    }
    q
}

fn lia_sign_split_pos(d: &ExactInt, s: &ExactInt, op: CmpOp) -> (res: LiaSplitBound)
    requires
        d.view_int() > 0,
    ensures
        forall|z: int| (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()),
{
    let one = ExactInt::one();
    match op {
        CmpOp::Eq => {
            let (q, r) = s.div_rem_euclid_pos(d);
            if r.is_zero() {
                let res = LiaSplitBound::Exact(q);
                proof {
                    assert forall|z: int|
                        (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                        lemma_pos_mul_eq_iff(s.view_int(), d.view_int(), q.view_int(), r.view_int(), z);
                    };
                }
                res
            } else {
                let res = LiaSplitBound::Guard(false);
                proof {
                    assert forall|z: int|
                        (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                        lemma_pos_mul_eq_iff(s.view_int(), d.view_int(), q.view_int(), r.view_int(), z);
                    };
                }
                res
            }
        }
        CmpOp::Ne => {
            let (q, r) = s.div_rem_euclid_pos(d);
            if r.is_zero() {
                let res = LiaSplitBound::Neq(q);
                proof {
                    assert forall|z: int|
                        (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                        lemma_pos_mul_eq_iff(s.view_int(), d.view_int(), q.view_int(), r.view_int(), z);
                    };
                }
                res
            } else {
                let res = LiaSplitBound::Guard(true);
                proof {
                    assert forall|z: int|
                        (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                        lemma_pos_mul_eq_iff(s.view_int(), d.view_int(), q.view_int(), r.view_int(), z);
                    };
                }
                res
            }
        }
        CmpOp::Le => {
            let u = floor_div_pos(s, d);
            let res = LiaSplitBound::Upper(u);
            proof {
                assert(d.view_int() * u.view_int() + d.view_int() == d.view_int() * (u.view_int() + 1)) by (nonlinear_arith);
                assert forall|z: int|
                    (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                    lemma_floor_div_pos_iff(
                        s.view_int(),
                        d.view_int(),
                        u.view_int(),
                        s.view_int() - d.view_int() * u.view_int(),
                        z,
                    );
                };
            }
            res
        }
        CmpOp::Lt => {
            let s_sub = s.sub(&one);
            let u = floor_div_pos(&s_sub, d);
            let res = LiaSplitBound::Upper(u);
            proof {
                assert(d.view_int() * u.view_int() + d.view_int() == d.view_int() * (u.view_int() + 1)) by (nonlinear_arith);
                assert forall|z: int|
                    (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                    lemma_floor_div_pos_iff(
                        s_sub.view_int(),
                        d.view_int(),
                        u.view_int(),
                        s_sub.view_int() - d.view_int() * u.view_int(),
                        z,
                    );
                };
            }
            res
        }
        CmpOp::Ge => {
            let l = ceil_div_pos(s, d);
            let res = LiaSplitBound::Lower(l);
            proof {
                assert(d.view_int() * (-l.view_int()) == -(d.view_int() * l.view_int())) by (nonlinear_arith);
                assert(d.view_int() * (l.view_int() - 1) + d.view_int() == d.view_int() * l.view_int()) by (nonlinear_arith);
                assert forall|z: int|
                    (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                    lemma_ceil_div_pos_iff(
                        s.view_int(),
                        d.view_int(),
                        -l.view_int(),
                        -s.view_int() + d.view_int() * l.view_int(),
                        z,
                    );
                };
            }
            res
        }
        CmpOp::Gt => {
            let s_add = s.add(&one);
            let l = ceil_div_pos(&s_add, d);
            let res = LiaSplitBound::Lower(l);
            proof {
                assert(d.view_int() * (-l.view_int()) == -(d.view_int() * l.view_int())) by (nonlinear_arith);
                assert(d.view_int() * (l.view_int() - 1) + d.view_int() == d.view_int() * l.view_int()) by (nonlinear_arith);
                assert forall|z: int|
                    (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, d.view_int() * z, s.view_int()) by {
                    lemma_ceil_div_pos_iff(
                        s_add.view_int(),
                        d.view_int(),
                        -l.view_int(),
                        -s_add.view_int() + d.view_int() * l.view_int(),
                        z,
                    );
                };
            }
            res
        }
    }
}

/// Tier-1 integer normalization solving `a * z op b` over `ℤ` (`CRV.liaSignSplit`, `CRV.liaSignSplit_sound`).
pub fn lia_sign_split_bound(a: &ExactInt, b: &ExactInt, op: CmpOp) -> (res: LiaSplitBound)
    ensures
        forall|z: int| (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, a.view_int() * z, b.view_int()),
{
    if a.is_zero() {
        let zero = ExactInt::zero();
        let ok = cmp_eval_int(op, &zero, b);
        let res = LiaSplitBound::Guard(ok);
        proof {
            assert forall|z: int|
                (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, a.view_int() * z, b.view_int()) by {
                assert(a.view_int() * z == 0) by (nonlinear_arith)
                    requires
                        a.view_int() == 0;
            };
        }
        res
    } else if a.is_positive() {
        lia_sign_split_pos(a, b, op)
    } else {
        let d = a.neg();
        let s = b.neg();
        let rev_op = match op {
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::Ne => CmpOp::Ne,
            CmpOp::Lt => CmpOp::Gt,
            CmpOp::Le => CmpOp::Ge,
            CmpOp::Gt => CmpOp::Lt,
            CmpOp::Ge => CmpOp::Le,
        };
        let res = lia_sign_split_pos(&d, &s, rev_op);
        proof {
            assert forall|z: int|
                (#[trigger] res.holds_int_spec(z)) <==> cmp_eval_int_spec(op, a.view_int() * z, b.view_int()) by {
                lemma_cmp_neg_flip(a.view_int(), b.view_int(), z, op);
            };
        }
        res
    }
}

/* -------------------------------------------------------------------------- */
/*  Tier 2: Discrete Integer 1D Helly (`liaHellyDecideWithProbe`)              */
/* -------------------------------------------------------------------------- */

pub open spec fn contains_int_elem(xs: Seq<ExactInt>, x: int) -> bool {
    exists|k: int| 0 <= k < xs.len() && (#[trigger] xs[k]).view_int() == x
}

pub open spec fn lia_helly_spec(
    guards: bool,
    lowers: Seq<ExactInt>,
    uppers: Seq<ExactInt>,
    excluded: Seq<ExactInt>,
) -> bool {
    guards && (exists|z: int|
        (forall|i: int| 0 <= i < lowers.len() ==> (#[trigger] lowers[i]).view_int() <= z)
            && (forall|j: int| 0 <= j < uppers.len() ==> z <= (#[trigger] uppers[j]).view_int())
            && !contains_int_elem(excluded, z))
}

pub open spec fn seq_max_int(xs: Seq<ExactInt>) -> int
    recommends
        xs.len() > 0,
    decreases xs.len(),
{
    if xs.len() <= 1 {
        xs[0].view_int()
    } else {
        let m = seq_max_int(xs.drop_last());
        let last = xs.last().view_int();
        if m >= last {
            m
        } else {
            last
        }
    }
}

pub open spec fn seq_min_int(xs: Seq<ExactInt>) -> int
    recommends
        xs.len() > 0,
    decreases xs.len(),
{
    if xs.len() <= 1 {
        xs[0].view_int()
    } else {
        let m = seq_min_int(xs.drop_last());
        let last = xs.last().view_int();
        if m <= last {
            m
        } else {
            last
        }
    }
}

pub proof fn lemma_seq_max_int_spec(xs: Seq<ExactInt>)
    requires
        xs.len() > 0,
    ensures
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).view_int() <= seq_max_int(xs),
        exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).view_int() == seq_max_int(xs),
    decreases xs.len(),
{
    if xs.len() == 1 {
        assert(xs[0].view_int() == seq_max_int(xs));
    } else {
        let p = xs.drop_last();
        lemma_seq_max_int_spec(p);
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]).view_int() <= seq_max_int(xs) by {
            if i < p.len() {
                assert(xs[i] == p[i]);
            }
        };
        let pm = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).view_int() == seq_max_int(p);
        if seq_max_int(p) >= xs.last().view_int() {
            assert(xs[pm] == p[pm]);
            assert(0 <= pm < xs.len() && xs[pm].view_int() == seq_max_int(xs));
        } else {
            assert(0 <= xs.len() - 1 < xs.len() && xs[xs.len() - 1].view_int() == seq_max_int(xs));
        }
    }
}

pub proof fn lemma_seq_min_int_spec(xs: Seq<ExactInt>)
    requires
        xs.len() > 0,
    ensures
        forall|i: int| 0 <= i < xs.len() ==> seq_min_int(xs) <= (#[trigger] xs[i]).view_int(),
        exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).view_int() == seq_min_int(xs),
    decreases xs.len(),
{
    if xs.len() == 1 {
        assert(xs[0].view_int() == seq_min_int(xs));
    } else {
        let p = xs.drop_last();
        lemma_seq_min_int_spec(p);
        assert forall|i: int| 0 <= i < xs.len() implies seq_min_int(xs) <= (#[trigger] xs[i]).view_int() by {
            if i < p.len() {
                assert(xs[i] == p[i]);
            }
        };
        let pm = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).view_int() == seq_min_int(p);
        if seq_min_int(p) <= xs.last().view_int() {
            assert(xs[pm] == p[pm]);
            assert(0 <= pm < xs.len() && xs[pm].view_int() == seq_min_int(xs));
        } else {
            assert(0 <= xs.len() - 1 < xs.len() && xs[xs.len() - 1].view_int() == seq_min_int(xs));
        }
    }
}

pub proof fn lemma_exists_above_all(bound: int, excl: Seq<ExactInt>)
    ensures
        exists|z: int| bound <= z && !contains_int_elem(excl, z),
{
    if excl.len() == 0 {
        assert(bound <= bound && !contains_int_elem(excl, bound));
    } else {
        lemma_seq_max_int_spec(excl);
        let m = seq_max_int(excl);
        let z = if bound > m { bound } else { m + 1 };
        assert(bound <= z);
        assert(!contains_int_elem(excl, z)) by {
            if contains_int_elem(excl, z) {
                let k = choose|k: int| 0 <= k < excl.len() && (#[trigger] excl[k]).view_int() == z;
                assert(excl[k].view_int() <= m);
            }
        };
    }
}

pub proof fn lemma_exists_below_all(bound: int, excl: Seq<ExactInt>)
    ensures
        exists|z: int| z <= bound && !contains_int_elem(excl, z),
{
    if excl.len() == 0 {
        assert(bound <= bound && !contains_int_elem(excl, bound));
    } else {
        lemma_seq_min_int_spec(excl);
        let m = seq_min_int(excl);
        let z = if bound < m { bound } else { m - 1 };
        assert(z <= bound);
        assert(!contains_int_elem(excl, z)) by {
            if contains_int_elem(excl, z) {
                let k = choose|k: int| 0 <= k < excl.len() && (#[trigger] excl[k]).view_int() == z;
                assert(m <= excl[k].view_int());
            }
        };
    }
}

pub proof fn lemma_seq_pigeonhole(s: Seq<int>, excl: Seq<ExactInt>)
    requires
        s.len() > excl.len(),
        forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] != s[j],
    ensures
        exists|k: int| 0 <= k < s.len() && !contains_int_elem(excl, s[k]),
    decreases excl.len(),
{
    if excl.len() == 0 {
        assert(0 < s.len());
        assert(!contains_int_elem(excl, s[0]));
    } else {
        let prefix = excl.drop_last();
        let last = excl.last().view_int();
        if exists|idx: int| 0 <= idx < s.len() && s[idx] == last {
            let idx = choose|idx: int| 0 <= idx < s.len() && s[idx] == last;
            let left = s.subrange(0, idx);
            let right = s.subrange(idx + 1, s.len() as int);
            let s2 = left + right;
            assert(s2.len() == s.len() - 1);
            assert forall|i: int, j: int| 0 <= i < j < s2.len() implies s2[i] != s2[j] by {
                let oi = if i < idx { i } else { i + 1 };
                let oj = if j < idx { j } else { j + 1 };
                assert(s2[i] == s[oi] && s2[j] == s[oj]);
                assert(0 <= oi < oj < s.len());
            };
            lemma_seq_pigeonhole(s2, prefix);
            let k2 = choose|k2: int| 0 <= k2 < s2.len() && !contains_int_elem(prefix, s2[k2]);
            let orig_k = if k2 < idx { k2 } else { k2 + 1 };
            assert(s[orig_k] == s2[k2]);
            assert(orig_k != idx);
            assert(s[orig_k] != last);
            assert(!contains_int_elem(excl, s[orig_k])) by {
                if contains_int_elem(excl, s[orig_k]) {
                    let e = choose|e: int|
                        0 <= e < excl.len() && (#[trigger] excl[e]).view_int() == s[orig_k];
                    if e < prefix.len() {
                        assert(prefix[e] == excl[e]);
                        assert(contains_int_elem(prefix, s2[k2]));
                    } else {
                        assert(e == excl.len() - 1);
                    }
                }
            };
        } else {
            lemma_seq_pigeonhole(s, prefix);
            let k = choose|k: int| 0 <= k < s.len() && !contains_int_elem(prefix, s[k]);
            assert(s[k] != last);
            assert(!contains_int_elem(excl, s[k])) by {
                if contains_int_elem(excl, s[k]) {
                    let e = choose|e: int|
                        0 <= e < excl.len() && (#[trigger] excl[e]).view_int() == s[k];
                    if e < prefix.len() {
                        assert(prefix[e] == excl[e]);
                        assert(contains_int_elem(prefix, s[k]));
                    }
                }
            };
        }
    }
}

pub proof fn lemma_int_interval_pigeonhole(l: int, u: int, excl: Seq<ExactInt>)
    requires
        l <= u,
        excl.len() <= u - l,
    ensures
        exists|z: int| l <= z && z <= u && !contains_int_elem(excl, z),
{
    let count: nat = (u - l + 1) as nat;
    let s = Seq::new(count, |i: int| l + i);
    lemma_seq_pigeonhole(s, excl);
    let k = choose|k: int| 0 <= k < s.len() && !contains_int_elem(excl, s[k]);
    assert(l <= s[k] <= u);
}

/// Natively verified Discrete Integer 1D Helly evaluator returning `(sat, probed_excluded)`.
/// Skips `excluded` in `O(1)` time (`probed_excluded == false`) whenever the interval is
/// unbounded, empty (`u < l`), or wider than `excluded.len()` (`CRV.liaHellyDecideWithProbe`).
pub fn lia_helly_decide_with_probe(
    guards: bool,
    lowers: &[ExactInt],
    uppers: &[ExactInt],
    excluded: &[ExactInt],
) -> (res: (bool, bool))
    ensures
        res.0 == lia_helly_spec(guards, lowers@, uppers@, excluded@),
        res.1 <==> (
            guards
            && lowers@.len() > 0
            && uppers@.len() > 0
            && seq_max_int(lowers@) <= seq_min_int(uppers@)
            && seq_min_int(uppers@) - seq_max_int(lowers@) < excluded@.len() as int
        ),
{
    if !guards {
        return (false, false);
    }
    if lowers.len() == 0 && uppers.len() == 0 {
        proof {
            lemma_exists_above_all(0, excluded@);
        }
        return (true, false);
    }
    if lowers.len() == 0 {
        let mut min_u = uppers[0].clone_int();
        let mut idx: usize = 1;
        while idx < uppers.len()
            invariant
                1 <= idx <= uppers@.len(),
                min_u.view_int() == seq_min_int(uppers@.subrange(0, idx as int)),
            decreases uppers@.len() - idx,
        {
            if uppers[idx].lt_int(&min_u) {
                min_u = uppers[idx].clone_int();
            }
            proof {
                let s1 = uppers@.subrange(0, (idx + 1) as int);
                let s0 = uppers@.subrange(0, idx as int);
                assert(s1.drop_last() =~= s0);
            }
            idx += 1;
        }
        proof {
            assert(uppers@.subrange(0, uppers@.len() as int) =~= uppers@);
            lemma_seq_min_int_spec(uppers@);
            lemma_exists_below_all(min_u.view_int(), excluded@);
            let z = choose|z: int| z <= min_u.view_int() && !contains_int_elem(excluded@, z);
            assert forall|j: int| 0 <= j < uppers@.len() implies z <= (#[trigger] uppers@[j]).view_int() by {};
        }
        return (true, false);
    }

    let mut max_l = lowers[0].clone_int();
    let mut li: usize = 1;
    while li < lowers.len()
        invariant
            1 <= li <= lowers@.len(),
            max_l.view_int() == seq_max_int(lowers@.subrange(0, li as int)),
        decreases lowers@.len() - li,
    {
        if max_l.lt_int(&lowers[li]) {
            max_l = lowers[li].clone_int();
        }
        proof {
            let s1 = lowers@.subrange(0, (li + 1) as int);
            let s0 = lowers@.subrange(0, li as int);
            assert(s1.drop_last() =~= s0);
        }
        li += 1;
    }
    proof {
        assert(lowers@.subrange(0, lowers@.len() as int) =~= lowers@);
        lemma_seq_max_int_spec(lowers@);
    }

    if uppers.len() == 0 {
        proof {
            lemma_exists_above_all(max_l.view_int(), excluded@);
            let z = choose|z: int| max_l.view_int() <= z && !contains_int_elem(excluded@, z);
            assert forall|i: int| 0 <= i < lowers@.len() implies (#[trigger] lowers@[i]).view_int() <= z by {};
        }
        return (true, false);
    }

    let mut min_u = uppers[0].clone_int();
    let mut ui: usize = 1;
    while ui < uppers.len()
        invariant
            1 <= ui <= uppers@.len(),
            min_u.view_int() == seq_min_int(uppers@.subrange(0, ui as int)),
        decreases uppers@.len() - ui,
    {
        if uppers[ui].lt_int(&min_u) {
            min_u = uppers[ui].clone_int();
        }
        proof {
            let s1 = uppers@.subrange(0, (ui + 1) as int);
            let s0 = uppers@.subrange(0, ui as int);
            assert(s1.drop_last() =~= s0);
        }
        ui += 1;
    }
    proof {
        assert(uppers@.subrange(0, uppers@.len() as int) =~= uppers@);
        lemma_seq_min_int_spec(uppers@);
    }

    if min_u.lt_int(&max_l) {
        proof {
            let im = choose|i: int| 0 <= i < lowers@.len() && (#[trigger] lowers@[i]).view_int() == max_l.view_int();
            let jm = choose|j: int| 0 <= j < uppers@.len() && (#[trigger] uppers@[j]).view_int() == min_u.view_int();
            if lia_helly_spec(guards, lowers@, uppers@, excluded@) {
                let z = choose|z: int|
                    (forall|i: int| 0 <= i < lowers@.len() ==> (#[trigger] lowers@[i]).view_int() <= z)
                        && (forall|j: int| 0 <= j < uppers@.len() ==> z <= (#[trigger] uppers@[j]).view_int())
                        && !contains_int_elem(excluded@, z);
                assert(lowers@[im].view_int() <= z && z <= uppers@[jm].view_int());
            }
        }
        return (false, false);
    }

    let width = min_u.sub(&max_l);
    let excl_len = ExactInt::from_usize(excluded.len());
    if excl_len.le_int(&width) {
        proof {
            lemma_int_interval_pigeonhole(max_l.view_int(), min_u.view_int(), excluded@);
            let z = choose|z: int|
                max_l.view_int() <= z && z <= min_u.view_int() && !contains_int_elem(excluded@, z);
            assert forall|i: int| 0 <= i < lowers@.len() implies (#[trigger] lowers@[i]).view_int() <= z by {};
            assert forall|j: int| 0 <= j < uppers@.len() implies z <= (#[trigger] uppers@[j]).view_int() by {};
        }
        return (true, false);
    }

    let span = match width.try_to_usize() {
        Some(v) => v,
        None => return (true, false),
    };
    proof {
        assert(span < excluded@.len());
    }
    let count: usize = span + 1;

    let mut k: usize = 0;
    while k < count
        invariant
            guards,
            0 <= k <= count,
            count == span + 1,
            lowers@.len() > 0,
            uppers@.len() > 0,
            max_l.view_int() <= min_u.view_int(),
            (excluded@.len() as int) > min_u.view_int() - max_l.view_int(),
            width.view_int() == min_u.view_int() - max_l.view_int(),
            width.view_int() == span as int,
            max_l.view_int() == seq_max_int(lowers@),
            min_u.view_int() == seq_min_int(uppers@),
            forall|i: int| 0 <= i < lowers@.len() ==> (#[trigger] lowers@[i]).view_int() <= max_l.view_int(),
            forall|j: int| 0 <= j < uppers@.len() ==> min_u.view_int() <= (#[trigger] uppers@[j]).view_int(),
            forall|z: int| max_l.view_int() <= z && z < max_l.view_int() + k ==> #[trigger] contains_int_elem(excluded@, z),
        decreases count - k,
    {
        let off = ExactInt::from_usize(k);
        let cand = max_l.add(&off);
        let mut hit = false;
        let mut ei: usize = 0;
        while ei < excluded.len()
            invariant_except_break
                !hit,
                0 <= ei <= excluded@.len(),
                cand.view_int() == max_l.view_int() + k as int,
                forall|m: int| 0 <= m < ei ==> (#[trigger] excluded@[m]).view_int() != cand.view_int(),
            ensures
                hit <==> contains_int_elem(excluded@, cand.view_int()),
            decreases excluded@.len() - ei,
        {
            if excluded[ei].eq_int(&cand) {
                hit = true;
                break;
            }
            ei += 1;
        }
        if !hit {
            proof {
                assert(!contains_int_elem(excluded@, cand.view_int()));
                assert(max_l.view_int() <= cand.view_int() && cand.view_int() <= min_u.view_int());
                assert forall|i: int| 0 <= i < lowers@.len() implies (#[trigger] lowers@[i]).view_int() <= cand.view_int() by {};
                assert forall|j: int| 0 <= j < uppers@.len() implies cand.view_int() <= (#[trigger] uppers@[j]).view_int() by {};
                assert(lia_helly_spec(guards, lowers@, uppers@, excluded@));
            }
            return (true, true);
        }
        k += 1;
    }

    proof {
        if lia_helly_spec(guards, lowers@, uppers@, excluded@) {
            let im = choose|i: int| 0 <= i < lowers@.len() && (#[trigger] lowers@[i]).view_int() == max_l.view_int();
            let jm = choose|j: int| 0 <= j < uppers@.len() && (#[trigger] uppers@[j]).view_int() == min_u.view_int();
            let z = choose|z: int|
                (forall|i: int| 0 <= i < lowers@.len() ==> (#[trigger] lowers@[i]).view_int() <= z)
                    && (forall|j: int| 0 <= j < uppers@.len() ==> z <= (#[trigger] uppers@[j]).view_int())
                    && !contains_int_elem(excluded@, z);
            assert(lowers@[im].view_int() <= z);
            assert(z <= uppers@[jm].view_int());
            assert(max_l.view_int() <= z && z < max_l.view_int() + count as int);
            assert(contains_int_elem(excluded@, z));
        }
    }
    (false, true)
}

pub fn lia_helly_decide(
    guards: bool,
    lowers: &[ExactInt],
    uppers: &[ExactInt],
    excluded: &[ExactInt],
) -> (res: bool)
    ensures
        res == lia_helly_spec(guards, lowers@, uppers@, excluded@),
{
    lia_helly_decide_with_probe(guards, lowers, uppers, excluded).0
}

/* -------------------------------------------------------------------------- */
/*  Tier 3: Tight Libkin §1.6.6 Cut-Neighborhood Sampling (`buildLiaSamples`)  */
/* -------------------------------------------------------------------------- */

pub open spec fn strictly_increasing_int_spec(xs: Seq<ExactInt>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < xs.len() ==> (#[trigger] xs[i]).view_int() < (#[trigger] xs[j]).view_int()
}

spec fn int_cut_key(cuts: Seq<ExactInt>, index: usize) -> int {
    cuts[index as int].view_int()
}

spec fn int_indices_sorted(cuts: Seq<ExactInt>, order: Seq<usize>, lo: int, hi: int) -> bool {
    forall|i: int, j: int| lo <= i < j < hi ==>
        int_cut_key(cuts, #[trigger] order[i]) <= int_cut_key(cuts, #[trigger] order[j])
}

spec fn int_index_in(order: Seq<usize>, lo: int, hi: int, index: usize) -> bool {
    exists|i: int| lo <= i < hi && (#[trigger] order[i]) == index
}

spec fn int_indices_in_range(order: Seq<usize>, lo: int, hi: int) -> bool {
    forall|i: int| lo <= i < hi ==> lo <= (#[trigger] order[i]) < hi
}

spec fn int_indices_cover(order: Seq<usize>, lo: int, hi: int) -> bool {
    forall|k: usize| lo <= k < hi ==> #[trigger] int_index_in(order, lo, hi, k)
}

spec fn int_indices_unchanged(before: Seq<usize>, after: Seq<usize>, lo: int, hi: int) -> bool {
    before.len() == after.len() && forall|i: int|
        0 <= i < after.len() && (i < lo || i >= hi) ==> (#[trigger] after[i]) == before[i]
}

/// Merge adjacent sorted runs of original input indices, keeping left ties first.
fn merge_int_indices(
    cuts: &[ExactInt], order: &[usize], scratch: &mut Vec<usize>,
    lo: usize, mid: usize, hi: usize,
)
    requires
        lo <= mid <= hi <= cuts@.len(),
        order@.len() == cuts@.len(),
        old(scratch)@.len() == cuts@.len(),
        int_indices_in_range(order@, lo as int, mid as int),
        int_indices_in_range(order@, mid as int, hi as int),
        int_indices_cover(order@, lo as int, mid as int),
        int_indices_cover(order@, mid as int, hi as int),
        int_indices_sorted(cuts@, order@, lo as int, mid as int),
        int_indices_sorted(cuts@, order@, mid as int, hi as int),
    ensures
        final(scratch)@.len() == cuts@.len(),
        int_indices_in_range(final(scratch)@, lo as int, hi as int),
        int_indices_cover(final(scratch)@, lo as int, hi as int),
        int_indices_sorted(cuts@, final(scratch)@, lo as int, hi as int),
{
    let mut left = lo;
    let mut right = mid;
    let mut dest = lo;
    while dest < hi
        invariant
            lo <= left <= mid <= right <= hi <= cuts@.len(),
            lo <= dest <= hi,
            dest as int == left as int + right as int - mid as int,
            order@.len() == cuts@.len(),
            scratch@.len() == cuts@.len(),
            int_indices_in_range(order@, lo as int, mid as int),
            int_indices_in_range(order@, mid as int, hi as int),
            int_indices_cover(order@, lo as int, mid as int),
            int_indices_cover(order@, mid as int, hi as int),
            int_indices_sorted(cuts@, order@, lo as int, mid as int),
            int_indices_sorted(cuts@, order@, mid as int, hi as int),
            int_indices_sorted(cuts@, scratch@, lo as int, dest as int),
            forall|i: int| lo <= i < dest ==> lo <= (#[trigger] scratch@[i]) < hi,
            forall|i: int| (lo <= i < left || mid <= i < right) ==>
                #[trigger] int_index_in(scratch@, lo as int, dest as int, order@[i]),
            forall|i: int, j: int| lo <= i < dest
                && (left <= j < mid || right <= j < hi) ==>
                int_cut_key(cuts@, #[trigger] scratch@[i]) <= int_cut_key(cuts@, #[trigger] order@[j]),
        decreases hi - dest,
    {
        let ghost before = scratch@;
        let ghost previous_left = left as int;
        let ghost previous_right = right as int;
        let from_left = left < mid && (right == hi || cuts[order[left]].le_int(&cuts[order[right]]));
        let source = if from_left { left } else { right };
        let next = order[source];
        if from_left {
            left += 1;
        } else {
            right += 1;
        }
        scratch[dest] = next;
        proof {
            assert forall|i: int, j: int| lo <= i < j < dest as int + 1 implies
                int_cut_key(cuts@, #[trigger] scratch@[i]) <= int_cut_key(cuts@, #[trigger] scratch@[j]) by {
                if j == dest {
                    assert(scratch@[j] == order@[source as int]);
                    assert(before[i] == scratch@[i]);
                    assert(previous_left <= source < mid || previous_right <= source < hi);
                } else {
                    assert(before[i] == scratch@[i]);
                    assert(before[j] == scratch@[j]);
                }
            };
            assert forall|i: int| (lo <= i < left || mid <= i < right) implies
                #[trigger] int_index_in(scratch@, lo as int, dest as int + 1, order@[i]) by {
                let position = if i == source {
                    dest as int
                } else {
                    assert(int_index_in(before, lo as int, dest as int, order@[i]));
                    choose|p: int| lo <= p < dest && (#[trigger] before[p]) == order@[i]
                };
                assert(scratch@[position] == order@[i]);
            };
            assert forall|i: int, j: int| lo <= i < dest as int + 1
                && (left <= j < mid || right <= j < hi) implies
                int_cut_key(cuts@, #[trigger] scratch@[i]) <= int_cut_key(cuts@, #[trigger] order@[j]) by {
                if i < dest {
                    assert(scratch@[i] == before[i]);
                } else if from_left {
                    if j < mid {
                        assert(int_cut_key(cuts@, order@[source as int]) <= int_cut_key(cuts@, order@[j]));
                    } else {
                        assert(previous_right < hi);
                        assert(int_cut_key(cuts@, order@[source as int]) <= int_cut_key(cuts@, order@[previous_right]));
                        if j > previous_right {
                            assert(int_cut_key(cuts@, order@[previous_right]) <= int_cut_key(cuts@, order@[j]));
                        }
                    }
                } else {
                    if j >= mid {
                        assert(int_cut_key(cuts@, order@[source as int]) <= int_cut_key(cuts@, order@[j]));
                    } else {
                        assert(previous_left < mid);
                        assert(int_cut_key(cuts@, order@[source as int]) < int_cut_key(cuts@, order@[previous_left]));
                        if j > previous_left {
                            assert(int_cut_key(cuts@, order@[previous_left]) <= int_cut_key(cuts@, order@[j]));
                        }
                    }
                }
            };
        }
        dest += 1;
    }
    proof {
        assert(left == mid && right == hi);
        assert forall|k: usize| lo <= k < hi implies
            #[trigger] int_index_in(scratch@, lo as int, hi as int, k) by {
            let from = if k < mid {
                assert(int_index_in(order@, lo as int, mid as int, k));
                choose|i: int| lo <= i < mid && (#[trigger] order@[i]) == k
            } else {
                assert(int_index_in(order@, mid as int, hi as int, k));
                choose|i: int| mid <= i < hi && (#[trigger] order@[i]) == k
            };
            assert(int_index_in(scratch@, lo as int, hi as int, order@[from]));
        };
    }
}

fn sort_int_indices(
    cuts: &[ExactInt], order: &mut Vec<usize>, scratch: &mut Vec<usize>, lo: usize, hi: usize,
)
    requires
        lo <= hi <= cuts@.len(),
        old(order)@.len() == cuts@.len(),
        old(scratch)@.len() == cuts@.len(),
    ensures
        final(scratch)@.len() == cuts@.len(),
        int_indices_unchanged(old(order)@, final(order)@, lo as int, hi as int),
        int_indices_in_range(final(order)@, lo as int, hi as int),
        int_indices_cover(final(order)@, lo as int, hi as int),
        int_indices_sorted(cuts@, final(order)@, lo as int, hi as int),
    decreases hi - lo,
{
    if hi == lo {
        return;
    }
    if hi - lo == 1 {
        order[lo] = lo;
        proof {
            assert(int_index_in(order@, lo as int, hi as int, lo));
        }
        return;
    }
    let mid = lo + (hi - lo) / 2;
    let ghost initial = order@;
    sort_int_indices(cuts, order, scratch, lo, mid);
    let ghost left_sorted = order@;
    sort_int_indices(cuts, order, scratch, mid, hi);
    proof {
        assert forall|i: int, j: int| lo <= i < j < mid implies
            int_cut_key(cuts@, #[trigger] order@[i]) <= int_cut_key(cuts@, #[trigger] order@[j]) by {
            assert(order@[i] == left_sorted[i]);
            assert(order@[j] == left_sorted[j]);
        };
        assert forall|k: usize| lo <= k < mid implies
            #[trigger] int_index_in(order@, lo as int, mid as int, k) by {
            assert(int_index_in(left_sorted, lo as int, mid as int, k));
            let i = choose|i: int| lo <= i < mid && (#[trigger] left_sorted[i]) == k;
            assert(order@[i] == left_sorted[i]);
        };
    }
    // Already ordered adjacent runs need no copy. Keep the left run first on ties.
    let left_last = order[mid - 1];
    let right_first = order[mid];
    if cuts[left_last].le_int(&cuts[right_first]) {
        proof {
            assert forall|i: int, j: int| lo <= i < j < hi implies
                int_cut_key(cuts@, #[trigger] order@[i]) <= int_cut_key(cuts@, #[trigger] order@[j]) by {
                if i < mid <= j {
                    if i < mid as int - 1 {
                        assert(int_cut_key(cuts@, order@[i]) <= int_cut_key(cuts@, left_last));
                    }
                    if mid < j {
                        assert(int_cut_key(cuts@, right_first) <= int_cut_key(cuts@, order@[j]));
                    }
                }
            };
            assert forall|k: usize| lo <= k < hi implies
                #[trigger] int_index_in(order@, lo as int, hi as int, k) by {
                let position = if k < mid {
                    assert(int_index_in(order@, lo as int, mid as int, k));
                    choose|i: int| lo <= i < mid && (#[trigger] order@[i]) == k
                } else {
                    assert(int_index_in(order@, mid as int, hi as int, k));
                    choose|i: int| mid <= i < hi && (#[trigger] order@[i]) == k
                };
                assert(order@[position] == k);
            };
        }
        return;
    }
    merge_int_indices(cuts, order.as_slice(), scratch, lo, mid, hi);
    let mut i = lo;
    while i < hi
        invariant
            lo <= i <= hi <= order@.len(),
            hi <= scratch@.len() == cuts@.len(),
            int_indices_unchanged(initial, order@, lo as int, hi as int),
            forall|j: int| lo <= j < i ==> (#[trigger] order@[j]) == scratch@[j],
        decreases hi - i,
    {
        order[i] = scratch[i];
        i += 1;
    }
    proof {
        assert forall|i: int, j: int| lo <= i < j < hi implies
            int_cut_key(cuts@, #[trigger] order@[i]) <= int_cut_key(cuts@, #[trigger] order@[j]) by {
            assert(order@[i] == scratch@[i]);
            assert(order@[j] == scratch@[j]);
        };
        assert forall|k: usize| lo <= k < hi implies
            #[trigger] int_index_in(order@, lo as int, hi as int, k) by {
            assert(int_index_in(scratch@, lo as int, hi as int, k));
            let i = choose|i: int| lo <= i < hi && (#[trigger] scratch@[i]) == k;
            assert(order@[i] == scratch@[i]);
        };
    }
}

/// A strictly descending run can be reversed without changing the order of ties.
fn descending_int_indices(cuts: &[ExactInt]) -> (result: Option<Vec<usize>>)
    requires
        cuts@.len() >= 2,
    ensures
        match result {
            Some(order) =>
                order@.len() == cuts@.len()
                    && int_indices_sorted(cuts@, order@, 0, cuts@.len() as int)
                    && int_indices_in_range(order@, 0, cuts@.len() as int)
                    && int_indices_cover(order@, 0, cuts@.len() as int),
            None => true,
        },
{
    let len = cuts.len();
    if !cuts[1].lt_int(&cuts[0]) {
        return None;
    }
    let mut i = 2;
    while i < len
        invariant
            2 <= i <= len == cuts@.len(),
            forall|a: int, b: int| 0 <= a < b < i ==>
                (#[trigger] cuts@[b]).view_int() < (#[trigger] cuts@[a]).view_int(),
        decreases len - i,
    {
        if !cuts[i].lt_int(&cuts[i - 1]) {
            return None;
        }
        proof {
            assert forall|a: int, b: int| 0 <= a < b < i as int + 1 implies
                (#[trigger] cuts@[b]).view_int() < (#[trigger] cuts@[a]).view_int() by {
                if b == i && a < i as int - 1 {
                    assert(cuts@[i as int - 1].view_int() < cuts@[a].view_int());
                }
            };
        }
        i += 1;
    }

    let mut order = Vec::with_capacity(len);
    while i > 0
        invariant
            i <= len == cuts@.len(),
            order@.len() == len - i,
            forall|a: int| 0 <= a < order@.len() ==>
                (#[trigger] order@[a]) == len as int - 1 - a,
        decreases i,
    {
        i -= 1;
        order.push(i);
    }
    proof {
        assert forall|a: int, b: int| 0 <= a < b < len implies
            int_cut_key(cuts@, #[trigger] order@[a]) <= int_cut_key(cuts@, #[trigger] order@[b]) by {
            assert(0 <= order@[b] < order@[a] < len);
        };
        assert forall|k: usize| 0 <= k < len implies
            #[trigger] int_index_in(order@, 0, len as int, k) by {
            let at = len as int - 1 - k as int;
            assert(order@[at] == k);
        };
    }
    Some(order)
}

fn sort_and_dedup_ints(cuts: &[ExactInt]) -> (res: Vec<ExactInt>)
    ensures
        res@.len() <= cuts@.len(),
        strictly_increasing_int_spec(res@),
        forall|i: int| 0 <= i < cuts@.len() ==> contains_int_elem(res@, (#[trigger] cuts@[i]).view_int()),
        forall|i: int| 0 <= i < res@.len() ==> contains_int_elem(cuts@, (#[trigger] res@[i]).view_int()),
{
    let len = cuts.len();
    let mut out = Vec::new();
    if len == 0 {
        return out;
    }
    if len == 1 {
        out.push(cuts[0].clone_int());
        proof {
            assert(out@[0] == cuts@[0]);
            assert(contains_int_elem(out@, cuts@[0].view_int()));
            assert(contains_int_elem(cuts@, out@[0].view_int()));
        }
        return out;
    }

    // Each merge moves only indices. Clone only the retained representatives.
    let order = if let Some(reversed) = descending_int_indices(cuts) {
        reversed
    } else {
        let mut order = vec![0usize; len];
        let mut scratch = vec![0usize; len];
        sort_int_indices(cuts, &mut order, &mut scratch, 0, len);
        order
    };
    let mut pos = 0;
    while pos < len
        invariant
            0 <= pos <= len == cuts@.len() == order@.len(),
            out@.len() <= pos,
            pos == 0 <==> out@.len() == 0,
            strictly_increasing_int_spec(out@),
            int_indices_sorted(cuts@, order@, 0, len as int),
            int_indices_in_range(order@, 0, len as int),
            int_indices_cover(order@, 0, len as int),
            pos > 0 ==> out@.last().view_int() == int_cut_key(cuts@, order@[pos as int - 1]),
            forall|i: int| 0 <= i < pos ==> contains_int_elem(out@, int_cut_key(cuts@, #[trigger] order@[i])),
            forall|i: int| 0 <= i < out@.len() ==>
                exists|j: int| 0 <= j < cuts@.len() && (#[trigger] cuts@[j]) == (#[trigger] out@[i]),
        decreases len - pos,
    {
        let index = order[pos];
        let value = &cuts[index];
        let ghost previous = out@;
        let append = match out.last() {
            Some(last) => !last.eq_int(value),
            None => true,
        };
        if append {
            out.push(value.clone_int());
            proof {
                assert forall|i: int, j: int| 0 <= i < j < out@.len() implies
                    (#[trigger] out@[i]).view_int() < (#[trigger] out@[j]).view_int() by {
                    if j == previous.len() && i < previous.len() - 1 {
                        assert(previous[i].view_int() < previous.last().view_int());
                    }
                };
                assert forall|i: int| 0 <= i < pos implies
                    contains_int_elem(out@, int_cut_key(cuts@, #[trigger] order@[i])) by {
                    let k = choose|k: int| 0 <= k < previous.len()
                        && (#[trigger] previous[k]).view_int() == int_cut_key(cuts@, order@[i]);
                    assert(out@[k] == previous[k]);
                };
                assert forall|i: int| 0 <= i < out@.len() implies
                    exists|j: int| 0 <= j < cuts@.len() && (#[trigger] cuts@[j]) == (#[trigger] out@[i]) by {
                    if i < previous.len() {
                        assert(out@[i] == previous[i]);
                    } else {
                        assert(out@[i] == cuts@[index as int]);
                    }
                };
            }
        }
        proof {
            assert(out@.len() > 0);
            assert(out@.last().view_int() == int_cut_key(cuts@, order@[pos as int]));
            assert(contains_int_elem(out@, int_cut_key(cuts@, order@[pos as int])));
        }
        pos += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < cuts@.len() implies contains_int_elem(out@, (#[trigger] cuts@[i]).view_int()) by {
            assert(int_index_in(order@, 0, len as int, i as usize));
            let p = choose|p: int| 0 <= p < len && (#[trigger] order@[p]) == i as usize;
            assert(contains_int_elem(out@, int_cut_key(cuts@, order@[p])));
        };
        assert forall|i: int| 0 <= i < out@.len() implies contains_int_elem(cuts@, (#[trigger] out@[i]).view_int()) by {
            let j = choose|j: int| 0 <= j < cuts@.len() && (#[trigger] cuts@[j]) == (#[trigger] out@[i]);
            assert(cuts@[j].view_int() == out@[i].view_int());
        };
    }
    out
}

/// Natively verified one-pass tight `philly.pdf` §1.6.6 integer sample generator (`CRV.buildLiaSamples`).
/// Emits `[0, period)` when `cuts` is empty; otherwise `[b₀ - period, b₀ - 1]` followed
/// by contiguous truncated blocks `[b_i, min(b_i + period, b_{i+1} - 1)]`. Zero pairwise midpoints.
pub fn build_lia_sample_points(cuts: &[ExactInt], period: usize) -> (samples: Vec<ExactInt>)
    requires
        period >= 1,
        (cuts@.len() + 1) * (period as int + 1) <= usize::MAX as int,
    ensures
        samples@.len() > 0,
        samples@.len() <= cuts@.len() * (period as int + 1) + period as int,
        strictly_increasing_int_spec(samples@),
        forall|i: int| 0 <= i < cuts@.len() ==> contains_int_elem(samples@, (#[trigger] cuts@[i]).view_int()),
{
    let dedup = sort_and_dedup_ints(cuts);
    if dedup.len() == 0 {
        proof {
            if cuts@.len() > 0 {
                assert(contains_int_elem(dedup@, cuts@[0].view_int()));
            }
        }
        let mut samples: Vec<ExactInt> = Vec::new();
        let mut k: usize = 0;
        while k < period
            invariant
                0 <= k <= period,
                period >= 1,
                samples@.len() == k as int,
                strictly_increasing_int_spec(samples@),
                forall|p: int| 0 <= p < samples@.len() ==> (#[trigger] samples@[p]).view_int() == p,
            decreases period - k,
        {
            samples.push(ExactInt::from_usize(k));
            k += 1;
        }
        return samples;
    }

    let mut samples: Vec<ExactInt> = Vec::new();
    let mut tk: usize = 0;
    while tk < period
        invariant
            0 <= tk <= period,
            period >= 1,
            dedup@.len() > 0,
            strictly_increasing_int_spec(dedup@),
            samples@.len() == tk as int,
            strictly_increasing_int_spec(samples@),
            tk > 0 ==> samples@[samples@.len() - 1].view_int() == dedup@[0].view_int() - (period as int) + (tk as int) - 1,
            tk > 0 ==> samples@[samples@.len() - 1].view_int() < dedup@[0].view_int(),
        decreases period - tk,
    {
        let off = ExactInt::from_usize(period - tk);
        let pt = dedup[0].sub(&off);
        samples.push(pt);
        tk += 1;
    }

    proof {
        assert((period as int + 1) <= (cuts@.len() + 1) * (period as int + 1)) by (nonlinear_arith)
            requires
                cuts@.len() >= 0,
                period >= 1;
    }
    let period_plus_one = ExactInt::from_usize(period + 1);
    let mut i: usize = 0;
    while i < dedup.len()
        invariant
            0 <= i <= dedup@.len(),
            dedup@.len() > 0,
            dedup@.len() <= cuts@.len(),
            period >= 1,
            period as int + 1 <= usize::MAX as int,
            (cuts@.len() + 1) * (period as int + 1) <= usize::MAX as int,
            period_plus_one.view_int() == period as int + 1,
            strictly_increasing_int_spec(dedup@),
            samples@.len() >= period as int,
            samples@.len() <= (i as int) * (period as int + 1) + (period as int),
            strictly_increasing_int_spec(samples@),
            i < dedup@.len() ==> samples@[samples@.len() - 1].view_int() < dedup@[i as int].view_int(),
            forall|m: int| 0 <= m < i ==> contains_int_elem(samples@, (#[trigger] dedup@[m]).view_int()),
        decreases dedup@.len() - i,
    {
        let cnt: usize = if i + 1 < dedup.len() {
            let gap = dedup[i + 1].sub(&dedup[i]);
            if gap.lt_int(&period_plus_one) {
                match gap.try_to_usize() {
                    Some(v) => v,
                    None => period + 1,
                }
            } else {
                period + 1
            }
        } else {
            period + 1
        };
        proof {
            assert(1 <= cnt && cnt <= period + 1);
            if i + 1 < dedup@.len() {
                assert(cnt as int <= dedup@[(i + 1) as int].view_int() - dedup@[i as int].view_int());
            }
        }

        let mut k: usize = 0;
        while k < cnt
            invariant
                0 <= i < dedup@.len(),
                0 <= k <= cnt,
                1 <= cnt <= period + 1,
                i + 1 < dedup@.len() ==> cnt as int <= dedup@[(i + 1) as int].view_int() - dedup@[i as int].view_int(),
                period >= 1,
                period as int + 1 <= usize::MAX as int,
                dedup@.len() <= cuts@.len(),
                (cuts@.len() + 1) * (period as int + 1) <= usize::MAX as int,
                strictly_increasing_int_spec(dedup@),
                samples@.len() <= (i as int) * (period as int + 1) + (period as int) + (k as int),
                samples@.len() >= period as int,
                strictly_increasing_int_spec(samples@),
                k == 0 ==> samples@[samples@.len() - 1].view_int() < dedup@[i as int].view_int(),
                k > 0 ==> samples@[samples@.len() - 1].view_int() == dedup@[i as int].view_int() + (k as int) - 1,
                k > 0 ==> contains_int_elem(samples@, dedup@[i as int].view_int()),
                forall|m: int| 0 <= m < i ==> contains_int_elem(samples@, (#[trigger] dedup@[m]).view_int()),
            decreases cnt - k,
        {
            let ghost pre_samples = samples@;
            let ghost pre_len: int = samples@.len() as int;
            let ghost cur_val = dedup@[i as int].view_int();
            let off = ExactInt::from_usize(k);
            let pt = dedup[i].add(&off);
            samples.push(pt);
            proof {
                if k == 0 {
                    assert(samples@[pre_len].view_int() == cur_val);
                } else {
                    assert(contains_int_elem(pre_samples, cur_val));
                    let w = choose|w: int| 0 <= w < pre_len && (#[trigger] pre_samples[w]).view_int() == cur_val;
                    assert(samples@[w] == pre_samples[w]);
                }
                assert forall|m: int| 0 <= m < i
                    implies contains_int_elem(samples@, (#[trigger] dedup@[m]).view_int()) by {
                    assert(contains_int_elem(pre_samples, dedup@[m].view_int()));
                    let w = choose|w: int|
                        0 <= w < pre_len && (#[trigger] pre_samples[w]).view_int() == dedup@[m].view_int();
                    assert(samples@[w] == pre_samples[w]);
                };
            }
            k += 1;
        }
        proof {
            assert(samples@.len() <= ((i + 1) as int) * (period as int + 1) + (period as int)) by (nonlinear_arith)
                requires
                    samples@.len() <= (i as int) * (period as int + 1) + (period as int) + (cnt as int),
                    cnt as int <= period as int + 1;
        }
        i += 1;
    }

    proof {
        assert(samples@.len() <= cuts@.len() * (period as int + 1) + (period as int)) by (nonlinear_arith)
            requires
                samples@.len() <= dedup@.len() * (period as int + 1) + (period as int),
                dedup@.len() <= cuts@.len(),
                period >= 1;
        assert forall|c_idx: int| 0 <= c_idx < cuts@.len()
            implies contains_int_elem(samples@, (#[trigger] cuts@[c_idx]).view_int()) by {
            assert(contains_int_elem(dedup@, cuts@[c_idx].view_int()));
            let m = choose|m: int|
                0 <= m < dedup@.len() && (#[trigger] dedup@[m]).view_int() == cuts@[c_idx].view_int();
            assert(contains_int_elem(samples@, dedup@[m].view_int()));
        };
    }
    samples
}

} // verus!

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearIntAtom1D {
    pub a: ExactInt,
    pub b: ExactInt,
    pub op: CmpOp,
}

impl LinearIntAtom1D {
    pub fn eval_int(&self, z: &ExactInt) -> bool {
        let lhs = self.a.mul(z);
        cmp_eval_int(self.op, &lhs, &self.b)
    }

    pub fn cut(&self) -> Option<ExactInt> {
        match lia_sign_split_bound(&self.a, &self.b, self.op) {
            LiaSplitBound::Guard(_) => None,
            LiaSplitBound::Lower(c)
            | LiaSplitBound::Upper(c)
            | LiaSplitBound::Exact(c)
            | LiaSplitBound::Neq(c) => Some(c),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CongrIntAtom1D {
    pub a: ExactInt,
    pub b: ExactInt,
    pub modulus: usize,
    pub rem: ExactInt,
}

impl CongrIntAtom1D {
    pub fn new(a: ExactInt, b: ExactInt, modulus: usize, rem: ExactInt) -> Result<Self, &'static str> {
        if modulus == 0 {
            return Err("congruence modulus must be positive");
        }
        Ok(Self { a, b, modulus, rem })
    }

    pub fn eval_int(&self, z: &ExactInt) -> bool {
        if self.modulus == 0 {
            return false;
        }
        let lhs = self.a.mul(z).add(&self.b);
        let m = ExactInt::from_usize(self.modulus);
        let (_, r1) = lhs.div_rem_euclid_pos(&m);
        let (_, r2) = self.rem.div_rem_euclid_pos(&m);
        r1.eq_int(&r2)
    }

    /// Exact reduced period `m / gcd(|a|, m)` (`CongrIntAtom1D.reducedPeriod`).
    pub fn reduced_period(&self) -> usize {
        if self.modulus == 0 {
            return 0;
        }
        if self.a.is_zero() {
            1
        } else {
            let m = ExactInt::from_usize(self.modulus);
            let (_, rem_a) = self.a.div_rem_euclid_pos(&m);
            let a_mod = rem_a.try_to_usize().unwrap_or(0);
            if a_mod == 0 {
                1
            } else {
                let g = crate::int_num::gcd_usize(a_mod, self.modulus);
                self.modulus / g
            }
        }
    }
}

pub enum BoolLIA {
    Cmp(LinearIntAtom1D),
    Congr(CongrIntAtom1D),
    Guard(bool),
    Neg(Box<BoolLIA>),
    Conj(Box<BoolLIA>, Box<BoolLIA>),
    Disj(Box<BoolLIA>, Box<BoolLIA>),
}

impl_iter_ast! {
    ty: BoolLIA,
    eq: true,
    dummy: BoolLIA::Guard(false),
    leaves_tuple: [Cmp, Congr, Guard],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiaRqcTierUsed {
    Helly { probed_excl: bool },
    CutSample { sample_count: usize, period: usize },
}

impl BoolLIA {
    pub fn eval_int(&self, z: &ExactInt) -> bool {
        enum Op<'a> {
            Enter(&'a BoolLIA),
            ExitNeg,
            AfterConjLeft(&'a BoolLIA),
            AfterDisjLeft(&'a BoolLIA),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    BoolLIA::Cmp(a) => vals.push(a.eval_int(z)),
                    BoolLIA::Congr(c) => vals.push(c.eval_int(z)),
                    BoolLIA::Guard(b) => vals.push(*b),
                    BoolLIA::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    BoolLIA::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    BoolLIA::Disj(p, q) => {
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

    pub fn cuts_of(&self) -> Vec<ExactInt> {
        let mut out = Vec::new();
        self.collect_cuts(&mut out);
        sort_and_dedup_ints(&out)
    }

    fn collect_cuts(&self, out: &mut Vec<ExactInt>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolLIA::Cmp(a) => {
                    if let Some(c) = a.cut() {
                        out.push(c);
                    }
                }
                BoolLIA::Congr(_) | BoolLIA::Guard(_) => {}
                BoolLIA::Neg(p) => stack.push(p),
                BoolLIA::Conj(p, q) | BoolLIA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    pub fn all_moduli_positive(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolLIA::Cmp(_) | BoolLIA::Guard(_) => {}
                BoolLIA::Congr(c) => {
                    if c.modulus == 0 {
                        return false;
                    }
                }
                BoolLIA::Neg(p) => stack.push(p),
                BoolLIA::Conj(p, q) | BoolLIA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    pub fn is_z_free(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolLIA::Guard(_) => {}
                BoolLIA::Cmp(a) => {
                    if !a.a.is_zero() {
                        return false;
                    }
                }
                BoolLIA::Congr(c) => {
                    if !c.a.is_zero() {
                        return false;
                    }
                }
                BoolLIA::Neg(p) => stack.push(p),
                BoolLIA::Conj(p, q) | BoolLIA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    pub fn period_of(&self) -> Option<usize> {
        self.period_of_checked(true)
    }

    fn period_of_positive(&self) -> Option<usize> {
        self.period_of_checked(false)
    }

    fn period_of_checked(&self, check_pos: bool) -> Option<usize> {
        let mut acc = 1usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                BoolLIA::Cmp(_) | BoolLIA::Guard(_) => {}
                BoolLIA::Congr(c) => {
                    if check_pos && c.modulus == 0 {
                        return None;
                    }
                    acc = lcm_checked_usize(acc, c.reduced_period())?;
                }
                BoolLIA::Neg(p) => stack.push(p),
                BoolLIA::Conj(p, q) | BoolLIA::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        Some(acc)
    }
}

#[derive(Debug, Clone, Default)]
pub struct LiaConjBounds {
    pub guards: bool,
    pub lowers: Vec<ExactInt>,
    pub uppers: Vec<ExactInt>,
    pub excluded: Vec<ExactInt>,
    pub congrs: Vec<CongrIntAtom1D>,
}

impl LiaConjBounds {
    pub fn empty_true() -> Self {
        Self {
            guards: true,
            lowers: Vec::new(),
            uppers: Vec::new(),
            excluded: Vec::new(),
            congrs: Vec::new(),
        }
    }

    pub fn collect_into(p: &BoolLIA, acc: &mut Self) -> bool {
        Self::collect_into_inner(p, acc, true, true)
    }

    fn collect_into_inner(
        p: &BoolLIA,
        acc: &mut Self,
        allow_congr: bool,
        check_pos: bool,
    ) -> bool {
        let mut stack = vec![p];
        while let Some(node) = stack.pop() {
            match node {
                BoolLIA::Guard(b) => acc.guards &= *b,
                BoolLIA::Cmp(a) => match lia_sign_split_bound(&a.a, &a.b, a.op) {
                    LiaSplitBound::Guard(g) => acc.guards &= g,
                    LiaSplitBound::Lower(l) => acc.lowers.push(l),
                    LiaSplitBound::Upper(u) => acc.uppers.push(u),
                    LiaSplitBound::Exact(c) => {
                        acc.lowers.push(c.clone());
                        acc.uppers.push(c);
                    }
                    LiaSplitBound::Neq(c) => acc.excluded.push(c),
                },
                BoolLIA::Congr(c) => {
                    if check_pos && c.modulus == 0 {
                        return false;
                    }
                    if c.a.is_zero() {
                        acc.guards &= c.eval_int(&ExactInt::zero());
                    } else if allow_congr {
                        acc.congrs.push(c.clone());
                    } else {
                        return false;
                    }
                }
                BoolLIA::Conj(lhs, rhs) => {
                    stack.push(rhs);
                    stack.push(lhs);
                }
                BoolLIA::Neg(_) | BoolLIA::Disj(_, _) => {
                    if allow_congr && node.is_z_free() && (!check_pos || node.all_moduli_positive())
                    {
                        acc.guards &= node.eval_int(&ExactInt::zero());
                    } else {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn flatten_no_congr(p: &BoolLIA) -> Option<Self> {
        let mut acc = Self::empty_true();
        Self::collect_into_inner(p, &mut acc, false, true).then_some(acc)
    }

    pub fn flatten(p: &BoolLIA) -> Option<Self> {
        let mut acc = Self::empty_true();
        Self::collect_into_inner(p, &mut acc, true, true).then_some(acc)
    }

    fn flatten_positive(p: &BoolLIA, allow_congr: bool) -> Option<Self> {
        let mut acc = Self::empty_true();
        Self::collect_into_inner(p, &mut acc, allow_congr, false).then_some(acc)
    }
}

fn euclid_div_rem_pos_bigint(a: &BigInt, m: &BigInt) -> (BigInt, BigInt) {
    let mut q = a / m;
    let mut r = a % m;
    if r.is_negative() {
        r += m;
        q -= 1;
    }
    (q, r)
}

fn floor_div_pos_bigint(a: &BigInt, m: &BigInt) -> BigInt {
    euclid_div_rem_pos_bigint(a, m).0
}

fn ceil_div_pos_bigint(a: &BigInt, m: &BigInt) -> BigInt {
    let (q, r) = euclid_div_rem_pos_bigint(a, m);
    if r.is_zero() { q } else { q + 1 }
}

fn extended_gcd_nonneg(a: BigInt, b: BigInt) -> (BigInt, BigInt, BigInt) {
    let mut old_r = a;
    let mut r = b;
    let mut old_s = BigInt::from(1);
    let mut s = BigInt::from(0);
    let mut old_t = BigInt::from(0);
    let mut t = BigInt::from(1);
    while !r.is_zero() {
        let q = &old_r / &r;
        let next_r = old_r - &q * &r;
        old_r = r;
        r = next_r;
        let next_s = old_s - &q * &s;
        old_s = s;
        s = next_s;
        let next_t = old_t - &q * &t;
        old_t = t;
        t = next_t;
    }
    (old_r, old_s, old_t)
}

fn extended_gcd_signed_pos(a: &BigInt, m: &BigInt) -> (BigInt, BigInt, BigInt) {
    let (g, x_abs, y) = extended_gcd_nonneg(a.abs(), m.clone());
    let x = if a.is_negative() { -x_abs } else { x_abs };
    (g, x, y)
}

fn solve_congr_system_crt_positive(congrs: &[CongrIntAtom1D]) -> Option<(BigInt, BigInt)> {
    let mut cur_rem = BigInt::from(0);
    let mut cur_mod = BigInt::from(1);
    for c in congrs {
        let m = BigInt::from(c.modulus);
        let a = c.a.to_bigint();
        let b = c.b.to_bigint();
        let rem = c.rem.to_bigint();
        let (_, rhs) = euclid_div_rem_pos_bigint(&(rem - b), &m);
        if a.is_zero() {
            if !rhs.is_zero() {
                return None;
            }
            continue;
        }
        let (g, x, _) = extended_gcd_signed_pos(&a, &m);
        if !(&rhs % &g).is_zero() {
            return None;
        }
        let m_red = &m / &g;
        let sol_unreduced = (&rhs / &g) * x;
        let (_, r_new) = euclid_div_rem_pos_bigint(&sol_unreduced, &m_red);

        let (g_crt, u_crt, _) = extended_gcd_nonneg(cur_mod.clone(), m_red.clone());
        let diff = &r_new - &cur_rem;
        if !(&diff % &g_crt).is_zero() {
            return None;
        }
        let m_step = &m_red / &g_crt;
        let k_crt = euclid_div_rem_pos_bigint(&((&diff / &g_crt) * u_crt), &m_step).1;
        let lcm = (&cur_mod / &g_crt) * &m_red;
        cur_rem = euclid_div_rem_pos_bigint(&(&cur_rem + &cur_mod * k_crt), &lcm).1;
        cur_mod = lcm;
    }
    Some((cur_rem, cur_mod))
}

fn solve_conj_with_congr_crt_positive(conj: &LiaConjBounds) -> (bool, LiaRqcTierUsed) {
    if !conj.guards {
        return (false, LiaRqcTierUsed::Helly { probed_excl: false });
    }
    let Some((cur_rem, cur_mod)) = solve_congr_system_crt_positive(&conj.congrs) else {
        return (false, LiaRqcTierUsed::Helly { probed_excl: false });
    };

    let mut k_lowers = Vec::with_capacity(conj.lowers.len());
    for l in &conj.lowers {
        let num = l.to_bigint() - &cur_rem;
        k_lowers.push(ExactInt::from_bigint(ceil_div_pos_bigint(&num, &cur_mod)));
    }
    let mut k_uppers = Vec::with_capacity(conj.uppers.len());
    for u in &conj.uppers {
        let num = u.to_bigint() - &cur_rem;
        k_uppers.push(ExactInt::from_bigint(floor_div_pos_bigint(&num, &cur_mod)));
    }
    let mut k_excluded = Vec::new();
    for e in &conj.excluded {
        let (q, r) = euclid_div_rem_pos_bigint(&(e.to_bigint() - &cur_rem), &cur_mod);
        if r.is_zero() {
            k_excluded.push(ExactInt::from_bigint(q));
        }
    }

    let (sat, probed_excl) = lia_helly_decide_with_probe(true, &k_lowers, &k_uppers, &k_excluded);
    (sat, LiaRqcTierUsed::Helly { probed_excl })
}

/// Overflow-checked, bounded sample generator enforcing `period <= MAX_LIA_ENUM_PERIOD`
/// and byte-capacity bounds before calling [`build_lia_sample_points`].
pub fn try_build_lia_sample_points(
    cuts: &[ExactInt],
    period: usize,
) -> Result<Vec<ExactInt>, LiaCompileError> {
    if period == 0 {
        return Err(LiaCompileError::InvalidModulus);
    }
    if period > MAX_LIA_ENUM_PERIOD {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    let period_p1 = period
        .checked_add(1)
        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
    let cuts_p1 = cuts
        .len()
        .checked_add(1)
        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
    let max_samples = cuts_p1
        .checked_mul(period_p1)
        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
    let byte_cap = max_samples
        .checked_mul(std::mem::size_of::<ExactInt>())
        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
    if byte_cap > isize::MAX as usize {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    Ok(build_lia_sample_points(cuts, period))
}

fn eval_cut_sample_points(
    p: &BoolLIA,
    period: usize,
) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
    if period > MAX_LIA_ENUM_PERIOD {
        return Err(LiaCompileError::ModulusPeriodOverflow);
    }
    let cuts = p.cuts_of();
    let samples = try_build_lia_sample_points(&cuts, period)?;
    let sample_count = samples.len();
    let sat = samples.iter().any(|z| p.eval_int(z));
    Ok((
        sat,
        LiaRqcTierUsed::CutSample {
            sample_count,
            period,
        },
    ))
}

/// 1D Presburger decision procedure routing pure linear conjunctions to
/// `lia_helly_decide_with_probe`, pure conjunctive congruences with huge/overflowing LCMs
/// to exact arbitrary-precision `BigInt` Extended-GCD + CRT + Helly, and bounded
/// Boolean/congruence combinations to `try_build_lia_sample_points` (`CRV.tieredLiaDecide1`).
pub fn tiered_lia_decide_1(p: &BoolLIA) -> Result<(bool, LiaRqcTierUsed), LiaCompileError> {
    if !p.all_moduli_positive() {
        return Err(LiaCompileError::InvalidModulus);
    }
    if let Some(conj) = LiaConjBounds::flatten_positive(p, false) {
        let (sat, probed_excl) =
            lia_helly_decide_with_probe(conj.guards, &conj.lowers, &conj.uppers, &conj.excluded);
        return Ok((sat, LiaRqcTierUsed::Helly { probed_excl }));
    }
    if let Some(conj) = LiaConjBounds::flatten_positive(p, true) {
        if let Some(period) = p.period_of_positive() {
            if let Ok(res) = eval_cut_sample_points(p, period) {
                return Ok(res);
            }
        }
        return Ok(solve_conj_with_congr_crt_positive(&conj));
    }
    let period = p
        .period_of_positive()
        .ok_or(LiaCompileError::ModulusPeriodOverflow)?;
    eval_cut_sample_points(p, period)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::int_num::BigIntVal;

    #[test]
    fn integer_sort_reverses_strictly_descending_inputs() {
        let descending: Vec<_> = (0..256).rev().map(ExactInt::from_i128).collect();
        let indices = descending_int_indices(&descending).unwrap();
        assert_eq!(indices, (0..descending.len()).rev().collect::<Vec<_>>());

        let mut reference = descending.clone();
        reference.sort();
        assert_eq!(sort_and_dedup_ints(&descending), reference);

        let mut tied = descending;
        tied[127] = ExactInt::Big(BigIntVal(BigInt::from(128u16)));
        tied[128] = ExactInt::from_i128(128);
        assert!(descending_int_indices(&tied).is_none());
        let sorted = sort_and_dedup_ints(&tied);
        assert_eq!(sorted.len(), tied.len() - 1);
        match (&sorted[127], &tied[127]) {
            (ExactInt::Big(actual), ExactInt::Big(expected)) => {
                assert!(std::ptr::eq(&actual.0, &expected.0));
            }
            _ => panic!("a tied descending run lost the first original representation"),
        }
    }

    #[test]
    fn integer_sort_keeps_the_first_original_representation() {
        let low = ExactInt::from_i128(-9);
        let high = ExactInt::from_bigint(BigInt::from(1u8) << 299usize);
        let first = ExactInt::Big(BigIntVal(BigInt::from(3u8)));
        let small = ExactInt::from_i128(3);
        let later = ExactInt::Big(BigIntVal(BigInt::from(3u8)));
        let cases = [
            vec![
                high.clone(),
                first.clone(),
                low.clone(),
                small.clone(),
                later.clone(),
            ],
            vec![low, small.clone(), first.clone(), later.clone(), high],
            vec![first, later, small],
        ];
        for cuts in cases {
            let mut reference = cuts.clone();
            reference.sort();
            reference.dedup_by(|next, kept| next.eq_int(kept));

            let actual = sort_and_dedup_ints(&cuts);
            assert_eq!(actual.len(), reference.len());
            for (actual, expected) in actual.iter().zip(&reference) {
                match (actual, expected) {
                    (ExactInt::Small(a), ExactInt::Small(b)) => assert_eq!(a, b),
                    (ExactInt::Big(a), ExactInt::Big(b)) => assert!(std::ptr::eq(&a.0, &b.0)),
                    _ => panic!("a later equal value displaced the first representative"),
                }
            }
        }
    }
}
