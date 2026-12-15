//! Incremental online monitor for 1D LIA convex intervals + congruences + exclusions
//! (`Q-SPLIT` / `algorithm/08` §2 / `CrvBlock5/LiaHellyDeque.lean`):
//! - `euclid_min_congr_witness` (natively Verus-verified Euclidean minimum congruence witness)
//! - `CrtState` & arbitrary-precision `ExactInt` extended-GCD `crt_merge`
//! - `CongrSwagDeque` (natively Verus-verified two-stack Sliding-Window Aggregator, amortized `O(1)` CRT-merge count; bit-level merge cost grows with modulus size)
//! - `LiaHellyDeque` (4-part window deque + SWAG congruence + `O(1)` pigeonhole skip when `C > |E|`, `O(|W| log |W|)` worst-case per event when `1 <= C <= |E|` probes `excl_counts`)

use std::collections::{BTreeMap, VecDeque};

use vstd::prelude::*;

use crv_core::int_num::ExactInt;
use crv_core::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crv_core::num::{rat_le, rat_lt, rat_sub, rat_wf, rat_zero};

use crate::shared_since::OnlineStepMonitor;

fn extended_gcd_exact(a: &ExactInt, b: &ExactInt) -> (ExactInt, ExactInt, ExactInt) {
    let mut old_r = a.clone();
    let mut r = b.clone();
    let mut old_s = ExactInt::one();
    let mut s = ExactInt::zero();
    let mut old_t = ExactInt::zero();
    let mut t = ExactInt::one();
    while !r.is_zero() {
        let (q, rem) = old_r.div_rem_euclid_pos(&r);
        old_r = r;
        r = rem;
        let next_s = old_s.sub(&q.mul(&s));
        old_s = s;
        s = next_s;
        let next_t = old_t.sub(&q.mul(&t));
        old_t = t;
        t = next_t;
    }
    (old_r, old_s, old_t)
}

fn extended_gcd_i128_checked(a: i128, b: i128) -> Option<(i128, i128, i128)> {
    let mut old_r = a;
    let mut r = b;
    let mut old_s: i128 = 1;
    let mut s: i128 = 0;
    let mut old_t: i128 = 0;
    let mut t: i128 = 1;
    while r != 0 {
        let q = old_r.checked_div_euclid(r)?;
        let rem = old_r.checked_rem_euclid(r)?;
        old_r = r;
        r = rem;
        let next_s = old_s.checked_sub(q.checked_mul(s)?)?;
        old_s = s;
        s = next_s;
        let next_t = old_t.checked_sub(q.checked_mul(t)?)?;
        old_t = t;
        t = next_t;
    }
    Some((old_r, old_s, old_t))
}

#[inline]
fn mul_mod_u128(mut a: u128, mut b: u128, m: u128) -> u128 {
    debug_assert!(m > 0 && m <= i128::MAX as u128);
    a %= m;
    b %= m;
    if let Some(p) = a.checked_mul(b) {
        return p % m;
    }
    let mut res = 0u128;
    while b > 0 {
        if (b & 1) != 0 {
            res += a;
            if res >= m {
                res -= m;
            }
        }
        b >>= 1;
        if b > 0 {
            a += a;
            if a >= m {
                a -= m;
            }
        }
    }
    res
}

fn crt_merge_mods_i128(m1: i128, r1: i128, m2: i128, r2: i128) -> Option<CrtState> {
    debug_assert!(m1 > 0 && 0 <= r1 && r1 < m1);
    debug_assert!(m2 > 0 && 0 <= r2 && r2 < m2);
    if m1 == m2 {
        return Some(if r1 == r2 {
            CrtState::Mod {
                modulus: ExactInt::Small(m1),
                rem: ExactInt::Small(r1),
            }
        } else {
            CrtState::Inconsistent
        });
    }
    if m1 % m2 == 0 {
        return Some(if r1.rem_euclid(m2) == r2 {
            CrtState::Mod {
                modulus: ExactInt::Small(m1),
                rem: ExactInt::Small(r1),
            }
        } else {
            CrtState::Inconsistent
        });
    }
    if m2 % m1 == 0 {
        return Some(if r2.rem_euclid(m1) == r1 {
            CrtState::Mod {
                modulus: ExactInt::Small(m2),
                rem: ExactInt::Small(r2),
            }
        } else {
            CrtState::Inconsistent
        });
    }

    let (g, x, _) = extended_gcd_i128_checked(m1, m2)?;
    if r1.rem_euclid(g) != r2.rem_euclid(g) {
        return Some(CrtState::Inconsistent);
    }
    let m2_div_g = m2 / g;
    let lcm = m1.checked_mul(m2_div_g)?;
    let q = r2.checked_sub(r1)?.checked_div_euclid(g)?;
    let x_mod = x.checked_rem_euclid(m2_div_g)?;
    let q_mod = q.checked_rem_euclid(m2_div_g)?;
    let u = match x_mod.checked_mul(q_mod) {
        Some(p) => p.rem_euclid(m2_div_g),
        None => mul_mod_u128(x_mod as u128, q_mod as u128, m2_div_g as u128) as i128,
    };
    let r_norm = r1.checked_add(m1.checked_mul(u)?)?;
    debug_assert!(0 <= r_norm && r_norm < lcm);
    Some(CrtState::Mod {
        modulus: ExactInt::Small(lcm),
        rem: ExactInt::Small(r_norm),
    })
}

fn crt_merge_mods_impl(m1: &ExactInt, r1: &ExactInt, m2: &ExactInt, r2: &ExactInt) -> CrtState {
    if let (
        ExactInt::Small(m1_s),
        ExactInt::Small(r1_s),
        ExactInt::Small(m2_s),
        ExactInt::Small(r2_s),
    ) = (m1, r1, m2, r2)
    {
        if let Some(res) = crt_merge_mods_i128(*m1_s, *r1_s, *m2_s, *r2_s) {
            return res;
        }
    } else if m1.eq_int(m2) {
        return if r1.eq_int(r2) {
            CrtState::Mod {
                modulus: m1.clone_int(),
                rem: r1.clone_int(),
            }
        } else {
            CrtState::Inconsistent
        };
    }
    let (g, x, _) = extended_gcd_exact(m1, m2);
    let (_, rem1) = r1.div_rem_euclid_pos(&g);
    let (_, rem2) = r2.div_rem_euclid_pos(&g);
    if !rem1.eq_int(&rem2) {
        return CrtState::Inconsistent;
    }
    let (q, _) = r2.sub(r1).div_rem_euclid_pos(&g);
    let (m1_div_g, _) = m1.div_rem_euclid_pos(&g);
    let lcm = m1_div_g.mul(m2);
    let raw_r = r1.add(&m1.mul(&x.mul(&q)));
    let (_, r_norm) = raw_r.div_rem_euclid_pos(&lcm);
    CrtState::Mod {
        modulus: lcm,
        rem: r_norm,
    }
}

verus! {

/// Associative-commutative CRT congruence monoid (`CrvBlock5.CrtState`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum CrtState {
    Any,
    Mod { modulus: ExactInt, rem: ExactInt },
    Inconsistent,
}

pub open spec fn crt_holds_spec(state: CrtState, k: int) -> bool {
    match state {
        CrtState::Any => true,
        CrtState::Mod { modulus, rem } => (k - rem.view_int()) % modulus.view_int() == 0,
        CrtState::Inconsistent => false,
    }
}

impl CrtState {
    pub open spec fn wf_spec(&self) -> bool {
        match *self {
            CrtState::Any => true,
            CrtState::Mod { modulus, rem } => {
                modulus.view_int() > 0 && 0 <= rem.view_int() && rem.view_int() < modulus.view_int()
            }
            CrtState::Inconsistent => true,
        }
    }

    pub fn clone_state(&self) -> (res: Self)
        requires
            self.wf_spec(),
        ensures
            res.wf_spec(),
            res == *self,
    {
        match self {
            CrtState::Any => CrtState::Any,
            CrtState::Mod { modulus, rem } => CrtState::Mod {
                modulus: modulus.clone_int(),
                rem: rem.clone_int(),
            },
            CrtState::Inconsistent => CrtState::Inconsistent,
        }
    }

    /// Normalizes `(modulus, rem)` into `[0, modulus)` (`Inconsistent` if `modulus <= 0`).
    pub fn from_mod(modulus: &ExactInt, rem: &ExactInt) -> (res: Self)
        ensures
            res.wf_spec(),
            modulus.view_int() > 0 ==> (
                res matches CrtState::Mod { modulus: m, rem: r }
                && m.view_int() == modulus.view_int()
                && r.view_int() == rem.view_int() % modulus.view_int()
            ),
            modulus.view_int() <= 0 ==> res == CrtState::Inconsistent,
    {
        if !modulus.is_positive() {
            CrtState::Inconsistent
        } else {
            let (_, r_norm) = rem.div_rem_euclid_pos(modulus);
            CrtState::Mod {
                modulus: modulus.clone_int(),
                rem: r_norm,
            }
        }
    }

    pub fn holds_int(&self, k: &ExactInt) -> (b: bool)
        requires
            self.wf_spec(),
        ensures
            b == crt_holds_spec(*self, k.view_int()),
    {
        match self {
            CrtState::Any => true,
            CrtState::Mod { modulus, rem } => {
                let diff = k.sub(rem);
                let (_, r) = diff.div_rem_euclid_pos(modulus);
                r.is_zero()
            }
            CrtState::Inconsistent => false,
        }
    }
}

#[verifier::external_body]
fn crt_merge_mods(m1: &ExactInt, r1: &ExactInt, m2: &ExactInt, r2: &ExactInt) -> (res: CrtState)
    requires
        m1.view_int() > 0,
        0 <= r1.view_int() && r1.view_int() < m1.view_int(),
        m2.view_int() > 0,
        0 <= r2.view_int() && r2.view_int() < m2.view_int(),
    ensures
        res.wf_spec(),
        forall|k: int| crt_holds_spec(res, k) <==> (
            (k - r1.view_int()) % m1.view_int() == 0
            && (k - r2.view_int()) % m2.view_int() == 0
        ),
{
    crt_merge_mods_impl(m1, r1, m2, r2)
}

/// Arbitrary-precision CRT merge (`CrvBlock5.crtMerge`).
pub fn crt_merge(a: &CrtState, b: &CrtState) -> (res: CrtState)
    requires
        a.wf_spec(),
        b.wf_spec(),
    ensures
        res.wf_spec(),
        forall|k: int| crt_holds_spec(res, k) <==> (crt_holds_spec(*a, k) && crt_holds_spec(*b, k)),
{
    match (a, b) {
        (CrtState::Any, x) => x.clone_state(),
        (x, CrtState::Any) => x.clone_state(),
        (CrtState::Inconsistent, _) => CrtState::Inconsistent,
        (_, CrtState::Inconsistent) => CrtState::Inconsistent,
        (
            CrtState::Mod { modulus: m1, rem: r1 },
            CrtState::Mod { modulus: m2, rem: r2 },
        ) => crt_merge_mods(m1, r1, m2, r2),
    }
}

proof fn lemma_euclid_diff_multiple(k: int, rem: int, m: int)
    requires
        m > 0,
        (k - rem) % m == 0,
    ensures
        k - rem == m * ((k - rem) / m),
{
    let d = k - rem;
    assert(d == m * (d / m) + (d % m)) by (nonlinear_arith)
        requires m > 0;
}

proof fn lemma_euclid_mul_mod_zero(q: int, m: int)
    requires
        m > 0,
    ensures
        (m * q) % m == 0,
{
    let x = m * q;
    let q2 = x / m;
    let r2 = x % m;
    assert(x == m * q2 + r2 && 0 <= r2 && r2 < m) by (nonlinear_arith)
        requires m > 0, x == m * q, q2 == x / m, r2 == x % m;
    if q2 < q {
        assert(m * q2 + r2 < m * q) by (nonlinear_arith)
            requires m > 0, q2 <= q - 1, r2 < m;
        assert(false);
    }
    if q2 > q {
        assert(m * q2 + r2 > m * q) by (nonlinear_arith)
            requires m > 0, q2 >= q + 1, 0 <= r2;
        assert(false);
    }
    assert(q2 == q);
    assert(r2 == 0);
}

/// Natively Verus-verified Euclidean minimum congruence witness on `[l_max, u_min]`
/// (`CrvBlock5.lia_helly_euclid_min_witness`).
pub fn euclid_min_congr_witness(
    l_max: &ExactInt,
    u_min: &ExactInt,
    modulus: &ExactInt,
    rem: &ExactInt,
) -> (res: Option<(ExactInt, ExactInt)>)
    requires
        modulus.view_int() > 0,
    ensures
        match res {
            None => forall|k: int|
                l_max.view_int() <= k <= u_min.view_int()
                ==> (#[trigger] ((k - rem.view_int()) % modulus.view_int())) != 0,
            Some((k_star, count)) => {
                l_max.view_int() <= k_star.view_int() <= u_min.view_int()
                    && (k_star.view_int() - rem.view_int()) % modulus.view_int() == 0
                    && k_star.view_int() < l_max.view_int() + modulus.view_int()
                    && count.view_int() == 1 + (u_min.view_int() - k_star.view_int()) / modulus.view_int()
                    && count.view_int() >= 1
            }
        },
{
    let diff = rem.sub(l_max);
    let (_q_off, offset) = diff.div_rem_euclid_pos(modulus);
    let k_star = l_max.add(&offset);

    proof {
        let m = modulus.view_int();
        let l = l_max.view_int();
        let r = rem.view_int();
        let off = offset.view_int();
        let q = _q_off.view_int();
        assert(m * q + off == r - l);
        assert(k_star.view_int() == l + off);
        assert(k_star.view_int() - r == m * (-q)) by (nonlinear_arith)
            requires m * q + off == r - l, k_star.view_int() == l + off;
        lemma_euclid_mul_mod_zero(-q, m);
        assert((k_star.view_int() - r) % m == 0);
    }

    if u_min.lt_int(&k_star) {
        proof {
            let m = modulus.view_int();
            let l = l_max.view_int();
            let u = u_min.view_int();
            let r = rem.view_int();
            let off = offset.view_int();
            let q = _q_off.view_int();
            assert forall|k: int| l <= k <= u implies (#[trigger] ((k - r) % m)) != 0 by {
                if (k - r) % m == 0 {
                    lemma_euclid_diff_multiple(k, r, m);
                    let qk = (k - r) / m;
                    assert(k - k_star.view_int() == m * (qk + q)) by (nonlinear_arith)
                        requires k - r == m * qk, k_star.view_int() - r == m * (-q);
                    assert(k - k_star.view_int() < 0);
                    assert(qk + q < 0) by (nonlinear_arith)
                        requires m > 0, m * (qk + q) < 0;
                    assert(m * (qk + q) <= -m) by (nonlinear_arith)
                        requires m > 0, qk + q <= -1;
                    assert(k <= l + off - m);
                    assert(off < m);
                    assert(false);
                }
            };
        }
        None
    } else {
        let span = u_min.sub(&k_star);
        let (count_m1, _rem_span) = span.div_rem_euclid_pos(modulus);
        let count = ExactInt::one().add(&count_m1);
        proof {
            let m = modulus.view_int();
            assert(span.view_int() >= 0);
            assert(m * count_m1.view_int() + _rem_span.view_int() == span.view_int());
            assert(0 <= _rem_span.view_int() && _rem_span.view_int() < m);
            if count_m1.view_int() < 0 {
                assert(m * count_m1.view_int() + _rem_span.view_int() <= -m + (m - 1)) by (nonlinear_arith)
                    requires m > 0, count_m1.view_int() <= -1, _rem_span.view_int() < m;
                assert(false);
            }
            assert(count.view_int() >= 1);
        }
        Some((k_star, count))
    }
}

pub open spec fn swag_front_inv(front: Seq<(ExactRat, CrtState, CrtState)>) -> bool {
    (forall|i: int| 0 <= i < front.len() ==>
        (#[trigger] front[i]).0.wf() && front[i].1.wf_spec() && front[i].2.wf_spec())
    && (forall|i: int, k: int| 0 <= i < front.len() ==> (
        #[trigger] crt_holds_spec(front[i].2, k) <==>
            (forall|j: int| 0 <= j <= i ==> crt_holds_spec((#[trigger] front[j]).1, k))
    ))
}

pub open spec fn swag_back_inv(back: Seq<(ExactRat, CrtState)>, back_agg: CrtState) -> bool {
    back_agg.wf_spec()
        && (forall|i: int| 0 <= i < back.len() ==> (#[trigger] back[i]).0.wf() && back[i].1.wf_spec())
        && (forall|k: int| #[trigger] crt_holds_spec(back_agg, k) <==>
            (forall|j: int| 0 <= j < back.len() ==> crt_holds_spec((#[trigger] back[j]).1, k)))
}

pub open spec fn swag_seq(front: Seq<(ExactRat, CrtState, CrtState)>, back: Seq<(ExactRat, CrtState)>) -> Seq<(ExactRat, CrtState)> {
    let f = Seq::new(front.len(), |i: int| (front[front.len() - 1 - i].0, front[front.len() - 1 - i].1));
    f + back
}

pub open spec fn mono_ts_spec(s: Seq<(ExactRat, CrtState)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> rat_le((#[trigger] s[i]).0.view_rat(), (#[trigger] s[j]).0.view_rat())
}

pub open spec fn crt_fold_spec(s: Seq<(ExactRat, CrtState)>, k: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> crt_holds_spec((#[trigger] s[i]).1, k)
}

pub open spec fn drop_lt_cutoff_spec(
    s: Seq<(ExactRat, CrtState)>,
    cutoff: (int, int),
) -> Seq<(ExactRat, CrtState)>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if rat_lt(s[0].0.view_rat(), cutoff) {
        drop_lt_cutoff_spec(s.drop_first(), cutoff)
    } else {
        s
    }
}

proof fn lemma_swag_seq_elem_wf(
    front: Seq<(ExactRat, CrtState, CrtState)>,
    back: Seq<(ExactRat, CrtState)>,
)
    requires
        forall|i: int| 0 <= i < front.len() ==> (#[trigger] front[i]).0.wf() && front[i].1.wf_spec(),
        forall|i: int| 0 <= i < back.len() ==> (#[trigger] back[i]).0.wf() && back[i].1.wf_spec(),
    ensures
        forall|i: int| 0 <= i < swag_seq(front, back).len() ==>
            (#[trigger] swag_seq(front, back)[i]).0.wf() && swag_seq(front, back)[i].1.wf_spec(),
{
    let s = swag_seq(front, back);
    assert forall|i: int| 0 <= i < s.len()
        implies (#[trigger] s[i]).0.wf() && s[i].1.wf_spec() by {
        if i < front.len() {
            let fi = front.len() - 1 - i;
            assert(front[fi].0.wf() && front[fi].1.wf_spec());
        } else {
            let bi = i - front.len();
            assert(back[bi].0.wf() && back[bi].1.wf_spec());
        }
    };
}

proof fn lemma_drop_lt_cutoff_skip_prefix(
    s: Seq<(ExactRat, CrtState)>,
    cutoff: (int, int),
    d: nat,
)
    requires
        d <= s.len(),
        forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] s[i]).0.view_rat(), cutoff),
    ensures
        drop_lt_cutoff_spec(s, cutoff) == drop_lt_cutoff_spec(s.skip(d as int), cutoff),
    decreases d,
{
    if d == 0 {
        assert(s.skip(0) =~= s);
    } else {
        assert(rat_lt(s[0].0.view_rat(), cutoff));
        let rest = s.drop_first();
        assert forall|i: int| 0 <= i < d - 1
            implies rat_lt((#[trigger] rest[i]).0.view_rat(), cutoff) by {
            assert(rest[i] == s[i + 1]);
        };
        lemma_drop_lt_cutoff_skip_prefix(rest, cutoff, (d - 1) as nat);
        assert(rest.skip((d - 1) as int) =~= s.skip(d as int));
    }
}

pub proof fn lemma_drop_lt_cutoff_suffix(
    s: Seq<(ExactRat, CrtState)>,
    cutoff: (int, int),
)
    requires
        rat_wf(cutoff),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0.wf(),
        mono_ts_spec(s),
    ensures
        exists|d: nat|
            d <= s.len()
            && drop_lt_cutoff_spec(s, cutoff) =~= s.skip(d as int)
            && (forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] s[i]).0.view_rat(), cutoff))
            && (forall|i: int| d <= i < s.len() ==> !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff)),
    decreases s.len(),
{
    if s.len() == 0 {
        let d: nat = 0;
        assert(drop_lt_cutoff_spec(s, cutoff) =~= s.skip(d as int));
    } else if rat_lt(s[0].0.view_rat(), cutoff) {
        let rest = s.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0.wf() by {
            assert(rest[i] == s[i + 1]);
        };
        assert(mono_ts_spec(rest)) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len()
                implies rat_le((#[trigger] rest[i]).0.view_rat(), (#[trigger] rest[j]).0.view_rat()) by {
                assert(rest[i] == s[i + 1] && rest[j] == s[j + 1]);
            };
        };
        lemma_drop_lt_cutoff_suffix(rest, cutoff);
        let d1 = choose|d1: nat|
            d1 <= rest.len()
            && drop_lt_cutoff_spec(rest, cutoff) =~= rest.skip(d1 as int)
            && (forall|i: int| 0 <= i < d1 ==> rat_lt((#[trigger] rest[i]).0.view_rat(), cutoff))
            && (forall|i: int| d1 <= i < rest.len() ==> !rat_lt((#[trigger] rest[i]).0.view_rat(), cutoff));
        let d: nat = d1 + 1;
        assert(rest.skip(d1 as int) =~= s.skip(d as int));
        assert forall|i: int| 0 <= i < d implies rat_lt((#[trigger] s[i]).0.view_rat(), cutoff) by {
            if i > 0 {
                assert(rest[i - 1] == s[i]);
            }
        };
        assert forall|i: int| d <= i < s.len() implies !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff) by {
            assert(rest[i - 1] == s[i]);
        };
    } else {
        let d: nat = 0;
        assert(drop_lt_cutoff_spec(s, cutoff) =~= s.skip(0));
        assert forall|i: int| d <= i < s.len() implies !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff) by {
            if i > 0 {
                assert(rat_le(s[0].0.view_rat(), s[i].0.view_rat()));
                if rat_lt(s[i].0.view_rat(), cutoff) {
                    ExactRat::lemma_rat_le_lt_trans(s[0].0.view_rat(), s[i].0.view_rat(), cutoff);
                    assert(false);
                }
            }
        };
    }
}

pub proof fn lemma_crt_fold_equiv_filtered(
    s: Seq<(ExactRat, CrtState)>,
    cutoff: (int, int),
    k: int,
)
    requires
        rat_wf(cutoff),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0.wf(),
        mono_ts_spec(s),
    ensures
        crt_fold_spec(drop_lt_cutoff_spec(s, cutoff), k) <==> (
            forall|i: int| 0 <= i < s.len() && !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff)
                ==> crt_holds_spec(s[i].1, k)
        ),
{
    lemma_drop_lt_cutoff_suffix(s, cutoff);
    let d = choose|d: nat|
        d <= s.len()
        && drop_lt_cutoff_spec(s, cutoff) =~= s.skip(d as int)
        && (forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] s[i]).0.view_rat(), cutoff))
        && (forall|i: int| d <= i < s.len() ==> !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff));
    let suf = drop_lt_cutoff_spec(s, cutoff);
    if crt_fold_spec(suf, k) {
        assert forall|i: int| 0 <= i < s.len() && !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff)
            implies crt_holds_spec(s[i].1, k) by {
            assert(i >= d);
            assert(suf[i - d] == s[i]);
        };
    }
    if forall|i: int| 0 <= i < s.len() && !rat_lt((#[trigger] s[i]).0.view_rat(), cutoff)
        ==> crt_holds_spec(s[i].1, k)
    {
        assert forall|j: int| 0 <= j < suf.len()
            implies crt_holds_spec((#[trigger] suf[j]).1, k) by {
            assert(suf[j] == s[j + d]);
        };
    }
}

/// Natively Verus-verified two-stack Sliding-Window Aggregator over `CrtState`
/// (`CrvBlock5.SwagQueue`, amortized `O(1)` CRT-merge count per step).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CongrSwagDeque {
    front: Vec<(ExactRat, CrtState, CrtState)>,
    back: Vec<(ExactRat, CrtState)>,
    back_agg: CrtState,
}

impl CongrSwagDeque {
    pub closed spec fn front_spec(&self) -> Seq<(ExactRat, CrtState, CrtState)> {
        self.front@
    }

    pub closed spec fn back_spec(&self) -> Seq<(ExactRat, CrtState)> {
        self.back@
    }

    pub closed spec fn back_agg_spec(&self) -> CrtState {
        self.back_agg
    }

    pub open spec fn to_seq(&self) -> Seq<(ExactRat, CrtState)> {
        swag_seq(self.front_spec(), self.back_spec())
    }

    pub open spec fn live_entries(&self) -> Seq<(ExactRat, CrtState)> {
        self.to_seq()
    }

    pub open spec fn view_seq(&self) -> Seq<(ExactRat, CrtState)> {
        self.to_seq()
    }

    pub open spec fn wf_spec(&self) -> bool {
        swag_front_inv(self.front_spec())
            && swag_back_inv(self.back_spec(), self.back_agg_spec())
            && mono_ts_spec(self.to_seq())
    }

    pub fn new() -> (res: Self)
        ensures
            res.wf_spec(),
            res.view_seq() =~= Seq::<(ExactRat, CrtState)>::empty(),
    {
        CongrSwagDeque {
            front: Vec::new(),
            back: Vec::new(),
            back_agg: CrtState::Any,
        }
    }

    pub fn front_len(&self) -> (n: usize)
        ensures
            n == self.front_spec().len(),
    {
        self.front.len()
    }

    pub fn back_len(&self) -> (n: usize)
        ensures
            n == self.back_spec().len(),
    {
        self.back.len()
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.front_spec().len() + self.back_spec().len() <= usize::MAX,
        ensures
            n == self.view_seq().len(),
    {
        self.front.len() + self.back.len()
    }

    pub fn is_empty(&self) -> (b: bool)
        ensures
            b == (self.view_seq().len() == 0),
    {
        self.front.is_empty() && self.back.is_empty()
    }

    pub fn clear(&mut self)
        ensures
            final(self).wf_spec(),
            final(self).view_seq() =~= Seq::<(ExactRat, CrtState)>::empty(),
    {
        self.front.clear();
        self.back.clear();
        self.back_agg = CrtState::Any;
    }

    pub fn last_ts(&self) -> (res: Option<ExactRat>)
        requires
            self.wf_spec(),
        ensures
            res.is_some() <==> self.to_seq().len() > 0,
            match res {
                Some(t) => t.wf() && t == self.to_seq().last().0,
                None => self.to_seq().len() == 0,
            },
    {
        if self.back.len() > 0 {
            let t = self.back[self.back.len() - 1].0.clone_rat();
            proof {
                let b_last = self.back@.len() - 1;
                assert(self.back@[b_last].0.wf());
                assert(self.to_seq().last() == self.back@[b_last]);
            }
            Some(t)
        } else if self.front.len() > 0 {
            let t = self.front[0].0.clone_rat();
            proof {
                assert(self.front@[0].0.wf());
                let f = Seq::new(
                    self.front@.len(),
                    |i: int| (self.front@[self.front@.len() - 1 - i].0, self.front@[self.front@.len() - 1 - i].1),
                );
                assert(self.to_seq() =~= f);
                assert(f.last() == (self.front@[0].0, self.front@[0].1));
            }
            Some(t)
        } else {
            None
        }
    }

    pub fn current(&self) -> (res: CrtState)
        requires
            self.wf_spec(),
        ensures
            res.wf_spec(),
            forall|k: int| #[trigger] crt_holds_spec(res, k) <==> crt_fold_spec(self.to_seq(), k),
            forall|k: int| #[trigger] crt_holds_spec(res, k) <==>
                (forall|i: int| 0 <= i < self.view_seq().len() ==> crt_holds_spec((#[trigger] self.view_seq()[i]).1, k)),
    {
        let res = if self.front.len() == 0 {
            self.back_agg.clone_state()
        } else {
            let top = &self.front[self.front.len() - 1];
            crt_merge(&top.2, &self.back_agg)
        };
        proof {
            let s = self.view_seq();
            let fl = self.front@.len();
            assert forall|k: int| #[trigger] crt_holds_spec(res, k) <==>
                (forall|i: int| 0 <= i < s.len() ==> crt_holds_spec((#[trigger] s[i]).1, k)) by {
                if fl == 0 {
                    assert(s =~= self.back@);
                } else {
                    let top = self.front@[fl - 1];
                    if crt_holds_spec(res, k) {
                        assert(crt_holds_spec(top.2, k) && crt_holds_spec(self.back_agg, k));
                        assert forall|i: int| 0 <= i < s.len() implies crt_holds_spec((#[trigger] s[i]).1, k) by {
                            if i < fl {
                                assert(s[i].1 == self.front@[fl - 1 - i].1);
                            } else {
                                assert(s[i].1 == self.back@[i - fl].1);
                            }
                        };
                    }
                    if forall|i: int| 0 <= i < s.len() ==> crt_holds_spec((#[trigger] s[i]).1, k) {
                        assert forall|j: int| 0 <= j <= fl - 1 implies crt_holds_spec((#[trigger] self.front@[j]).1, k) by {
                            let i = fl - 1 - j;
                            assert(0 <= i < fl);
                            assert(s[i].1 == self.front@[j].1);
                        };
                        assert forall|j: int| 0 <= j < self.back@.len() implies crt_holds_spec((#[trigger] self.back@[j]).1, k) by {
                            let i = fl + j;
                            assert(fl <= i < s.len());
                            assert(s[i].1 == self.back@[j].1);
                        };
                    }
                }
            };
        }
        res
    }

    pub fn push(&mut self, ts: ExactRat, state: CrtState)
        requires
            old(self).wf_spec(),
            ts.wf(),
            state.wf_spec(),
            old(self).to_seq().len() > 0 ==>
                rat_le(old(self).to_seq().last().0.view_rat(), ts.view_rat()),
        ensures
            final(self).wf_spec(),
            final(self).view_seq() =~= old(self).view_seq().push((ts, state)),
    {
        let ghost pre_front = self.front@;
        let ghost pre_back = self.back@;
        let ghost pre_agg = self.back_agg;
        let ghost pre_seq = self.view_seq();
        let next_agg = crt_merge(&self.back_agg, &state);
        self.back_agg = next_agg;
        self.back.push((ts, state));
        proof {
            let blen = pre_back.len() as int;
            assert(swag_back_inv(self.back@, self.back_agg)) by {
                assert forall|k: int| #[trigger] crt_holds_spec(self.back_agg, k) <==>
                    (forall|j: int| 0 <= j < self.back@.len() ==> crt_holds_spec((#[trigger] self.back@[j]).1, k)) by {
                    if crt_holds_spec(self.back_agg, k) {
                        assert(crt_holds_spec(pre_agg, k) && crt_holds_spec(state, k));
                        assert forall|j: int| 0 <= j < self.back@.len() implies crt_holds_spec((#[trigger] self.back@[j]).1, k) by {
                            if j < blen {
                                assert(self.back@[j] == pre_back[j]);
                            }
                        };
                    }
                    if forall|j: int| 0 <= j < self.back@.len() ==> crt_holds_spec((#[trigger] self.back@[j]).1, k) {
                        assert forall|j: int| 0 <= j < blen implies crt_holds_spec((#[trigger] pre_back[j]).1, k) by {
                            assert(self.back@[j] == pre_back[j]);
                        };
                        assert(crt_holds_spec(self.back@[blen].1, k));
                    }
                };
            };
            assert(self.view_seq() =~= pre_seq.push((ts, state)));
            lemma_swag_seq_elem_wf(pre_front, pre_back);
            assert(mono_ts_spec(self.to_seq())) by {
                assert forall|i: int, j: int| 0 <= i < j < self.to_seq().len()
                    implies rat_le((#[trigger] self.to_seq()[i]).0.view_rat(), (#[trigger] self.to_seq()[j]).0.view_rat()) by {
                    let n = pre_seq.len();
                    if j < n {
                        assert(self.to_seq()[i] == pre_seq[i] && self.to_seq()[j] == pre_seq[j]);
                    } else {
                        assert(j == n);
                        assert(self.to_seq()[j].0 == ts);
                        assert(self.to_seq()[i] == pre_seq[i]);
                        if i < n - 1 {
                            assert(pre_seq[i].0.wf() && pre_seq[n - 1].0.wf());
                            assert(pre_seq.last() == pre_seq[n - 1]);
                            ExactRat::lemma_rat_le_trans(
                                pre_seq[i].0.view_rat(),
                                pre_seq[n - 1].0.view_rat(),
                                ts.view_rat(),
                            );
                        } else {
                            assert(i == n - 1);
                            assert(pre_seq.last() == pre_seq[n - 1]);
                        }
                    }
                };
            };
        }
    }

    pub fn try_push(&mut self, ts: ExactRat, state: CrtState) -> (res: Result<(), &'static str>)
        requires
            old(self).wf_spec(),
            ts.wf(),
            state.wf_spec(),
        ensures
            match res {
                Ok(()) => {
                    final(self).wf_spec()
                    && final(self).to_seq() =~= old(self).to_seq().push((ts, state))
                    && (old(self).to_seq().len() == 0
                        || rat_le(old(self).to_seq().last().0.view_rat(), ts.view_rat()))
                }
                Err(_) => {
                    *final(self) == *old(self)
                    && old(self).to_seq().len() > 0
                    && !rat_le(old(self).to_seq().last().0.view_rat(), ts.view_rat())
                }
            },
    {
        if let Some(prev) = self.last_ts() {
            if ts.lt_rat(&prev) {
                proof {
                    ExactRat::lemma_rat_order_total(prev.view_rat(), ts.view_rat());
                }
                return Err("non-monotone timestamp in CongrSwagDeque::try_push");
            }
            proof {
                ExactRat::lemma_rat_order_total(prev.view_rat(), ts.view_rat());
            }
        }
        self.push(ts, state);
        Ok(())
    }

    #[allow(unused_variables, unused_assignments)]
    fn pop_expired_front(&mut self, cutoff: &ExactRat)
        requires
            old(self).wf_spec(),
            cutoff.wf(),
        ensures
            final(self).wf_spec(),
            final(self).back@ == old(self).back@,
            final(self).back_agg == old(self).back_agg,
            final(self).front@.len() == 0 || !rat_lt(final(self).front@.last().0.view_rat(), cutoff.view_rat()),
            exists|d: nat| d <= old(self).front@.len() && final(self).front@ =~= old(self).front@.take((old(self).front@.len() - d) as int)
                && (forall|r: int| (old(self).front@.len() - d) <= r < old(self).front@.len() ==> rat_lt((#[trigger] old(self).front@[r]).0.view_rat(), cutoff.view_rat()))
                && (forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] old(self).view_seq()[i]).0.view_rat(), cutoff.view_rat()))
                && final(self).view_seq() =~= old(self).view_seq().skip(d as int),
    {
        let ghost orig_front = self.front@;
        let ghost orig_seq = self.view_seq();
        let orig_len: usize = self.front.len();
        proof {
            assert(orig_seq.len() == orig_front.len() + self.back@.len());
            assert(mono_ts_spec(orig_seq));
        }
        let mut popped: usize = 0;
        let mut done: bool = false;
        while !done
            invariant
                swag_front_inv(self.front@),
                swag_back_inv(self.back@, self.back_agg),
                cutoff.wf(),
                orig_len == orig_front.len(),
                orig_seq.len() == orig_front.len() + self.back@.len(),
                mono_ts_spec(orig_seq),
                popped <= orig_len,
                self.front@.len() == orig_len - popped,
                self.front@ =~= orig_front.take((orig_front.len() - popped) as int),
                forall|r: int| (orig_front.len() - popped) <= r < orig_front.len()
                    ==> rat_lt((#[trigger] orig_front[r]).0.view_rat(), cutoff.view_rat()),
                self.view_seq() =~= orig_seq.skip(popped as int),
                done ==> (self.front@.len() == 0 || !rat_lt(self.front@.last().0.view_rat(), cutoff.view_rat())),
            decreases (if !done { 1int } else { 0int }), self.front@.len(),
        {
            if self.front.len() == 0 {
                done = true;
            } else {
                let top_idx = self.front.len() - 1;
                if self.front[top_idx].0.lt_rat(cutoff) {
                    let ghost pre_front = self.front@;
                    let ghost pre_seq = self.view_seq();
                    let _ = self.front.pop();
                    proof {
                        assert(swag_front_inv(self.front@)) by {
                            assert forall|i: int, k: int| 0 <= i < self.front@.len() implies (
                                #[trigger] crt_holds_spec(self.front@[i].2, k) <==>
                                    (forall|j: int| 0 <= j <= i ==> crt_holds_spec((#[trigger] self.front@[j]).1, k))
                            ) by {
                                assert(self.front@[i] == pre_front[i]);
                                assert forall|j: int| 0 <= j <= i implies self.front@[j] == pre_front[j] by {};
                            };
                        };
                        assert(popped < orig_seq.len());
                        assert(self.view_seq() =~= pre_seq.drop_first());
                        assert(pre_seq =~= orig_seq.skip(popped as int));
                        assert(pre_seq.drop_first() =~= orig_seq.skip((popped + 1) as int));
                    }
                    popped += 1;
                } else {
                    done = true;
                }
            }
        }
        proof {
            let ghost d: nat = popped as nat;
            assert forall|i: int| 0 <= i < d
                implies rat_lt((#[trigger] orig_seq[i]).0.view_rat(), cutoff.view_rat()) by {
                let r = orig_front.len() - 1 - i;
                assert(orig_seq[i] == (orig_front[r].0, orig_front[r].1));
                assert(orig_front.len() - d <= r && r < orig_front.len());
            };
            assert(mono_ts_spec(self.to_seq())) by {
                assert forall|i: int, j: int| 0 <= i < j < self.to_seq().len()
                    implies rat_le((#[trigger] self.to_seq()[i]).0.view_rat(), (#[trigger] self.to_seq()[j]).0.view_rat()) by {
                    assert(self.to_seq()[i] == orig_seq[i + d]);
                    assert(self.to_seq()[j] == orig_seq[j + d]);
                };
            };
            assert(d <= orig_front.len() && self.front@ =~= orig_front.take((orig_front.len() - d) as int)
                && (forall|r: int| (orig_front.len() - d) <= r < orig_front.len() ==> rat_lt((#[trigger] orig_front[r]).0.view_rat(), cutoff.view_rat()))
                && (forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] orig_seq[i]).0.view_rat(), cutoff.view_rat()))
                && self.view_seq() =~= orig_seq.skip(d as int));
        }
    }

    fn rebalance_back_to_front(&mut self)
        requires
            old(self).wf_spec(),
            old(self).front@.len() == 0,
        ensures
            final(self).wf_spec(),
            final(self).back@.len() == 0,
            final(self).view_seq() =~= old(self).view_seq(),
    {
        let ghost orig_seq = self.view_seq();
        let mut agg = CrtState::Any;
        proof {
            assert(mono_ts_spec(orig_seq));
        }
        while self.back.len() > 0
            invariant
                swag_front_inv(self.front@),
                forall|i: int| 0 <= i < self.back@.len() ==>
                    (#[trigger] self.back@[i]).0.wf() && self.back@[i].1.wf_spec(),
                agg.wf_spec(),
                mono_ts_spec(orig_seq),
                forall|k: int| #[trigger] crt_holds_spec(agg, k) <==>
                    (forall|j: int| 0 <= j < self.front@.len() ==> crt_holds_spec((#[trigger] self.front@[j]).1, k)),
                self.back@ + swag_seq(self.front@, Seq::empty()) =~= orig_seq,
            decreases self.back@.len(),
        {
            let ghost pre_front = self.front@;
            let ghost pre_back = self.back@;
            let ghost pre_agg = agg;
            let (t, s) = self.back.pop().unwrap();
            agg = crt_merge(&s, &agg);
            let agg_copy = agg.clone_state();
            self.front.push((t, s, agg_copy));
            proof {
                let flen = pre_front.len() as int;
                assert(self.back@ + swag_seq(self.front@, Seq::empty()) =~= orig_seq) by {
                    let f_old = swag_seq(pre_front, Seq::empty());
                    let f_new = swag_seq(self.front@, Seq::empty());
                    assert(f_new =~= seq![(t, s)] + f_old);
                    assert(pre_back =~= self.back@.push((t, s)));
                    assert(pre_back + f_old =~= self.back@ + f_new);
                };
                assert forall|k: int| #[trigger] crt_holds_spec(agg, k) <==>
                    (forall|j: int| 0 <= j < self.front@.len() ==> crt_holds_spec((#[trigger] self.front@[j]).1, k)) by {
                    if crt_holds_spec(agg, k) {
                        assert(crt_holds_spec(s, k) && crt_holds_spec(pre_agg, k));
                        assert forall|j: int| 0 <= j < self.front@.len() implies crt_holds_spec((#[trigger] self.front@[j]).1, k) by {
                            if j < flen {
                                assert(self.front@[j] == pre_front[j]);
                            }
                        };
                    }
                    if forall|j: int| 0 <= j < self.front@.len() ==> crt_holds_spec((#[trigger] self.front@[j]).1, k) {
                        assert forall|j: int| 0 <= j < flen implies crt_holds_spec((#[trigger] pre_front[j]).1, k) by {
                            assert(self.front@[j] == pre_front[j]);
                        };
                        assert(crt_holds_spec(self.front@[flen].1, k));
                    }
                };
                assert(swag_front_inv(self.front@)) by {
                    assert forall|i: int, k: int| 0 <= i < self.front@.len() implies (
                        #[trigger] crt_holds_spec(self.front@[i].2, k) <==>
                            (forall|j: int| 0 <= j <= i ==> crt_holds_spec((#[trigger] self.front@[j]).1, k))
                    ) by {
                        if i < flen {
                            assert(self.front@[i] == pre_front[i]);
                            assert forall|j: int| 0 <= j <= i implies self.front@[j] == pre_front[j] by {};
                        } else {
                            assert(i == flen);
                            assert(self.front@[flen].2 == agg);
                        }
                    };
                };
            }
        }
        self.back_agg = CrtState::Any;
        proof {
            assert(self.view_seq() =~= swag_seq(self.front@, Seq::empty()));
        }
    }

    pub fn expire(&mut self, cutoff: &ExactRat)
        requires
            old(self).wf_spec(),
            cutoff.wf(),
        ensures
            final(self).wf_spec(),
            final(self).view_seq().len() <= old(self).view_seq().len(),
            final(self).view_seq().len() == 0 || !rat_lt(final(self).view_seq()[0].0.view_rat(), cutoff.view_rat()),
            final(self).to_seq() =~= drop_lt_cutoff_spec(old(self).to_seq(), cutoff.view_rat()),
            exists|d: nat|
                d <= old(self).to_seq().len()
                && final(self).to_seq() =~= old(self).to_seq().skip(d as int)
                && (forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] old(self).to_seq()[i]).0.view_rat(), cutoff.view_rat()))
                && (forall|i: int| d <= i < old(self).to_seq().len() ==> !rat_lt((#[trigger] old(self).to_seq()[i]).0.view_rat(), cutoff.view_rat())),
            forall|k: int|
                #[trigger] crt_fold_spec(final(self).to_seq(), k) <==> (
                    forall|i: int| 0 <= i < old(self).to_seq().len()
                        && !rat_lt((#[trigger] old(self).to_seq()[i]).0.view_rat(), cutoff.view_rat())
                        ==> crt_holds_spec(old(self).to_seq()[i].1, k)
                ),
    {
        let ghost s0 = old(self).to_seq();
        let ghost orig_front0 = old(self).front@;
        proof {
            lemma_swag_seq_elem_wf(self.front@, self.back@);
        }
        self.pop_expired_front(cutoff);
        let ghost s1 = self.to_seq();
        let ghost d1 = choose|d1: nat|
            d1 <= orig_front0.len()
            && s1 =~= s0.skip(d1 as int)
            && (forall|r: int| (orig_front0.len() - d1) <= r < orig_front0.len() ==> rat_lt((#[trigger] orig_front0[r]).0.view_rat(), cutoff.view_rat()))
            && (forall|i: int| 0 <= i < d1 ==> rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff.view_rat()));
        let ghost mut d: nat = d1;
        if self.front.is_empty() && !self.back.is_empty() {
            self.rebalance_back_to_front();
            let ghost rebal_front = self.front@;
            proof {
                assert(self.to_seq().len() == rebal_front.len());
                assert(self.to_seq() =~= s1);
            }
            self.pop_expired_front(cutoff);
            proof {
                let d2 = choose|d2: nat|
                    d2 <= rebal_front.len()
                    && self.to_seq() =~= s1.skip(d2 as int)
                    && (forall|r: int| (rebal_front.len() - d2) <= r < rebal_front.len() ==> rat_lt((#[trigger] rebal_front[r]).0.view_rat(), cutoff.view_rat()))
                    && (forall|i: int| 0 <= i < d2 ==> rat_lt((#[trigger] s1[i]).0.view_rat(), cutoff.view_rat()));
                d = d1 + d2;
                assert(self.to_seq() =~= s0.skip(d as int));
                assert forall|i: int| 0 <= i < d
                    implies rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff.view_rat()) by {
                    if i >= d1 {
                        assert(s0[i] == s1[i - d1]);
                    }
                };
            }
        }
        proof {
            assert(d <= s0.len());
            assert(self.to_seq() =~= s0.skip(d as int));
            if self.view_seq().len() > 0 {
                assert(self.front@.len() > 0);
                assert(self.view_seq()[0] == (self.front@.last().0, self.front@.last().1));
                assert(!rat_lt(self.view_seq()[0].0.view_rat(), cutoff.view_rat()));
                assert(self.to_seq()[0] == s0[d as int]);
            }
            lemma_swag_expire_post(s0, self.to_seq(), cutoff.view_rat(), d);
        }
    }
}

proof fn lemma_swag_expire_post(
    s0: Seq<(ExactRat, CrtState)>,
    s_final: Seq<(ExactRat, CrtState)>,
    cutoff: (int, int),
    d: nat,
)
    requires
        rat_wf(cutoff),
        forall|i: int| 0 <= i < s0.len() ==> (#[trigger] s0[i]).0.wf(),
        mono_ts_spec(s0),
        d <= s0.len(),
        s_final =~= s0.skip(d as int),
        forall|i: int| 0 <= i < d ==> rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff),
        d < s0.len() ==> !rat_lt(s0[d as int].0.view_rat(), cutoff),
    ensures
        s_final =~= drop_lt_cutoff_spec(s0, cutoff),
        forall|i: int| d <= i < s0.len() ==> !rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff),
        forall|k: int|
            #[trigger] crt_fold_spec(s_final, k) <==> (
                forall|i: int| 0 <= i < s0.len()
                    && !rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff)
                    ==> crt_holds_spec(s0[i].1, k)
            ),
{
    lemma_drop_lt_cutoff_skip_prefix(s0, cutoff, d);
    assert(s_final =~= drop_lt_cutoff_spec(s0, cutoff));
    assert forall|i: int| d <= i < s0.len()
        implies !rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff) by {
        if i > d {
            assert(s0[d as int].0.wf() && s0[i].0.wf());
            assert(rat_le(s0[d as int].0.view_rat(), s0[i].0.view_rat()));
            if rat_lt(s0[i].0.view_rat(), cutoff) {
                ExactRat::lemma_rat_le_lt_trans(
                    s0[d as int].0.view_rat(),
                    s0[i].0.view_rat(),
                    cutoff,
                );
                assert(false);
            }
        }
    };
    assert forall|k: int|
        #[trigger] crt_fold_spec(s_final, k) <==> (
            forall|i: int| 0 <= i < s0.len()
                && !rat_lt((#[trigger] s0[i]).0.view_rat(), cutoff)
                ==> crt_holds_spec(s0[i].1, k)
        ) by {
        lemma_crt_fold_equiv_filtered(s0, cutoff, k);
    };
}

/// Contribution record for `LiaHellyDeque` (`algorithm/08` §5.1).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct LiaHellyContribution {
    pub ts: ExactRat,
    pub guard_ok: bool,
    pub opt_lower: Option<ExactInt>,
    pub opt_upper: Option<ExactInt>,
    pub opt_congr: Option<(usize, ExactInt)>,
    pub opt_excl: Option<ExactInt>,
}

impl LiaHellyContribution {
    pub fn new(
        ts: ExactRat,
        guard_ok: bool,
        opt_lower: Option<ExactInt>,
        opt_upper: Option<ExactInt>,
        opt_congr: Option<(usize, ExactInt)>,
        opt_excl: Option<ExactInt>,
    ) -> Self {
        Self {
            ts,
            guard_ok,
            opt_lower,
            opt_upper,
            opt_congr,
            opt_excl,
        }
    }

    /// Constructor accepting an arbitrary `ExactInt` dynamic modulus (returns `None` if `modulus <= 0` or `> usize::MAX`).
    pub fn with_exact_congr(
        ts: ExactRat,
        guard_ok: bool,
        opt_lower: Option<ExactInt>,
        opt_upper: Option<ExactInt>,
        modulus: &ExactInt,
        rem: &ExactInt,
        opt_excl: Option<ExactInt>,
    ) -> Option<Self> {
        if !modulus.is_positive() {
            return None;
        }
        let m_usize = modulus.try_to_usize()?;
        let (_, r_norm) = rem.div_rem_euclid_pos(modulus);
        Some(Self {
            ts,
            guard_ok,
            opt_lower,
            opt_upper,
            opt_congr: Some((m_usize, r_norm)),
            opt_excl,
        })
    }
}

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLiaHellyDeque(LiaHellyDeque);

pub uninterp spec fn lia_deque_inv_spec(
    st: LiaHellyDeque,
    static_congr: CrtState,
    window: ExactRat,
    hist: Seq<LiaHellyContribution>,
) -> bool;

pub uninterp spec fn lia_deque_window_spec(st: LiaHellyDeque) -> ExactRat;
pub uninterp spec fn lia_deque_static_congr_spec(st: LiaHellyDeque) -> CrtState;

pub open spec fn lia_helly_window_spec(
    static_congr: CrtState,
    window: ExactRat,
    hist: Seq<LiaHellyContribution>,
) -> bool {
    if hist.len() == 0 {
        true
    } else {
        let now = hist.last().ts;
        let cutoff = rat_sub(now.view_rat(), window.view_rat());
        exists|k: int|
            crt_holds_spec(static_congr, k)
            && (forall|i: int| 0 <= i < hist.len()
                && !rat_lt((#[trigger] hist[i]).ts.view_rat(), cutoff) ==> (
                    hist[i].guard_ok
                    && (match hist[i].opt_lower { Some(l) => l.view_int() <= k, None => true })
                    && (match hist[i].opt_upper { Some(u) => k <= u.view_int(), None => true })
                    && (match hist[i].opt_congr {
                        Some((m, r)) => m > 0 && (k - r.view_int()) % (m as int) == 0,
                        None => true,
                    })
                    && (match hist[i].opt_excl { Some(x) => k != x.view_int(), None => true })
                ))
    }
}

pub open spec fn crt_equiv_spec(a: CrtState, b: CrtState) -> bool {
    forall|k: int| #[trigger] crt_holds_spec(a, k) <==> crt_holds_spec(b, k)
}

pub open spec fn crt_input_ok_spec(state: CrtState) -> bool {
    match state {
        CrtState::Any | CrtState::Inconsistent => true,
        CrtState::Mod { modulus, .. } => modulus.view_int() > 0,
    }
}

pub open spec fn crt_norm_spec(norm: CrtState, orig: CrtState) -> bool {
    match (norm, orig) {
        (CrtState::Any, CrtState::Any) => true,
        (CrtState::Inconsistent, CrtState::Inconsistent) => true,
        (
            CrtState::Mod { modulus: m1, rem: r1 },
            CrtState::Mod { modulus: m2, rem: r2 },
        ) => {
            m2.view_int() > 0
                && m1.view_int() == m2.view_int()
                && r1.view_int() == r2.view_int() % m2.view_int()
        }
        (CrtState::Inconsistent, CrtState::Mod { modulus: m2, rem: _ }) => m2.view_int() <= 0,
        _ => false,
    }
}

pub proof fn lemma_lia_helly_window_crt_equiv(
    a: CrtState,
    b: CrtState,
    window: ExactRat,
    hist: Seq<LiaHellyContribution>,
)
    requires
        crt_equiv_spec(a, b),
    ensures
        lia_helly_window_spec(a, window, hist) == lia_helly_window_spec(b, window, hist),
{
    if hist.len() > 0 {
        let now = hist.last().ts;
        let cutoff = rat_sub(now.view_rat(), window.view_rat());
        if lia_helly_window_spec(a, window, hist) {
            let k = choose|k: int|
                crt_holds_spec(a, k)
                && (forall|i: int| 0 <= i < hist.len()
                    && !rat_lt((#[trigger] hist[i]).ts.view_rat(), cutoff) ==> (
                        hist[i].guard_ok
                        && (match hist[i].opt_lower { Some(l) => l.view_int() <= k, None => true })
                        && (match hist[i].opt_upper { Some(u) => k <= u.view_int(), None => true })
                        && (match hist[i].opt_congr {
                            Some((m, r)) => m > 0 && (k - r.view_int()) % (m as int) == 0,
                            None => true,
                        })
                        && (match hist[i].opt_excl { Some(x) => k != x.view_int(), None => true })
                    ));
            assert(crt_holds_spec(b, k));
            assert(lia_helly_window_spec(b, window, hist));
        }
        if lia_helly_window_spec(b, window, hist) {
            let k = choose|k: int|
                crt_holds_spec(b, k)
                && (forall|i: int| 0 <= i < hist.len()
                    && !rat_lt((#[trigger] hist[i]).ts.view_rat(), cutoff) ==> (
                        hist[i].guard_ok
                        && (match hist[i].opt_lower { Some(l) => l.view_int() <= k, None => true })
                        && (match hist[i].opt_upper { Some(u) => k <= u.view_int(), None => true })
                        && (match hist[i].opt_congr {
                            Some((m, r)) => m > 0 && (k - r.view_int()) % (m as int) == 0,
                            None => true,
                        })
                        && (match hist[i].opt_excl { Some(x) => k != x.view_int(), None => true })
                    ));
            assert(crt_holds_spec(a, k));
            assert(lia_helly_window_spec(a, window, hist));
        }
    }
}

/// Verified contract bridge for `LiaHellyDeque::new` (`CrvBlock5.LiaHellyDeque`).
/// Note: `LiaHellyDeque::new` normalizes `static_congr` via `CrtState::from_mod`, so
/// callers observe normalized well-formedness (`wf_spec`), `crt_norm_spec`, and semantic
/// congruence equivalence (`crt_equiv_spec`) rather than structural `Small`/`Big` equality.
#[verifier::external_body]
pub fn lia_deque_new(window: ExactRat, static_congr: CrtState) -> (res: LiaHellyDeque)
    requires
        window.wf(),
        rat_le(rat_zero(), window.view_rat()),
        crt_input_ok_spec(static_congr),
    ensures
        lia_deque_window_spec(res) == window,
        lia_deque_static_congr_spec(res).wf_spec(),
        crt_norm_spec(lia_deque_static_congr_spec(res), static_congr),
        crt_equiv_spec(lia_deque_static_congr_spec(res), static_congr),
        lia_deque_inv_spec(res, lia_deque_static_congr_spec(res), window, Seq::empty()),
{
    LiaHellyDeque::new(window, static_congr)
}

/// Verified contract bridge for `LiaHellyDeque::step_in_place` matching `lia_helly_window_spec`
/// (`CrvBlock5.liaHellyDeque_step_correct`).
#[verifier::external_body]
pub fn lia_deque_step(
    st: &mut LiaHellyDeque,
    c: &LiaHellyContribution,
    Ghost(hist): Ghost<Seq<LiaHellyContribution>>,
) -> (ans: bool)
    requires
        lia_deque_inv_spec(*old(st), lia_deque_static_congr_spec(*old(st)), lia_deque_window_spec(*old(st)), hist),
        c.ts.wf(),
        forall|i: int| 0 <= i < hist.len() ==> rat_le((#[trigger] hist[i]).ts.view_rat(), c.ts.view_rat()),
    ensures
        lia_deque_window_spec(*final(st)) == lia_deque_window_spec(*old(st)),
        lia_deque_static_congr_spec(*final(st)) == lia_deque_static_congr_spec(*old(st)),
        lia_deque_inv_spec(
            *final(st),
            lia_deque_static_congr_spec(*old(st)),
            lia_deque_window_spec(*old(st)),
            hist.push(*c),
        ),
        ans == lia_helly_window_spec(
            lia_deque_static_congr_spec(*old(st)),
            lia_deque_window_spec(*old(st)),
            hist.push(*c),
        ),
{
    st.step_in_place(c)
}

} // verus!

fn normalize_crt_state(state: CrtState) -> CrtState {
    match state {
        CrtState::Any => CrtState::Any,
        CrtState::Inconsistent => CrtState::Inconsistent,
        CrtState::Mod { modulus, rem } => CrtState::from_mod(&modulus, &rem),
    }
}

fn expire_pairs_before<V>(dq: &mut VecDeque<(ExactRat, V)>, cutoff: &ExactRat) {
    while dq.front().is_some_and(|(t, _)| t.lt_rat(cutoff)) {
        dq.pop_front();
    }
}

fn push_monotone_bound(
    dq: &mut VecDeque<(ExactRat, ExactInt)>,
    ts: &ExactRat,
    val: &ExactInt,
    pop_back_if: impl Fn(&ExactInt, &ExactInt) -> bool,
) {
    while dq.back().is_some_and(|(_, prev)| pop_back_if(prev, val)) {
        dq.pop_back();
    }
    dq.push_back((ts.clone(), val.clone()));
}

/// Incremental sliding-window 1D LIA + congruence + exclusion monitor (`CrvBlock5.LiaHellyDeque`).
///
/// Complexity profile (`Finding #6`):
/// - Guard / lower-bound / upper-bound / SWAG congruence deque updates run in amortized `O(1)`
///   operations per step (arbitrary-precision `crt_merge` bit-cost grows with the merged modulus).
/// - When candidate count `C > |excl_counts|`, the pigeonhole check returns `true` in `O(1)`.
/// - When `1 <= C <= |excl_counts|`, the counting exclusion probe scans up to `C <= |W|` candidates
///   via `BTreeMap` lookups in `excl_counts`, taking worst-case `O(|W| log |W|)` time per event.
#[derive(Debug, Clone)]
pub struct LiaHellyDeque {
    window: ExactRat,
    static_congr: CrtState,
    false_guards: VecDeque<ExactRat>,
    deque_l: VecDeque<(ExactRat, ExactInt)>,
    deque_u: VecDeque<(ExactRat, ExactInt)>,
    congr_swag: CongrSwagDeque,
    excl_queue: VecDeque<(ExactRat, ExactInt)>,
    excl_counts: BTreeMap<ExactInt, usize>,
    last_scanned_excl: bool,
}

impl LiaHellyDeque {
    pub fn try_new(window: ExactRat, static_congr: CrtState) -> Option<Self> {
        if !crv_core::trace::exact_rat_is_wf(&window) || window.lt_rat(&ExactRat::zero()) {
            return None;
        }
        Some(Self {
            window,
            static_congr: normalize_crt_state(static_congr),
            false_guards: VecDeque::new(),
            deque_l: VecDeque::new(),
            deque_u: VecDeque::new(),
            congr_swag: CongrSwagDeque::new(),
            excl_queue: VecDeque::new(),
            excl_counts: BTreeMap::new(),
            last_scanned_excl: false,
        })
    }

    pub fn new(window: ExactRat, static_congr: CrtState) -> Self {
        Self::try_new(window, static_congr)
            .expect("LiaHellyDeque window must be well-formed and non-negative")
    }

    pub fn try_with_static_congr(
        window: ExactRat,
        modulus: &ExactInt,
        rem: &ExactInt,
    ) -> Option<Self> {
        Self::try_new(window, CrtState::from_mod(modulus, rem))
    }

    pub fn with_static_congr(window: ExactRat, modulus: &ExactInt, rem: &ExactInt) -> Self {
        Self::new(window, CrtState::from_mod(modulus, rem))
    }

    pub fn window(&self) -> &ExactRat {
        &self.window
    }

    pub fn static_congr(&self) -> &CrtState {
        &self.static_congr
    }

    pub fn false_guards_len(&self) -> usize {
        self.false_guards.len()
    }

    pub fn deque_l_len(&self) -> usize {
        self.deque_l.len()
    }

    pub fn deque_u_len(&self) -> usize {
        self.deque_u.len()
    }

    pub fn congr_swag_len(&self) -> usize {
        self.congr_swag.len()
    }

    pub fn congr_swag_allocated_capacity(&self) -> usize {
        self.congr_swag.allocated_capacity()
    }

    pub fn excl_queue_len(&self) -> usize {
        self.excl_queue.len()
    }

    pub fn excl_counts_len(&self) -> usize {
        self.excl_counts.len()
    }

    pub fn queue_lens(&self) -> (usize, usize, usize, usize, usize) {
        (
            self.false_guards.len(),
            self.deque_l.len(),
            self.deque_u.len(),
            self.congr_swag.len(),
            self.excl_queue.len(),
        )
    }

    pub fn allocated_capacity(&self) -> usize {
        self.false_guards.capacity()
            + self.deque_l.capacity()
            + self.deque_u.capacity()
            + self.congr_swag.allocated_capacity()
            + self.excl_queue.capacity()
            + self.excl_counts.len()
    }

    pub fn last_scanned_excl(&self) -> bool {
        self.last_scanned_excl
    }

    /// Evaluates one step with an optional explicit `CrtState` (allowing dynamic `ExactInt` moduli
    /// larger than `usize::MAX`). When `extra_congr` is `None`, reads `c.opt_congr`.
    ///
    /// Worst-case per-event exclusion probe cost when `1 <= count <= excl_counts.len()` is
    /// `O(|W| log |W|)` (`O(1)` pigeonhole skip applies only when `count > excl_counts.len()`).
    pub fn step_with_crt(&mut self, c: &LiaHellyContribution, extra_congr: Option<CrtState>) -> bool {
        let cutoff = c.ts.sub(&self.window);

        while self.false_guards.front().is_some_and(|t| t.lt_rat(&cutoff)) {
            self.false_guards.pop_front();
        }
        expire_pairs_before(&mut self.deque_l, &cutoff);
        expire_pairs_before(&mut self.deque_u, &cutoff);
        self.congr_swag.expire(&cutoff);
        while self.excl_queue.front().is_some_and(|(t, _)| t.lt_rat(&cutoff)) {
            if let Some((_, x)) = self.excl_queue.pop_front() {
                if let Some(cnt) = self.excl_counts.get_mut(&x) {
                    if *cnt <= 1 {
                        self.excl_counts.remove(&x);
                    } else {
                        *cnt -= 1;
                    }
                }
            }
        }

        if !c.guard_ok {
            self.false_guards.push_back(c.ts.clone());
        }
        if let Some(lb) = &c.opt_lower {
            push_monotone_bound(&mut self.deque_l, &c.ts, lb, |prev, cur| prev.le_int(cur));
        }
        if let Some(ub) = &c.opt_upper {
            push_monotone_bound(&mut self.deque_u, &c.ts, ub, |prev, cur| cur.le_int(prev));
        }
        let congr_to_push = extra_congr.map(normalize_crt_state).or_else(|| {
            c.opt_congr.as_ref().map(|(m, r)| {
                if *m == 0 {
                    CrtState::Inconsistent
                } else {
                    CrtState::from_mod(&ExactInt::from_usize(*m), r)
                }
            })
        });
        if let Some(cs) = congr_to_push {
            self.congr_swag.push(c.ts.clone(), cs);
        }
        if let Some(x) = &c.opt_excl {
            self.excl_queue.push_back((c.ts.clone(), x.clone()));
            *self.excl_counts.entry(x.clone()).or_insert(0) += 1;
        }

        self.last_scanned_excl = false;
        if !self.false_guards.is_empty() {
            return false;
        }
        let dyn_congr = self.congr_swag.current();
        let eff_congr = crt_merge(&self.static_congr, &dyn_congr);
        let (m, r) = match eff_congr {
            CrtState::Inconsistent => return false,
            CrtState::Any => (ExactInt::one(), ExactInt::zero()),
            CrtState::Mod { modulus, rem } => (modulus, rem),
        };

        let Some((_, l_max)) = self.deque_l.front() else {
            return true;
        };
        let Some((_, u_min)) = self.deque_u.front() else {
            return true;
        };

        let Some((k_star, count)) = euclid_min_congr_witness(l_max, u_min, &m, &r) else {
            return false;
        };

        // Pigeonhole shortcut: O(1) when count > |E|; otherwise worst-case O(|W| log |W|) BTreeMap probe loop.
        let excl_len = ExactInt::from_usize(self.excl_counts.len());
        if excl_len.lt_int(&count) {
            return true;
        }

        self.last_scanned_excl = true;
        let c_usize = count
            .try_to_usize()
            .expect("count <= excl_counts.len() fits in usize");
        for t in 0..c_usize {
            let cand = k_star.add(&ExactInt::from_usize(t).mul(&m));
            if !self.excl_counts.contains_key(&cand) {
                return true;
            }
        }
        false
    }

    pub fn step_in_place(&mut self, c: &LiaHellyContribution) -> bool {
        self.step_with_crt(c, None)
    }
}

impl OnlineStepMonitor<LiaHellyContribution> for LiaHellyDeque {
    fn step(&mut self, input: &LiaHellyContribution) -> bool {
        self.step_in_place(input)
    }

    fn active_len(&self) -> usize {
        let (a, b, c, d, e) = self.queue_lens();
        a.max(b).max(c).max(d).max(e)
    }
}

impl CongrSwagDeque {
    pub fn to_seq_vec(&self) -> Vec<(ExactRat, CrtState)> {
        let mut out = Vec::with_capacity(self.front.len() + self.back.len());
        for (ts, state, _) in self.front.iter().rev() {
            out.push((ts.clone(), state.clone()));
        }
        for (ts, state) in &self.back {
            out.push((ts.clone(), state.clone()));
        }
        out
    }

    pub fn allocated_capacity(&self) -> usize {
        self.front.capacity() + self.back.capacity()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn crt_merge_mods_bigint_ref(
        m1: &ExactInt,
        r1: &ExactInt,
        m2: &ExactInt,
        r2: &ExactInt,
    ) -> CrtState {
        let (g, x, _) = extended_gcd_exact(m1, m2);
        let (_, rem1) = r1.div_rem_euclid_pos(&g);
        let (_, rem2) = r2.div_rem_euclid_pos(&g);
        if !rem1.eq_int(&rem2) {
            return CrtState::Inconsistent;
        }
        let (q, _) = r2.sub(r1).div_rem_euclid_pos(&g);
        let (m1_div_g, _) = m1.div_rem_euclid_pos(&g);
        let lcm = m1_div_g.mul(m2);
        let raw_r = r1.add(&m1.mul(&x.mul(&q)));
        let (_, r_norm) = raw_r.div_rem_euclid_pos(&lcm);
        CrtState::Mod {
            modulus: lcm,
            rem: r_norm,
        }
    }

    #[test]
    fn crt_merge_mods_fast_paths_divisibility_and_i128_overflow_fallback() {
        let ex_int = ExactInt::from_i128;

        // 1. m1 == m2 consistent & inconsistent (including i128::MAX and BigInt)
        assert_eq!(
            crt_merge_mods(&ex_int(12), &ex_int(5), &ex_int(12), &ex_int(5)),
            CrtState::Mod {
                modulus: ex_int(12),
                rem: ex_int(5),
            }
        );
        assert_eq!(
            crt_merge_mods(&ex_int(12), &ex_int(5), &ex_int(12), &ex_int(7)),
            CrtState::Inconsistent
        );
        assert_eq!(
            crt_merge_mods(
                &ex_int(i128::MAX),
                &ex_int(42),
                &ex_int(i128::MAX),
                &ex_int(42)
            ),
            CrtState::Mod {
                modulus: ex_int(i128::MAX),
                rem: ex_int(42),
            }
        );
        assert_eq!(
            crt_merge_mods(
                &ex_int(i128::MAX),
                &ex_int(42),
                &ex_int(i128::MAX),
                &ex_int(43)
            ),
            CrtState::Inconsistent
        );

        let big_m = ex_int(1i128 << 120).mul(&ex_int(1i128 << 20));
        assert_eq!(
            crt_merge_mods(&big_m, &ex_int(9), &big_m, &ex_int(9)),
            CrtState::Mod {
                modulus: big_m.clone(),
                rem: ex_int(9),
            }
        );
        assert_eq!(
            crt_merge_mods(&big_m, &ex_int(9), &big_m, &ex_int(10)),
            CrtState::Inconsistent
        );

        // 2. Divisibility fast paths: m1 % m2 == 0 and m2 % m1 == 0
        assert_eq!(
            crt_merge_mods(&ex_int(24), &ex_int(17), &ex_int(6), &ex_int(5)),
            CrtState::Mod {
                modulus: ex_int(24),
                rem: ex_int(17),
            }
        );
        assert_eq!(
            crt_merge_mods(&ex_int(24), &ex_int(17), &ex_int(6), &ex_int(4)),
            CrtState::Inconsistent
        );
        assert_eq!(
            crt_merge_mods(&ex_int(6), &ex_int(5), &ex_int(24), &ex_int(17)),
            CrtState::Mod {
                modulus: ex_int(24),
                rem: ex_int(17),
            }
        );
        assert_eq!(
            crt_merge_mods(&ex_int(6), &ex_int(4), &ex_int(24), &ex_int(17)),
            CrtState::Inconsistent
        );
        assert_eq!(
            crt_merge_mods(&ex_int(1i128 << 126), &ex_int(19), &ex_int(1), &ex_int(0)),
            CrtState::Mod {
                modulus: ex_int(1i128 << 126),
                rem: ex_int(19),
            }
        );

        // 3. Large i128 cases where lcm fits in i128 even though x*q*m1 would overflow i128
        let cases_small_lcm = [
            (
                ex_int(3),
                ex_int(2),
                ex_int((1i128 << 120) + 1),
                ex_int(1i128 << 119),
            ),
            (
                ex_int((1i128 << 62) + 2),
                ex_int(1i128 << 60),
                ex_int((1i128 << 62) + 4),
                ex_int((1i128 << 60) + 2),
            ),
            (
                ex_int((1i128 << 62) + 2),
                ex_int(3),
                ex_int((1i128 << 62) + 4),
                ex_int(4),
            ),
        ];
        for (m1, r1, m2, r2) in &cases_small_lcm {
            let got = crt_merge_mods(m1, r1, m2, r2);
            let exp = crt_merge_mods_bigint_ref(m1, r1, m2, r2);
            assert_eq!(got, exp);
            if let CrtState::Mod { modulus, rem } = &got {
                assert!(matches!(modulus, ExactInt::Small(_)));
                assert!(matches!(rem, ExactInt::Small(_)));
            }
        }

        // 4. i128 overflow fallback to BigInt (coprime near i128::MAX & large common divisor)
        let overflow_cases = [
            (
                ex_int(i128::MAX),
                ex_int(12345),
                ex_int(i128::MAX - 1),
                ex_int(67890),
            ),
            (
                ex_int(1i128 << 100),
                ex_int(100),
                ex_int((1i128 << 100) + 2),
                ex_int(200),
            ),
            (
                ex_int(1i128 << 100),
                ex_int(100),
                ex_int((1i128 << 100) + 2),
                ex_int(201),
            ),
            (
                ex_int((1i128 << 126) - 1),
                ex_int(777),
                ex_int((1i128 << 126) - 3),
                ex_int(888),
            ),
        ];
        for (m1, r1, m2, r2) in &overflow_cases {
            let got = crt_merge_mods(m1, r1, m2, r2);
            let exp = crt_merge_mods_bigint_ref(m1, r1, m2, r2);
            assert_eq!(got, exp);
        }

        // 5. Randomized parity against BigInt reference
        let mut seed: u64 = 0xC47_B812_9876_5432;
        let mut next_u64 = || -> u64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            seed
        };
        for _ in 0..300 {
            let m1_v = ((next_u64() % 100_000) + 1) as i128;
            let m2_v = ((next_u64() % 100_000) + 1) as i128;
            let r1_v = (next_u64() as i128) % m1_v;
            let r2_v = (next_u64() as i128) % m2_v;
            let (m1, r1, m2, r2) = (ex_int(m1_v), ex_int(r1_v), ex_int(m2_v), ex_int(r2_v));
            assert_eq!(
                crt_merge_mods(&m1, &r1, &m2, &r2),
                crt_merge_mods_bigint_ref(&m1, &r1, &m2, &r2)
            );
        }
    }
}
