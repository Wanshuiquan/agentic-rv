//! Exact rational arithmetic (`ExactRat`): normalized `i128` fast path with
//! overflow-safe promotion to arbitrary-precision `num_rational::BigRational`.
//!
//! Corresponds to `ℚ` in `crv-lean/` and Section 4 of `algorithm/02-parallel-and-online-algorithms.md`.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use vstd::prelude::*;

use crate::int_num::SignedLimbs;

/// The immutable num-rational backend. Its arithmetic remains at the
/// existing trusted boundary; the Verus view uses actual signed limbs.

/// Construct a big value via the original tuple-style call syntax. Preserve
/// raw numerator and denominator values, including malformed denominators.
#[allow(non_snake_case)]
pub fn BigRat(value: BigRational) -> BigRat {
    fn digits(value: &BigInt) -> SignedLimbs {
        let (sign, digits) = value.to_u32_digits();
        SignedLimbs::from_digits(sign == num_bigint::Sign::Minus, digits)
    }
    let numerator = digits(value.numer());
    let denominator = digits(value.denom());
    BigRat {
        inner: Box::new(BigRatData { raw: (value,), numerator, denominator }),
    }
}

impl std::ops::Deref for BigRat {
    type Target = (BigRational,);

    fn deref(&self) -> &Self::Target {
        &self.inner.raw
    }
}

impl Clone for BigRat {
    fn clone(&self) -> Self {
        Self {
            inner: Box::new(BigRatData {
                raw: (self.0.clone(),),
                numerator: self.inner.numerator.clone(),
                denominator: self.inner.denominator.clone(),
            }),
        }
    }
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("BigRat").field(&self.0).finish()
    }
}

impl PartialEq for BigRat {
    fn eq(&self, rhs: &Self) -> bool {
        self.0.eq(&rhs.0)
    }
}

impl Eq for BigRat {}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

impl Ord for BigRat {
    fn cmp(&self, rhs: &Self) -> Ordering {
        self.0.cmp(&rhs.0)
    }
}

impl std::hash::Hash for BigRat {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl BigRat {
    pub fn from_i128_pair(num: i128, den: i128) -> Self {
        assert!(den != 0, "denominator must be non-zero");
        BigRat(BigRational::new(BigInt::from(num), BigInt::from(den)))
    }

    pub fn num_bigint(&self) -> &BigInt {
        self.0.numer()
    }

    pub fn den_bigint(&self) -> &BigInt {
        self.0.denom()
    }

    pub fn to_small_if_fits(&self) -> Option<(i128, i128)> {
        let n = self.0.numer().to_i128()?;
        let d = self.0.denom().to_i128()?;
        if d > 0 { Some((n, d)) } else { None }
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn normalize_i128(num: i128, den: i128) -> ExactRat {
    assert!(den != 0, "ExactRat denominator cannot be zero");
    if num == 0 {
        return ExactRat::Small { num: 0, den: 1 };
    }
    let sign_neg = (num < 0) ^ (den < 0);
    let abs_n = num.unsigned_abs();
    let abs_d = den.unsigned_abs();
    let g = gcd_u128(abs_n, abs_d);
    let rn = abs_n / g;
    let rd = abs_d / g;
    if rd <= i128::MAX as u128 {
        let signed_n = if sign_neg {
            if rn == (i128::MAX as u128) + 1 {
                Some(i128::MIN)
            } else if rn <= i128::MAX as u128 {
                Some(-(rn as i128))
            } else {
                None
            }
        } else if rn <= i128::MAX as u128 {
            Some(rn as i128)
        } else {
            None
        };
        if let Some(sn) = signed_n {
            return ExactRat::Small {
                num: sn,
                den: rd as i128,
            };
        }
    }
    ExactRat::Big(BigRat(BigRational::new(BigInt::from(num), BigInt::from(den))))
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExBigRatio<T>(num_rational::Ratio<T>);

struct BigRatData {
    raw: (BigRational,),
    numerator: SignedLimbs,
    denominator: SignedLimbs,
}

pub struct BigRat {
    inner: Box<BigRatData>,
}

pub open spec fn big_rat_view(b: BigRat) -> (int, int) {
    b.value_spec()
}

impl BigRat {
    pub closed spec fn value_spec(&self) -> (int, int) {
        (self.inner.numerator.value(), self.inner.denominator.value())
    }

    pub fn den_is_positive(&self) -> (b: bool)
        ensures
            b <==> (self.value_spec().1 > 0),
    {
        self.inner.denominator.is_positive()
    }

    fn numer_is_zero(&self) -> (b: bool)
        ensures
            b <==> (self.value_spec().0 == 0),
    {
        self.inner.numerator.is_zero()
    }

    fn numer_is_positive(&self) -> (b: bool)
        ensures
            b <==> (self.value_spec().0 > 0),
    {
        self.inner.numerator.is_positive()
    }
}

pub open spec fn rat_wf(r: (int, int)) -> bool {
    r.1 > 0
}

pub open spec fn rat_eq(a: (int, int), b: (int, int)) -> bool {
    a.0 * b.1 == b.0 * a.1
}

pub open spec fn rat_lt(a: (int, int), b: (int, int)) -> bool {
    a.0 * b.1 < b.0 * a.1
}

pub open spec fn rat_le(a: (int, int), b: (int, int)) -> bool {
    a.0 * b.1 <= b.0 * a.1
}

pub open spec fn rat_add(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.1 + b.0 * a.1, a.1 * b.1)
}

pub open spec fn rat_sub(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.1 - b.0 * a.1, a.1 * b.1)
}

pub open spec fn rat_mul(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.0, a.1 * b.1)
}

pub open spec fn rat_neg(a: (int, int)) -> (int, int) {
    (-a.0, a.1)
}

pub open spec fn rat_mid(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.1 + b.0 * a.1, 2 * a.1 * b.1)
}

pub open spec fn rat_zero() -> (int, int) {
    (0, 1)
}

#[derive(Debug, Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum ExactRat {
    Small { num: i128, den: i128 },
    Big(BigRat),
}

impl ExactRat {
    pub open spec fn view_rat(&self) -> (int, int) {
        match *self {
            ExactRat::Small { num, den } => (num as int, den as int),
            ExactRat::Big(b) => big_rat_view(b),
        }
    }

    pub open spec fn wf(&self) -> bool {
        match *self {
            ExactRat::Small { num: _, den } => den > 0,
            ExactRat::Big(b) => big_rat_view(b).1 > 0,
        }
    }

    #[verifier::external_body]
    pub fn clone_rat(&self) -> (res: Self)
        ensures
            res == *self,
    {
        self.clone()
    }

    pub fn from_i64(n: i64) -> (res: Self)
        ensures
            res.wf(),
            res.view_rat() == (n as int, 1int),
            rat_eq(res.view_rat(), (n as int, 1)),
    {
        ExactRat::Small { num: n as i128, den: 1 }
    }

    pub fn from_i128(n: i128) -> (res: Self)
        ensures
            res.wf(),
            res.view_rat() == (n as int, 1int),
            rat_eq(res.view_rat(), (n as int, 1)),
    {
        ExactRat::Small { num: n, den: 1 }
    }

    #[verifier::external_body]
    pub fn new(num: i128, den: i128) -> (res: Self)
        requires
            den != 0,
        ensures
            res.wf(),
            den > 0 ==> rat_eq(res.view_rat(), (num as int, den as int)),
            den < 0 ==> rat_eq(res.view_rat(), (-(num as int), -(den as int))),
    {
        normalize_i128(num, den)
    }

    pub fn zero() -> (res: Self)
        ensures
            res.wf(),
            res.view_rat() == rat_zero(),
            rat_eq(res.view_rat(), rat_zero()),
    {
        ExactRat::Small { num: 0, den: 1 }
    }

    pub fn one() -> (res: Self)
        ensures
            res.wf(),
            res.view_rat() == (1int, 1int),
            rat_eq(res.view_rat(), (1, 1)),
    {
        ExactRat::Small { num: 1, den: 1 }
    }

    pub fn is_zero(&self) -> (b: bool)
        requires
            self.wf(),
        ensures
            b == rat_eq(self.view_rat(), rat_zero()),
    {
        match self {
            ExactRat::Small { num, den } => *den > 0 && *num == 0,
            ExactRat::Big(r) => r.den_is_positive() && r.numer_is_zero(),
        }
    }

    pub fn is_positive(&self) -> (b: bool)
        requires
            self.wf(),
        ensures
            b == rat_lt(rat_zero(), self.view_rat()),
    {
        match self {
            ExactRat::Small { num, den } => *den > 0 && *num > 0,
            ExactRat::Big(r) => r.den_is_positive() && r.numer_is_positive(),
        }
    }

    #[verifier::external_body]
    pub fn neg(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_neg(self.view_rat())),
    {
        match self {
            ExactRat::Small { num, den } => {
                if let Some(nn) = num.checked_neg() {
                    ExactRat::Small { num: nn, den: *den }
                } else {
                    ExactRat::Big(BigRat(-self.to_big_rational()))
                }
            }
            ExactRat::Big(r) => {
                let negated = BigRat(-r.0.clone());
                if let Some((n, d)) = negated.to_small_if_fits() {
                    ExactRat::Small { num: n, den: d }
                } else {
                    ExactRat::Big(negated)
                }
            }
        }
    }

    #[verifier::external_body]
    pub fn add(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_add(self.view_rat(), rhs.view_rat())),
    {
        match (self, rhs) {
            (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) => {
                if *d1 == *d2 {
                    if let Some(sum) = n1.checked_add(*n2) {
                        return normalize_i128(sum, *d1);
                    }
                }
                if let (Some(a), Some(b), Some(den)) = (n1.checked_mul(*d2), n2.checked_mul(*d1), d1.checked_mul(*d2)) {
                    if let Some(num) = a.checked_add(b) {
                        return normalize_i128(num, den);
                    }
                }
                Self::from_big_rational(self.to_big_rational() + rhs.to_big_rational())
            }
            _ => Self::from_big_rational(self.to_big_rational() + rhs.to_big_rational()),
        }
    }

    #[verifier::external_body]
    pub fn sub(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_sub(self.view_rat(), rhs.view_rat())),
    {
        match (self, rhs) {
            (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) => {
                if *d1 == *d2 {
                    if let Some(diff) = n1.checked_sub(*n2) {
                        return normalize_i128(diff, *d1);
                    }
                }
                if let (Some(a), Some(b), Some(den)) = (n1.checked_mul(*d2), n2.checked_mul(*d1), d1.checked_mul(*d2)) {
                    if let Some(num) = a.checked_sub(b) {
                        return normalize_i128(num, den);
                    }
                }
                Self::from_big_rational(self.to_big_rational() - rhs.to_big_rational())
            }
            _ => Self::from_big_rational(self.to_big_rational() - rhs.to_big_rational()),
        }
    }

    #[verifier::external_body]
    pub fn mul(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_mul(self.view_rat(), rhs.view_rat())),
    {
        match (self, rhs) {
            (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) => {
                if let (Some(num), Some(den)) = (n1.checked_mul(*n2), d1.checked_mul(*d2)) {
                    return normalize_i128(num, den);
                }
                Self::from_big_rational(self.to_big_rational() * rhs.to_big_rational())
            }
            _ => Self::from_big_rational(self.to_big_rational() * rhs.to_big_rational()),
        }
    }

    #[verifier::external_body]
    pub fn div_checked(&self, rhs: &Self) -> (res: Option<Self>)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.is_some() <==> !rat_eq(rhs.view_rat(), rat_zero()),
            match res {
                Some(q) => q.wf() && q.view_rat().0 * rhs.view_rat().0 * self.view_rat().1 == self.view_rat().0 * rhs.view_rat().1 * q.view_rat().1,
                None => true,
            },
    {
        if rhs.is_zero() {
            return None;
        }
        match (self, rhs) {
            (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) => {
                if let (Some(num), Some(den)) = (n1.checked_mul(*d2), d1.checked_mul(*n2)) {
                    if den != 0 {
                        return Some(normalize_i128(num, den));
                    }
                }
                Some(Self::from_big_rational(self.to_big_rational() / rhs.to_big_rational()))
            }
            _ => Some(Self::from_big_rational(self.to_big_rational() / rhs.to_big_rational())),
        }
    }

    #[verifier::external_body]
    pub fn lt_rat(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == rat_lt(self.view_rat(), rhs.view_rat()),
    {
        self.cmp_rat(rhs) == Ordering::Less
    }

    #[verifier::external_body]
    pub fn le_rat(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == rat_le(self.view_rat(), rhs.view_rat()),
    {
        self.cmp_rat(rhs) != Ordering::Greater
    }

    #[verifier::external_body]
    pub fn eq_rat(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == rat_eq(self.view_rat(), rhs.view_rat()),
    {
        self.cmp_rat(rhs) == Ordering::Equal
    }

    /// Overflow-safe midpoint `(a + b) / 2` computed via `a + (b - a) / 2` with BigRational fallback.
    pub fn midpoint(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_mid(self.view_rat(), rhs.view_rat())),
    {
        let diff = rhs.sub(self);
        let half_const = Self::new(1, 2);
        let half = diff.mul(&half_const);
        let res = self.add(&half);
        proof {
            let a = self.view_rat();
            let b = rhs.view_rat();
            let s = rat_sub(b, a);
            let h_spec = rat_mul(s, (1, 2));
            let a_spec = rat_add(a, h_spec);
            assert(s.1 > 0 && h_spec.1 > 0 && a_spec.1 > 0 && rat_mid(a, b).1 > 0) by (nonlinear_arith)
                requires
                    a.1 > 0,
                    b.1 > 0,
                    s.1 == b.1 * a.1,
                    h_spec.1 == s.1 * 2,
                    a_spec.1 == a.1 * h_spec.1,
                    rat_mid(a, b).1 == 2 * a.1 * b.1;
            let hm = rat_mul(diff.view_rat(), half_const.view_rat());
            let ha = rat_add(a, half.view_rat());
            assert(hm.1 > 0 && ha.1 > 0) by (nonlinear_arith)
                requires
                    a.1 > 0,
                    diff.view_rat().1 > 0,
                    half_const.view_rat().1 > 0,
                    half.view_rat().1 > 0,
                    hm.1 == diff.view_rat().1 * half_const.view_rat().1,
                    ha.1 == a.1 * half.view_rat().1;
            Self::lemma_rat_mul_congr(diff.view_rat(), s, half_const.view_rat(), (1, 2));
            Self::lemma_rat_eq_trans(half.view_rat(), hm, h_spec);
            Self::lemma_rat_add_congr(a, a, half.view_rat(), h_spec);
            Self::lemma_rat_eq_trans(res.view_rat(), ha, a_spec);
            Self::lemma_rat_mid_eq(a, b);
            Self::lemma_rat_eq_trans(res.view_rat(), a_spec, rat_mid(a, b));
        }
        res
    }

    pub proof fn lemma_rat_order_total(a: (int, int), b: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
        ensures
            rat_lt(a, b) || rat_eq(a, b) || rat_lt(b, a),
            rat_le(a, b) <==> (rat_lt(a, b) || rat_eq(a, b)),
    {
        assert(a.0 * b.1 < b.0 * a.1 || a.0 * b.1 == b.0 * a.1 || b.0 * a.1 < a.0 * b.1);
    }

    pub proof fn lemma_rat_eq_trans(a: (int, int), b: (int, int), c: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
            rat_wf(c),
            rat_eq(a, b),
            rat_eq(b, c),
        ensures
            rat_eq(a, c),
    {
        assert(a.0 * c.1 == c.0 * a.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                c.1 > 0,
                a.0 * b.1 == b.0 * a.1,
                b.0 * c.1 == c.0 * b.1;
    }

    pub proof fn lemma_rat_lt_trans(a: (int, int), b: (int, int), c: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
            rat_wf(c),
            rat_lt(a, b),
            rat_lt(b, c),
        ensures
            rat_lt(a, c),
    {
        assert(a.0 * c.1 < c.0 * a.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                c.1 > 0,
                a.0 * b.1 < b.0 * a.1,
                b.0 * c.1 < c.0 * b.1;
    }

    pub proof fn lemma_rat_lt_le_trans(a: (int, int), b: (int, int), c: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
            rat_wf(c),
            rat_lt(a, b),
            rat_le(b, c),
        ensures
            rat_lt(a, c),
    {
        assert(a.0 * c.1 < c.0 * a.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                c.1 > 0,
                a.0 * b.1 < b.0 * a.1,
                b.0 * c.1 <= c.0 * b.1;
    }

    pub proof fn lemma_rat_le_lt_trans(a: (int, int), b: (int, int), c: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
            rat_wf(c),
            rat_le(a, b),
            rat_lt(b, c),
        ensures
            rat_lt(a, c),
    {
        assert(a.0 * c.1 < c.0 * a.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                c.1 > 0,
                a.0 * b.1 <= b.0 * a.1,
                b.0 * c.1 < c.0 * b.1;
    }

    pub proof fn lemma_rat_mul_congr(a1: (int, int), a2: (int, int), b1: (int, int), b2: (int, int))
        requires
            rat_wf(a1),
            rat_wf(a2),
            rat_wf(b1),
            rat_wf(b2),
            rat_eq(a1, a2),
            rat_eq(b1, b2),
        ensures
            rat_eq(rat_mul(a1, b1), rat_mul(a2, b2)),
    {
        assert((a1.0 * b1.0) * (a2.1 * b2.1) == (a2.0 * b2.0) * (a1.1 * b1.1)) by (nonlinear_arith)
            requires
                a1.1 > 0,
                a2.1 > 0,
                b1.1 > 0,
                b2.1 > 0,
                a1.0 * a2.1 == a2.0 * a1.1,
                b1.0 * b2.1 == b2.0 * b1.1;
    }

    pub proof fn lemma_rat_add_congr(a1: (int, int), a2: (int, int), b1: (int, int), b2: (int, int))
        requires
            rat_wf(a1),
            rat_wf(a2),
            rat_wf(b1),
            rat_wf(b2),
            rat_eq(a1, a2),
            rat_eq(b1, b2),
        ensures
            rat_eq(rat_add(a1, b1), rat_add(a2, b2)),
    {
        assert((a1.0 * b1.1 + b1.0 * a1.1) * (a2.1 * b2.1) == (a2.0 * b2.1 + b2.0 * a2.1) * (a1.1 * b1.1))
            by (nonlinear_arith)
            requires
                a1.1 > 0,
                a2.1 > 0,
                b1.1 > 0,
                b2.1 > 0,
                a1.0 * a2.1 == a2.0 * a1.1,
                b1.0 * b2.1 == b2.0 * b1.1;
    }

    pub proof fn lemma_rat_mid_eq(a: (int, int), b: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
        ensures
            rat_eq(rat_add(a, rat_mul(rat_sub(b, a), (1, 2))), rat_mid(a, b)),
    {
        let diff = rat_sub(b, a);
        let half = rat_mul(diff, (1, 2));
        let lhs = rat_add(a, half);
        let rhs = rat_mid(a, b);
        assert(lhs.0 * rhs.1 == rhs.0 * lhs.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                diff.0 == b.0 * a.1 - a.0 * b.1,
                diff.1 == b.1 * a.1,
                half.0 == diff.0 * 1,
                half.1 == diff.1 * 2,
                lhs.0 == a.0 * half.1 + half.0 * a.1,
                lhs.1 == a.1 * half.1,
                rhs.0 == a.0 * b.1 + b.0 * a.1,
                rhs.1 == 2 * a.1 * b.1;
    }

    pub proof fn lemma_rat_le_trans(a: (int, int), b: (int, int), c: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
            rat_wf(c),
            rat_le(a, b),
            rat_le(b, c),
        ensures
            rat_le(a, c),
    {
        assert(a.0 * c.1 <= c.0 * a.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                c.1 > 0,
                a.0 * b.1 <= b.0 * a.1,
                b.0 * c.1 <= c.0 * b.1;
    }

    pub proof fn lemma_rat_sub_one_lt(r: (int, int), sub_val: (int, int))
        requires
            rat_wf(r),
            rat_wf(sub_val),
            rat_eq(sub_val, rat_sub(r, (1, 1))),
        ensures
            rat_lt(sub_val, r),
    {
        let diff = rat_sub(r, (1, 1));
        assert(sub_val.0 * r.1 < r.0 * sub_val.1) by (nonlinear_arith)
            requires
                r.1 > 0,
                sub_val.1 > 0,
                diff.0 == r.0 * 1 - 1 * r.1,
                diff.1 == r.1 * 1,
                sub_val.0 * diff.1 == diff.0 * sub_val.1;
    }

    pub proof fn lemma_rat_lt_add_one(r: (int, int), add_val: (int, int))
        requires
            rat_wf(r),
            rat_wf(add_val),
            rat_eq(add_val, rat_add(r, (1, 1))),
        ensures
            rat_lt(r, add_val),
    {
        let sum = rat_add(r, (1, 1));
        assert(r.0 * add_val.1 < add_val.0 * r.1) by (nonlinear_arith)
            requires
                r.1 > 0,
                add_val.1 > 0,
                sum.0 == r.0 * 1 + 1 * r.1,
                sum.1 == r.1 * 1,
                add_val.0 * sum.1 == sum.0 * add_val.1;
    }

    pub proof fn lemma_rat_mid_between(a: (int, int), b: (int, int), m: (int, int))
        requires
            rat_wf(a),
            rat_wf(b),
            rat_wf(m),
            rat_lt(a, b),
            rat_eq(m, rat_mid(a, b)),
        ensures
            rat_lt(a, m),
            rat_lt(m, b),
    {
        let mid = rat_mid(a, b);
        assert(a.0 * m.1 < m.0 * a.1 && m.0 * b.1 < b.0 * m.1) by (nonlinear_arith)
            requires
                a.1 > 0,
                b.1 > 0,
                m.1 > 0,
                a.0 * b.1 < b.0 * a.1,
                mid.0 == a.0 * b.1 + b.0 * a.1,
                mid.1 == 2 * a.1 * b.1,
                m.0 * mid.1 == mid.0 * m.1;
    }
}

} // verus!

impl ExactRat {
    pub fn from_big_rational(r: BigRational) -> Self {
        let br = BigRat(r);
        if let Some((n, d)) = br.to_small_if_fits() {
            ExactRat::Small { num: n, den: d }
        } else {
            ExactRat::Big(br)
        }
    }

    pub fn to_big_rational(&self) -> BigRational {
        match self {
            ExactRat::Small { num, den } => BigRational::new(BigInt::from(*num), BigInt::from(*den)),
            ExactRat::Big(r) => r.0.clone(),
        }
    }

    fn raw_parts(&self) -> (bool, BigInt, BigInt) {
        match self {
            ExactRat::Small { num, den } => (*den > 0, BigInt::from(*num), BigInt::from(*den)),
            ExactRat::Big(r) => (
                r.0.denom().is_positive(),
                r.0.numer().clone(),
                r.0.denom().clone(),
            ),
        }
    }

    pub fn cmp_rat(&self, other: &Self) -> Ordering {
        match (self, other) {
            (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) => {
                let wf1 = *d1 > 0;
                let wf2 = *d2 > 0;
                if !wf1 || !wf2 {
                    return match wf1.cmp(&wf2) {
                        Ordering::Equal => (*d1, *n1).cmp(&(*d2, *n2)),
                        ord => ord,
                    };
                }
                if d1 == d2 {
                    return n1.cmp(n2);
                }
                if let (Some(lhs), Some(rhs)) = (n1.checked_mul(*d2), n2.checked_mul(*d1)) {
                    return lhs.cmp(&rhs);
                }
                let lhs = BigInt::from(*n1) * BigInt::from(*d2);
                let rhs = BigInt::from(*n2) * BigInt::from(*d1);
                lhs.cmp(&rhs)
            }
            _ => {
                let (wf1, n1, d1) = self.raw_parts();
                let (wf2, n2, d2) = other.raw_parts();
                match wf1.cmp(&wf2) {
                    Ordering::Equal => {}
                    ord => return ord,
                }
                if wf1 {
                    (n1 * d2).cmp(&(n2 * d1))
                } else {
                    (d1, n1).cmp(&(d2, n2))
                }
            }
        }
    }

    pub fn scale_to_i128(&self, common_den: i128) -> Option<i128> {
        let br = self.to_big_rational();
        let scaled = br * BigInt::from(common_den);
        if scaled.is_integer() {
            scaled.numer().to_i128()
        } else {
            None
        }
    }

    pub fn to_smtlib_real(&self) -> String {
        let r = self.to_big_rational();
        let n = r.numer();
        let d = r.denom();
        let abs_n = n.abs();
        if d == &BigInt::from(1) {
            if n.is_negative() {
                format!("(- {abs_n}.0)")
            } else {
                format!("{abs_n}.0")
            }
        } else if n.is_negative() {
            format!("(- (/ {abs_n}.0 {d}.0))")
        } else {
            format!("(/ {abs_n}.0 {d}.0)")
        }
    }
}

impl PartialEq for ExactRat {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_rat(other) == Ordering::Equal
    }
}

impl Eq for ExactRat {}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_rat(other)
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::hash::Hash for ExactRat {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let (wf, n, d) = self.raw_parts();
        wf.hash(state);
        if wf {
            BigRational::new(n, d).hash(state);
        } else {
            d.hash(state);
            n.hash(state);
        }
    }
}

impl fmt::Display for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let r = self.to_big_rational();
        if *r.denom() == BigInt::from(1) {
            write!(f, "{}", r.numer())
        } else {
            write!(f, "{}/{}", r.numer(), r.denom())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_big_rat_limbs_preserve_noncanonical_denominators() {
        let huge = BigInt::from(1u8) << 161usize;
        let parts = [
            (BigInt::from(0u8), BigInt::from(0u8)),
            (BigInt::from(1u8), BigInt::from(0u8)),
            (BigInt::from(1u8), BigInt::from(-2i8)),
            (BigInt::from(-1i8), -huge.clone()),
            (BigInt::from(0u8), huge.clone()),
            (huge.clone(), &huge + 1u8),
            (-huge.clone(), &huge + 1u8),
            (BigInt::from(8u8), BigInt::from(24u8)),
        ];
        for (num, den) in parts {
            let b = BigRat(BigRational::new_raw(num.clone(), den.clone()));
            assert_eq!(b.num_bigint(), &num);
            assert_eq!(b.den_bigint(), &den);
            assert_eq!(b.den_is_positive(), den.is_positive());
            let x = ExactRat::Big(b.clone());
            assert_eq!(x.is_zero(), den.is_positive() && num.is_zero());
            assert_eq!(x.is_positive(), den.is_positive() && num.is_positive());
            assert_eq!(b.0.numer(), &num);
            assert_eq!(b.0.denom(), &den);
        }
    }
}
