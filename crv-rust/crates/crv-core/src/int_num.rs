//! Arbitrary-precision exact integers (`ExactInt`): `i128` fast path with
//! overflow-safe promotion to `num_bigint::BigInt` and strictly-positive Euclidean
//! division/remainder (`div_rem_euclid_pos`) matching Lean `Int.ediv` / `Int.emod`.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use vstd::prelude::*;

/// Arbitrary-precision integer wrapper treated as an opaque external type by Verus.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BigIntVal(pub BigInt);

impl BigIntVal {
    pub fn from_i128(v: i128) -> Self {
        Self(BigInt::from(v))
    }

    pub fn to_small_if_fits(&self) -> Option<i128> {
        self.0.to_i128()
    }
}

fn normalize_bigint(v: BigInt) -> ExactInt {
    if let Some(s) = v.to_i128() {
        ExactInt::Small(s)
    } else {
        ExactInt::Big(BigIntVal(v))
    }
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBigIntVal(BigIntVal);

pub uninterp spec fn big_int_view(b: BigIntVal) -> int;

#[derive(Debug, Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum ExactInt {
    Small(i128),
    Big(BigIntVal),
}

impl ExactInt {
    pub open spec fn view_int(&self) -> int {
        match *self {
            ExactInt::Small(v) => v as int,
            ExactInt::Big(b) => big_int_view(b),
        }
    }

    pub fn zero() -> (res: Self)
        ensures
            res.view_int() == 0,
    {
        ExactInt::Small(0)
    }

    pub fn one() -> (res: Self)
        ensures
            res.view_int() == 1,
    {
        ExactInt::Small(1)
    }

    pub fn from_i64(v: i64) -> (res: Self)
        ensures
            res.view_int() == v as int,
    {
        ExactInt::Small(v as i128)
    }

    pub fn from_i128(v: i128) -> (res: Self)
        ensures
            res.view_int() == v as int,
    {
        ExactInt::Small(v)
    }

    pub fn from_usize(v: usize) -> (res: Self)
        ensures
            res.view_int() == v as int,
    {
        proof {
            assert(usize::BITS <= 64);
        }
        ExactInt::Small(v as i128)
    }

    #[verifier::external_body]
    pub fn clone_int(&self) -> (res: Self)
        ensures
            res == *self,
            res.view_int() == self.view_int(),
    {
        self.clone()
    }

    #[verifier::external_body]
    pub fn is_zero(&self) -> (b: bool)
        ensures
            b <==> (self.view_int() == 0),
    {
        match self {
            ExactInt::Small(v) => *v == 0,
            ExactInt::Big(b) => b.0.is_zero(),
        }
    }

    #[verifier::external_body]
    pub fn is_positive(&self) -> (b: bool)
        ensures
            b <==> (self.view_int() > 0),
    {
        match self {
            ExactInt::Small(v) => *v > 0,
            ExactInt::Big(b) => b.0.is_positive(),
        }
    }

    #[verifier::external_body]
    pub fn is_negative(&self) -> (b: bool)
        ensures
            b <==> (self.view_int() < 0),
    {
        match self {
            ExactInt::Small(v) => *v < 0,
            ExactInt::Big(b) => b.0.is_negative(),
        }
    }

    #[verifier::external_body]
    pub fn neg(&self) -> (res: Self)
        ensures
            res.view_int() == -self.view_int(),
    {
        match self {
            ExactInt::Small(v) => match v.checked_neg() {
                Some(n) => ExactInt::Small(n),
                None => ExactInt::Big(BigIntVal(-BigInt::from(*v))),
            },
            ExactInt::Big(b) => normalize_bigint(-b.0.clone()),
        }
    }

    pub fn abs_int(&self) -> (res: Self)
        ensures
            res.view_int() == if self.view_int() >= 0 { self.view_int() } else { -self.view_int() },
    {
        if self.is_negative() {
            self.neg()
        } else {
            self.clone_int()
        }
    }

    #[verifier::external_body]
    pub fn add(&self, rhs: &Self) -> (res: Self)
        ensures
            res.view_int() == self.view_int() + rhs.view_int(),
    {
        match (self, rhs) {
            (ExactInt::Small(a), ExactInt::Small(b)) => match a.checked_add(*b) {
                Some(s) => ExactInt::Small(s),
                None => normalize_bigint(BigInt::from(*a) + BigInt::from(*b)),
            },
            _ => normalize_bigint(self.to_bigint() + rhs.to_bigint()),
        }
    }

    #[verifier::external_body]
    pub fn sub(&self, rhs: &Self) -> (res: Self)
        ensures
            res.view_int() == self.view_int() - rhs.view_int(),
    {
        match (self, rhs) {
            (ExactInt::Small(a), ExactInt::Small(b)) => match a.checked_sub(*b) {
                Some(s) => ExactInt::Small(s),
                None => normalize_bigint(BigInt::from(*a) - BigInt::from(*b)),
            },
            _ => normalize_bigint(self.to_bigint() - rhs.to_bigint()),
        }
    }

    #[verifier::external_body]
    pub fn mul(&self, rhs: &Self) -> (res: Self)
        ensures
            res.view_int() == self.view_int() * rhs.view_int(),
    {
        match (self, rhs) {
            (ExactInt::Small(a), ExactInt::Small(b)) => match a.checked_mul(*b) {
                Some(p) => ExactInt::Small(p),
                None => normalize_bigint(BigInt::from(*a) * BigInt::from(*b)),
            },
            _ => normalize_bigint(self.to_bigint() * rhs.to_bigint()),
        }
    }

    /// Euclidean `(q, r)` for strictly positive divisor `d > 0`: `d * q + r == self` and `0 <= r < d`.
    #[verifier::external_body]
    pub fn div_rem_euclid_pos(&self, d: &Self) -> (res: (Self, Self))
        requires
            d.view_int() > 0,
        ensures
            d.view_int() * res.0.view_int() + res.1.view_int() == self.view_int(),
            0 <= res.1.view_int() && res.1.view_int() < d.view_int(),
            res.0.view_int() == self.view_int() / d.view_int(),
            res.1.view_int() == self.view_int() % d.view_int(),
    {
        match (self, d) {
            (ExactInt::Small(a), ExactInt::Small(b)) => {
                assert!(*b > 0, "divisor must be strictly positive");
                (ExactInt::Small(a.div_euclid(*b)), ExactInt::Small(a.rem_euclid(*b)))
            }
            _ => {
                let a = self.to_bigint();
                let b = d.to_bigint();
                assert!(b.is_positive(), "divisor must be strictly positive");
                let mut q = &a / &b;
                let mut r = &a % &b;
                if r.is_negative() {
                    q -= 1;
                    r += &b;
                }
                (normalize_bigint(q), normalize_bigint(r))
            }
        }
    }

    #[verifier::external_body]
    pub fn lt_int(&self, rhs: &Self) -> (b: bool)
        ensures
            b <==> (self.view_int() < rhs.view_int()),
    {
        self.cmp_int(rhs) == Ordering::Less
    }

    #[verifier::external_body]
    pub fn le_int(&self, rhs: &Self) -> (b: bool)
        ensures
            b <==> (self.view_int() <= rhs.view_int()),
    {
        self.cmp_int(rhs) != Ordering::Greater
    }

    #[verifier::external_body]
    pub fn eq_int(&self, rhs: &Self) -> (b: bool)
        ensures
            b <==> (self.view_int() == rhs.view_int()),
    {
        self.cmp_int(rhs) == Ordering::Equal
    }

    #[verifier::external_body]
    pub fn try_to_usize(&self) -> (res: Option<usize>)
        ensures
            match res {
                Some(u) => self.view_int() == u as int,
                None => self.view_int() < 0 || self.view_int() > usize::MAX as int,
            },
    {
        match self {
            ExactInt::Small(v) => usize::try_from(*v).ok(),
            ExactInt::Big(b) => b.0.to_usize(),
        }
    }
}

} // verus!

impl ExactInt {
    pub fn from_bigint(v: BigInt) -> Self {
        normalize_bigint(v)
    }

    pub fn to_bigint(&self) -> BigInt {
        match self {
            ExactInt::Small(v) => BigInt::from(*v),
            ExactInt::Big(b) => b.0.clone(),
        }
    }

    pub fn cmp_int(&self, other: &Self) -> Ordering {
        match (self, other) {
            (ExactInt::Small(a), ExactInt::Small(b)) => a.cmp(b),
            _ => self.to_bigint().cmp(&other.to_bigint()),
        }
    }

    pub fn to_smtlib_int(&self) -> String {
        let v = self.to_bigint();
        if v.is_negative() {
            format!("(- {})", -v)
        } else {
            v.to_string()
        }
    }
}

impl PartialEq for ExactInt {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_int(other) == Ordering::Equal
    }
}

impl Eq for ExactInt {}

impl Ord for ExactInt {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_int(other)
    }
}

impl PartialOrd for ExactInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::hash::Hash for ExactInt {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.to_bigint().hash(state);
    }
}

impl fmt::Display for ExactInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_bigint())
    }
}

pub fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

pub fn lcm_checked_usize(a: usize, b: usize) -> Option<usize> {
    if a == 0 || b == 0 {
        return None;
    }
    let g = gcd_usize(a, b);
    (a / g).checked_mul(b)
}
