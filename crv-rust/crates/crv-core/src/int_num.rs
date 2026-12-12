//! Arbitrary-precision exact integers (`ExactInt`): `i128` fast path with
//! overflow-safe promotion to `num_bigint::BigInt` and strictly-positive Euclidean
//! division/remainder (`div_rem_euclid_pos`) matching Lean `Int.ediv` / `Int.emod`.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use vstd::prelude::*;

/// Retain the immutable num-bigint value for existing borrowed APIs and for
/// backend arithmetic. The Verus representation is the normalized limbs.

/// Construct a big value via the original tuple-style call syntax.
#[allow(non_snake_case)]
pub fn BigIntVal(value: BigInt) -> BigIntVal {
    let (sign, limbs) = value.to_u32_digits();
    BigIntVal {
        inner: Box::new(BigIntData {
            raw: (value,),
            magnitude: SignedLimbs::from_digits(sign == num_bigint::Sign::Minus, limbs),
        }),
    }
}

impl std::ops::Deref for BigIntVal {
    type Target = (BigInt,);

    fn deref(&self) -> &Self::Target {
        &self.inner.raw
    }
}

impl Clone for SignedLimbs {
    fn clone(&self) -> Self {
        Self::from_digits(self.negative, self.digits.clone())
    }
}

impl Clone for BigIntVal {
    fn clone(&self) -> Self {
        Self {
            inner: Box::new(BigIntData {
                raw: (self.0.clone(),),
                magnitude: self.inner.magnitude.clone(),
            }),
        }
    }
}

impl fmt::Debug for BigIntVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("BigIntVal").field(&self.0).finish()
    }
}

impl PartialEq for BigIntVal {
    fn eq(&self, rhs: &Self) -> bool {
        self.0.eq(&rhs.0)
    }
}

impl Eq for BigIntVal {}

impl PartialOrd for BigIntVal {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

impl Ord for BigIntVal {
    fn cmp(&self, rhs: &Self) -> Ordering {
        self.0.cmp(&rhs.0)
    }
}

impl std::hash::Hash for BigIntVal {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl BigIntVal {
    pub fn from_i128(v: i128) -> Self {
        BigIntVal(BigInt::from(v))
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
pub struct ExBigInt(BigInt);

pub open spec fn limb_magnitude(limbs: Seq<u32>) -> nat
    decreases limbs.len(),
{
    if limbs.len() == 0 {
        0
    } else {
        limbs[0] as nat + 4294967296nat * limb_magnitude(limbs.drop_first())
    }
}

pub open spec fn signed_limb_value(negative: bool, limbs: Seq<u32>) -> int {
    if negative { -(limb_magnitude(limbs) as int) } else { limb_magnitude(limbs) as int }
}

proof fn lemma_nonzero_limb_magnitude(limbs: Seq<u32>)
    requires
        limbs.len() > 0,
        limbs.last() > 0,
    ensures
        limb_magnitude(limbs) > 0,
    decreases limbs.len(),
{
    if limbs.len() == 1 {
        assert(limbs[0] == limbs.last());
    } else {
        assert(limbs.drop_first().last() == limbs.last());
        lemma_nonzero_limb_magnitude(limbs.drop_first());
    }
}

proof fn lemma_more_than_two_words(limbs: Seq<u32>)
    requires
        limbs.len() > 2,
        limbs.last() > 0,
    ensures
        limb_magnitude(limbs) > u64::MAX,
{
    let high = limbs.drop_first();
    let top = high.drop_first();
    assert(top.last() == limbs.last());
    lemma_nonzero_limb_magnitude(top);
    unfold_limb_magnitude(high);
    unfold_limb_magnitude(limbs);
}

proof fn unfold_limb_magnitude(limbs: Seq<u32>)
    requires
        limbs.len() > 0,
    ensures
        limb_magnitude(limbs) == limbs[0] as nat + 4294967296nat * limb_magnitude(limbs.drop_first()),
{
}

spec fn compare_view(order: Ordering, left: int, right: int) -> bool {
    match order {
        Ordering::Less => left < right,
        Ordering::Equal => left == right,
        Ordering::Greater => left > right,
    }
}

fn reverse_order(order: Ordering) -> (res: Ordering)
    ensures
        res == match order {
            Ordering::Less => Ordering::Greater,
            Ordering::Equal => Ordering::Equal,
            Ordering::Greater => Ordering::Less,
        },
{
    match order {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

fn compare_u128(left: u128, right: u128) -> (o: Ordering)
    ensures
        compare_view(o, left as int, right as int),
{
    if left < right {
        Ordering::Less
    } else if left > right {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

proof fn lemma_magnitude_less_by_length(left: Seq<u32>, right: Seq<u32>)
    requires
        left.len() < right.len(),
        right.last() > 0,
    ensures
        limb_magnitude(left) < limb_magnitude(right),
    decreases left.len(),
{
    if left.len() == 0 {
        lemma_nonzero_limb_magnitude(right);
    } else {
        let lt = left.drop_first();
        let rt = right.drop_first();
        assert(rt.last() == right.last());
        lemma_magnitude_less_by_length(lt, rt);
        unfold_limb_magnitude(left);
        unfold_limb_magnitude(right);
    }
}

proof fn lemma_magnitude_less_by_digit(left: Seq<u32>, right: Seq<u32>, index: int)
    requires
        left.len() == right.len(),
        0 <= index < left.len(),
        left[index] < right[index],
        forall|j: int| index < j < left.len() ==> #[trigger] left[j] == right[j],
    ensures
        limb_magnitude(left) < limb_magnitude(right),
    decreases index,
{
    let lt = left.drop_first();
    let rt = right.drop_first();
    if index == 0 {
        assert(lt =~= rt) by {
            assert forall|i: int| 0 <= i < lt.len() implies #[trigger] lt[i] == rt[i] by {
                assert(lt[i] == left[i+1]);
                assert(rt[i] == right[i+1]);
            };
        };
    } else {
        assert(lt[index-1] == left[index]);
        assert(rt[index-1] == right[index]);
        assert forall|i: int| index - 1 < i < lt.len() implies #[trigger] lt[i] == rt[i] by {
            assert(lt[i] == left[i+1]);
            assert(rt[i] == right[i+1]);
        };
        lemma_magnitude_less_by_digit(lt, rt, index-1);
    }
    unfold_limb_magnitude(left);
    unfold_limb_magnitude(right);
}

fn compare_magnitudes(left: &[u32], right: &[u32]) -> (o: Ordering)
    requires
        left@.len() == 0 || left@.last() > 0,
        right@.len() == 0 || right@.last() > 0,
    ensures
        compare_view(o, limb_magnitude(left@) as int, limb_magnitude(right@) as int),
{
    if left.len() < right.len() {
        proof { lemma_magnitude_less_by_length(left@, right@); }
        return Ordering::Less;
    }
    if left.len() > right.len() {
        proof { lemma_magnitude_less_by_length(right@, left@); }
        return Ordering::Greater;
    }
    let mut end = left.len();
    while end != 0
        invariant
            left@.len() == right@.len(),
            0 <= end <= left@.len(),
            forall|i: int| end <= i < left@.len() ==> #[trigger] left@[i] == right@[i],
        decreases end,
    {
        let i = end - 1;
        if left[i] < right[i] {
            proof { lemma_magnitude_less_by_digit(left@, right@, i as int); }
            return Ordering::Less;
        }
        if left[i] > right[i] {
            proof {
                assert forall|j: int| i < j < right@.len() implies #[trigger] right@[j] == left@[j] by {
                    assert(left@[j] == right@[j]);
                };
                lemma_magnitude_less_by_digit(right@, left@, i as int);
            }
            return Ordering::Greater;
        }
        proof { assert(left@[i as int] == right@[i as int]); }
        end = i;
    }
    proof { assert(left@ =~= right@); }
    Ordering::Equal
}

fn abs_i128(value: i128) -> (res: u128)
    ensures
        res as int == if value < 0 { -(value as int) } else { value as int },
{
    if value < 0 { (-(value + 1)) as u128 + 1 } else { value as u128 }
}

spec fn limb_or_zero(limbs: Seq<u32>, i: int) -> nat {
    if 0 <= i < limbs.len() { limbs[i] as nat } else { 0 }
}

proof fn lemma_small_magnitude(limbs: Seq<u32>)
    requires
        limbs.len() <= 4,
    ensures
        limb_magnitude(limbs) == limb_or_zero(limbs, 0) +
            4294967296nat * limb_or_zero(limbs, 1) +
            18446744073709551616nat * limb_or_zero(limbs, 2) +
            79228162514264337593543950336nat * limb_or_zero(limbs, 3),
{
    reveal_with_fuel(limb_magnitude, 5);
    let s1 = limbs.drop_first();
    let s2 = s1.drop_first();
    let s3 = s2.drop_first();
    assert(limbs.len() > 1 ==> s1[0] == limbs[1]);
    assert(limbs.len() > 2 ==> s2[0] == limbs[2]);
    assert(limbs.len() > 3 ==> s3[0] == limbs[3]);
}

proof fn lemma_more_than_four_words(limbs: Seq<u32>)
    requires
        limbs.len() > 4,
        limbs.last() > 0,
    ensures
        limb_magnitude(limbs) > u128::MAX,
{
    let s1 = limbs.drop_first();
    let s2 = s1.drop_first();
    let s3 = s2.drop_first();
    let s4 = s3.drop_first();
    assert(s4.last() == limbs.last()) by {
        assert(s1.last() == limbs.last());
        assert(s2.last() == s1.last());
        assert(s3.last() == s2.last());
        assert(s4.last() == s3.last());
    };
    lemma_nonzero_limb_magnitude(s4);
    unfold_limb_magnitude(s3);
    unfold_limb_magnitude(s2);
    unfold_limb_magnitude(s1);
    unfold_limb_magnitude(limbs);
}

fn read_small_limb(limbs: &[u32], i: usize) -> (res: u32)
    ensures
        res as nat == limb_or_zero(limbs@, i as int),
{
    if i < limbs.len() { limbs[i] } else { 0 }
}

pub(crate) struct SignedLimbs {
    negative: bool,
    digits: Vec<u32>,
}

impl SignedLimbs {
    #[verifier::type_invariant]
    spec fn normalized(self) -> bool {
        self.digits@.len() == 0 || self.digits@.last() > 0
    }

    pub(crate) closed spec fn value(&self) -> int {
        signed_limb_value(self.negative, self.digits@)
    }

    pub(crate) fn from_digits(negative: bool, original: Vec<u32>) -> (res: Self)
        ensures
            res.value() == signed_limb_value(negative, original@),
    {
        let ghost original_digits = original@;
        let mut digits = original;
        while digits.len() > 0 && digits[digits.len() - 1] == 0
            invariant
                limb_magnitude(digits@) == limb_magnitude(original_digits),
            decreases digits.len(),
        {
            let ghost before = digits@;
            let _ = digits.pop();
            proof { lemma_drop_high_zero(before); }
        }
        Self { negative, digits }
    }

    pub(crate) fn is_zero(&self) -> (b: bool)
        ensures
            b <==> (self.value() == 0),
    {
        proof {
            use_type_invariant(self);
            if self.digits@.len() > 0 {
                lemma_nonzero_limb_magnitude(self.digits@);
            }
        }
        self.digits.len() == 0
    }

    pub(crate) fn is_positive(&self) -> (b: bool)
        ensures
            b <==> (self.value() > 0),
    {
        !self.negative && !self.is_zero()
    }

    pub(crate) fn is_negative(&self) -> (b: bool)
        ensures
            b <==> (self.value() < 0),
    {
        self.negative && !self.is_zero()
    }

    fn value_to_u128(&self) -> (res: Option<u128>)
        ensures
            match res {
                Some(v) => v as nat == limb_magnitude(self.digits@),
                None => limb_magnitude(self.digits@) > u128::MAX,
            },
    {
        let digits = self.digits.as_slice();
        if digits.len() > 4 {
            proof {
                use_type_invariant(self);
                lemma_more_than_four_words(digits@);
            }
            None
        } else {
            let w0 = read_small_limb(digits, 0) as u128;
            let w1 = read_small_limb(digits, 1) as u128;
            let w2 = read_small_limb(digits, 2) as u128;
            let w3 = read_small_limb(digits, 3) as u128;
            proof { lemma_small_magnitude(digits@); }
            Some(w0 + 4294967296u128 * w1 +
                18446744073709551616u128 * w2 +
                79228162514264337593543950336u128 * w3)
        }
    }

    fn compare_with_small(&self, small: i128) -> (o: Ordering)
        ensures
            compare_view(o, self.value(), small as int),
    {
        let neg = self.is_negative();
        if neg && small >= 0 {
            return Ordering::Less;
        }
        if !neg && small < 0 {
            return Ordering::Greater;
        }
        let mag = self.value_to_u128();
        let small_mag = abs_i128(small);
        let ord = match mag {
            Some(mag) => compare_u128(mag, small_mag),
            None => Ordering::Greater,
        };
        if neg { reverse_order(ord) } else { ord }
    }

    fn compare_with_big(&self, other: &Self) -> (o: Ordering)
        ensures
            compare_view(o, self.value(), other.value()),
    {
        let left_neg = self.is_negative();
        let right_neg = other.is_negative();
        if left_neg && !right_neg {
            return Ordering::Less;
        }
        if !left_neg && right_neg {
            return Ordering::Greater;
        }
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let ord = compare_magnitudes(self.digits.as_slice(), other.digits.as_slice());
        if left_neg { reverse_order(ord) } else { ord }
    }

    fn to_usize_verified(&self) -> (res: Option<usize>)
        ensures
            match res {
                Some(u) => self.value() == u as int,
                None => self.value() < 0 || self.value() > usize::MAX as int,
            },
    {
        let n = self.digits.len();
        if n == 0 {
            return Some(0);
        }
        proof {
            use_type_invariant(self);
            lemma_nonzero_limb_magnitude(self.digits@);
        }
        if self.negative {
            return None;
        }
        if n > 2 {
            proof {
                assert(usize::BITS <= 64);
                lemma_more_than_two_words(self.digits@);
            }
            return None;
        }

        let low = self.digits[0] as u64;
        let wide = if n == 2 {
            let high = self.digits[1] as u64;
            proof {
                let digits = self.digits@;
                assert(digits.drop_first()[0] == digits[1]);
                assert(digits.drop_first().drop_first().len() == 0);
                unfold_limb_magnitude(digits.drop_first());
                unfold_limb_magnitude(digits);
            }
            low + 4294967296u64 * high
        } else {
            proof {
                assert(self.digits@.drop_first().len() == 0);
                unfold_limb_magnitude(self.digits@);
            }
            low
        };
        if wide as u128 <= usize::MAX as u128 {
            Some(wide as usize)
        } else {
            None
        }
    }
}

proof fn lemma_drop_high_zero(limbs: Seq<u32>)
    requires
        limbs.len() > 0,
        limbs.last() == 0u32,
    ensures
        limb_magnitude(limbs.drop_last()) == limb_magnitude(limbs),
    decreases limbs.len(),
{
    reveal_with_fuel(limb_magnitude, 2);
    if limbs.len() == 1 {
        assert(limbs[0] == 0u32);
        assert(limbs.drop_last().len() == 0);
        assert(limbs.drop_first().len() == 0);
    } else {
        let low = limbs.drop_last();
        let high = limbs.drop_first();
        assert(high.last() == limbs.last());
        assert(low[0] == limbs[0]);
        assert(low.drop_first() =~= high.drop_last());
        lemma_drop_high_zero(high);
        assert(limb_magnitude(low) == limbs[0] as nat + 4294967296nat * limb_magnitude(high.drop_last()));
        assert(limb_magnitude(limbs) == limbs[0] as nat + 4294967296nat * limb_magnitude(high));
    }
}

struct BigIntData {
    raw: (BigInt,),
    magnitude: SignedLimbs,
}

pub struct BigIntVal {
    inner: Box<BigIntData>,
}

pub open spec fn big_int_view(b: BigIntVal) -> int {
    b.value_spec()
}

impl BigIntVal {
    pub closed spec fn value_spec(&self) -> int {
        self.inner.magnitude.value()
    }

    fn is_zero_verified(&self) -> (b: bool)
        ensures
            b <==> (self.value_spec() == 0),
    {
        self.inner.magnitude.is_zero()
    }

    fn is_positive_verified(&self) -> (b: bool)
        ensures
            b <==> (self.value_spec() > 0),
    {
        self.inner.magnitude.is_positive()
    }

    fn is_negative_verified(&self) -> (b: bool)
        ensures
            b <==> (self.value_spec() < 0),
    {
        self.inner.magnitude.is_negative()
    }
}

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

    pub fn is_zero(&self) -> (b: bool)
        ensures
            b <==> (self.view_int() == 0),
    {
        match self {
            ExactInt::Small(v) => *v == 0,
            ExactInt::Big(b) => b.is_zero_verified(),
        }
    }

    pub fn is_positive(&self) -> (b: bool)
        ensures
            b <==> (self.view_int() > 0),
    {
        match self {
            ExactInt::Small(v) => *v > 0,
            ExactInt::Big(b) => b.is_positive_verified(),
        }
    }

    pub fn is_negative(&self) -> (b: bool)
        ensures
            b <==> (self.view_int() < 0),
    {
        match self {
            ExactInt::Small(v) => *v < 0,
            ExactInt::Big(b) => b.is_negative_verified(),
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

    fn compare_verified(&self, rhs: &Self) -> (o: Ordering)
        ensures
            compare_view(o, self.view_int(), rhs.view_int()),
    {
        match (self, rhs) {
            (ExactInt::Small(a), ExactInt::Small(b)) => {
                if *a < *b { Ordering::Less }
                else if *a > *b { Ordering::Greater }
                else { Ordering::Equal }
            },
            (ExactInt::Big(a), ExactInt::Small(b)) => a.inner.magnitude.compare_with_small(*b),
            (ExactInt::Small(a), ExactInt::Big(b)) => reverse_order(b.inner.magnitude.compare_with_small(*a)),
            (ExactInt::Big(a), ExactInt::Big(b)) => a.inner.magnitude.compare_with_big(&b.inner.magnitude),
        }
    }

    pub fn lt_int(&self, rhs: &Self) -> (b: bool)
        ensures
            b <==> (self.view_int() < rhs.view_int()),
    {
        matches!(self.compare_verified(rhs), Ordering::Less)
    }

    pub fn le_int(&self, rhs: &Self) -> (b: bool)
        ensures
            b <==> (self.view_int() <= rhs.view_int()),
    {
        !matches!(self.compare_verified(rhs), Ordering::Greater)
    }

    pub fn eq_int(&self, rhs: &Self) -> (b: bool)
        ensures
            b <==> (self.view_int() == rhs.view_int()),
    {
        matches!(self.compare_verified(rhs), Ordering::Equal)
    }

    pub fn try_to_usize(&self) -> (res: Option<usize>)
        ensures
            match res {
                Some(u) => self.view_int() == u as int,
                None => self.view_int() < 0 || self.view_int() > usize::MAX as int,
            },
    {
        match self {
            ExactInt::Small(v) => {
                if *v < 0 || *v > usize::MAX as i128 { None } else { Some(*v as usize) }
            },
            ExactInt::Big(b) => b.inner.magnitude.to_usize_verified(),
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
        self.compare_verified(other)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_int_signed_limbs_match_backend_at_boundaries() {
        let usize_max = BigInt::from(usize::MAX);
        let edge = BigInt::from(1u8) << 128usize;
        let mut values = vec![
            BigInt::from(0u8),
            BigInt::from(1u8),
            BigInt::from(-1i8),
            BigInt::from(i128::MIN),
            BigInt::from(i128::MAX),
            &edge - 1u8,
            &edge + 1u8,
            -(&edge - 1u8),
            -(&edge + 1u8),
            &usize_max - 1u8,
            usize_max.clone(),
            &usize_max + 1u8,
            BigInt::from(u32::MAX),
            BigInt::from(u32::MAX) + 1u8,
        ];
        for shift in [32usize, 64, 96, 128, 160, 224] {
            let bit = BigInt::from(1u8) << shift;
            values.extend([&bit + 3u8, &bit + 5u8, -(&bit + 3u8), -(&bit + 5u8)]);
        }

        for a in &values {
            let forced = ExactInt::Big(BigIntVal(a.clone()));
            for x in [forced, ExactInt::from_bigint(a.clone())] {
                assert_eq!(x.to_bigint(), *a);
                assert_eq!(x.is_zero(), a.is_zero());
                assert_eq!(x.is_positive(), a.is_positive());
                assert_eq!(x.is_negative(), a.is_negative());
                assert_eq!(x.try_to_usize(), a.to_usize());
                for b in &values {
                    for y in [ExactInt::Big(BigIntVal(b.clone())), ExactInt::from_bigint(b.clone())] {
                        assert_eq!(x.cmp_int(&y), a.cmp(b));
                        assert_eq!(x.lt_int(&y), a < b);
                        assert_eq!(x.le_int(&y), a <= b);
                        assert_eq!(x.eq_int(&y), a == b);
                    }
                }
            }
        }
    }
}
