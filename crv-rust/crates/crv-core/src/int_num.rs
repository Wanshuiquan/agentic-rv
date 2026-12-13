//! Arbitrary-precision exact integers (`ExactInt`): `i128` fast path with
//! overflow-safe promotion to signed limbs and strictly-positive Euclidean
//! division/remainder (`div_rem_euclid_pos`) matching Lean `Int.ediv` / `Int.emod`.

use std::cmp::Ordering;
use std::fmt;
use std::sync::{Arc, OnceLock};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use vstd::prelude::*;

/// Import little-endian digits and keep the original immutable native value
/// for borrowed APIs. Verus derives the mathematical value from the digits.
#[allow(non_snake_case)]
pub fn BigIntVal(value: BigInt) -> BigIntVal {
    let (sign, limbs) = value.to_u32_digits();
    BigIntVal {
        inner: Arc::new(BigIntData {
            raw: OnceLock::from((value,)),
            magnitude: SignedLimbs::from_digits(sign == num_bigint::Sign::Minus, limbs),
        }),
    }
}

impl std::ops::Deref for BigIntVal {
    type Target = (BigInt,);

    fn deref(&self) -> &Self::Target {
        self.inner.raw.get_or_init(|| (self.inner.magnitude.to_native(),))
    }
}

impl SignedLimbs {
    pub(crate) fn to_native(&self) -> BigInt {
        let sign = if self.negative { num_bigint::Sign::Minus } else { num_bigint::Sign::Plus };
        BigInt::from_slice(sign, self.digits.as_slice())
    }
}

impl Clone for SignedLimbs {
    fn clone(&self) -> Self {
        Self::from_digits(self.negative, self.digits.clone())
    }
}

impl Clone for BigIntVal {
    fn clone(&self) -> Self {
        Self { inner: self.inner.clone() }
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

// Checked arithmetic constructs only empty caches using std's Default trait.
// Ordinary Rust initializes the opaque native cache during a borrowed read.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExOnceLock<T>(OnceLock<T>);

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

// Fold a little-endian prefix over the value of its unprocessed suffix.
spec fn value_with_tail(prefix: Seq<u32>, tail: int) -> int
    decreases prefix.len(),
{
    if prefix.len() == 0 {
        tail
    } else {
        prefix[0] as int + 4294967296int * value_with_tail(prefix.drop_first(), tail)
    }
}

proof fn lemma_append_limb(prefix: Seq<u32>, digit: u32, tail: int)
    ensures
        value_with_tail(prefix.push(digit), tail)
            == value_with_tail(prefix, digit as int + 4294967296int * tail),
    decreases prefix.len(),
{
    reveal_with_fuel(value_with_tail, 2);
    if prefix.len() == 0 {
        assert(prefix.push(digit).drop_first().len() == 0);
    } else {
        assert(prefix.push(digit).drop_first() =~= prefix.drop_first().push(digit));
        lemma_append_limb(prefix.drop_first(), digit, tail);
    }
}

proof fn lemma_tail_zero(prefix: Seq<u32>)
    ensures
        value_with_tail(prefix, 0) == limb_magnitude(prefix) as int,
    decreases prefix.len(),
{
    if prefix.len() > 0 {
        lemma_tail_zero(prefix.drop_first());
    }
}

proof fn lemma_negative_tail(prefix: Seq<u32>, tail: int)
    requires
        tail < 0,
    ensures
        value_with_tail(prefix, tail) < 0,
    decreases prefix.len(),
{
    if prefix.len() > 0 {
        lemma_negative_tail(prefix.drop_first(), tail);
    }
}

spec fn limb_suffix(words: Seq<u32>, i: int) -> int {
    if i < words.len() { limb_magnitude(words.skip(i)) as int } else { 0 }
}

proof fn lemma_advance_limb_suffix(words: Seq<u32>, i: int)
    requires
        i >= 0,
    ensures
        limb_suffix(words, i)
            == limb_or_zero(words, i) as int + 4294967296int * limb_suffix(words, i + 1),
{
    if i < words.len() {
        let suffix = words.skip(i);
        assert(suffix[0] == words[i]);
        assert(suffix.drop_first() =~= words.skip(i + 1));
        unfold_limb_magnitude(suffix);
    }
}

spec fn signed_right(right: int, subtract: bool) -> int {
    if subtract { -right } else { right }
}

/// Add unsigned magnitudes, or subtract the smaller magnitude from the larger.
fn combine_magnitudes(left: &[u32], right: &[u32], subtract: bool) -> (digits: Vec<u32>)
    requires
        subtract ==> limb_magnitude(left@) >= limb_magnitude(right@),
    ensures
        limb_magnitude(digits@) as int
            == limb_magnitude(left@) as int + signed_right(limb_magnitude(right@) as int, subtract),
{
    let mut digits = Vec::new();
    let mut carry = 0i64;
    let n = if left.len() >= right.len() { left.len() } else { right.len() };
    let mut i = 0;
    let ghost target = limb_magnitude(left@) as int
        + signed_right(limb_magnitude(right@) as int, subtract);
    proof {
        if left@.len() > 0 { assert(left@.skip(0) =~= left@); }
        if right@.len() > 0 { assert(right@.skip(0) =~= right@); }
    }
    while i < n
        invariant
            0 <= i <= n,
            left@.len() <= n,
            right@.len() <= n,
            -1 <= carry <= 1,
            subtract ==> carry <= 0,
            !subtract ==> carry >= 0,
            value_with_tail(digits@, limb_suffix(left@, i as int)
                + signed_right(limb_suffix(right@, i as int), subtract) + carry as int) == target,
        decreases n - i,
    {
        let a = read_small_limb(left, i) as i64;
        let b = read_small_limb(right, i) as i64;
        let word = a + if subtract { -b } else { b } + carry;
        let (digit, next_carry) = if word < 0 {
            ((word + 4294967296i64) as u32, -1i64)
        } else if word >= 4294967296i64 {
            ((word - 4294967296i64) as u32, 1i64)
        } else {
            (word as u32, 0i64)
        };
        proof {
            let index = i as int;
            lemma_advance_limb_suffix(left@, index);
            lemma_advance_limb_suffix(right@, index);
            let remaining = limb_suffix(left@, index + 1)
                + signed_right(limb_suffix(right@, index + 1), subtract) + next_carry as int;
            assert(word as int == digit as int + 4294967296int * next_carry as int);
            assert(limb_suffix(left@, index) + signed_right(limb_suffix(right@, index), subtract)
                + carry as int == digit as int + 4294967296int * remaining);
            lemma_append_limb(digits@, digit, remaining);
        }
        digits.push(digit);
        carry = next_carry;
        i += 1;
    }
    proof {
        if carry < 0 {
            lemma_negative_tail(digits@, carry as int);
            assert(false);
        }
    }
    if carry != 0 {
        proof {
            assert(carry == 1);
            lemma_append_limb(digits@, 1u32, 0);
        }
        digits.push(1);
    }
    proof { lemma_tail_zero(digits@); }
    digits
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

    pub(crate) fn from_i128(v: i128) -> (s: Self)
        ensures
            s.value() == v as int,
    {
        let mut remaining = abs_i128(v);
        let mut digits = Vec::new();
        let ghost magnitude = remaining as int;
        while remaining != 0
            invariant
                value_with_tail(digits@, remaining as int) == magnitude,
            decreases remaining,
        {
            let digit = (remaining % 4294967296u128) as u32;
            let high = remaining / 4294967296u128;
            proof {
                assert(remaining as int == digit as int + 4294967296int * high as int);
                lemma_append_limb(digits@, digit, high as int);
            }
            digits.push(digit);
            remaining = high;
        }
        proof { lemma_tail_zero(digits@); }
        Self::from_digits(v < 0, digits)
    }

    fn copy_signed(&self, negate: bool) -> (res: Self)
        ensures
            res.value() == if negate { -self.value() } else { self.value() },
    {
        let mut digits = Vec::with_capacity(self.digits.len());
        let mut i = 0;
        while i < self.digits.len()
            invariant
                i <= self.digits@.len(),
                digits@ == self.digits@.take(i as int),
            decreases self.digits.len() - i,
        {
            let word = self.digits[i];
            proof {
                assert(digits@.push(word) =~= self.digits@.take(i as int + 1));
            }
            digits.push(word);
            i += 1;
        }
        proof { assert(digits@ =~= self.digits@); }
        Self::from_digits(self.negative != negate, digits)
    }

    fn negated(&self) -> (res: Self)
        ensures
            res.value() == -self.value(),
    {
        self.copy_signed(true)
    }

    pub(crate) fn to_exact_int(&self) -> (res: ExactInt)
        ensures
            res.view_int() == self.value(),
    {
        if let Some(v) = self.try_to_i128() {
            return ExactInt::Small(v);
        }
        ExactInt::from_signed_limbs(self.copy_signed(false))
    }

    fn add_or_sub(&self, rhs: &Self, subtract: bool) -> (res: Self)
        ensures
            res.value() == self.value() + signed_right(rhs.value(), subtract),
    {
        let left = self.digits.as_slice();
        let right = rhs.digits.as_slice();
        let right_neg = rhs.negative != subtract;
        if self.negative == right_neg {
            return Self::from_digits(self.negative, combine_magnitudes(left, right, false));
        }
        proof {
            use_type_invariant(self);
            use_type_invariant(rhs);
        }
        if matches!(compare_magnitudes(left, right), Ordering::Less) {
            Self::from_digits(right_neg, combine_magnitudes(right, left, true))
        } else {
            Self::from_digits(self.negative, combine_magnitudes(left, right, true))
        }
    }

    pub(crate) fn try_to_i128(&self) -> (res: Option<i128>)
        ensures
            match res {
                Some(v) => v as int == self.value(),
                None => self.value() < i128::MIN as int || self.value() > i128::MAX as int,
            },
    {
        let magnitude = match self.value_to_u128() {
            Some(magnitude) => magnitude,
            None => return None,
        };
        if magnitude <= i128::MAX as u128 {
            let v = magnitude as i128;
            return Some(if self.negative { -v } else { v });
        }
        if self.negative && magnitude == i128::MAX as u128 + 1 {
            Some(i128::MIN)
        } else {
            None
        }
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

spec fn product_limb_weight(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 4294967296int * product_limb_weight((n - 1) as nat) }
}

proof fn lemma_product_limb_weight_add(x: nat, y: nat)
    ensures
        product_limb_weight(x + y) == product_limb_weight(x) * product_limb_weight(y),
    decreases x,
{
    if x > 0 {
        lemma_product_limb_weight_add((x - 1) as nat, y);
        let a = product_limb_weight((x - 1) as nat);
        let b = product_limb_weight(y);
        assert(product_limb_weight(x + y) == 4294967296int * (a * b));
        assert(4294967296int * (a * b) == (4294967296int * a) * b) by (nonlinear_arith);
    }
}

proof fn lemma_product_limb_append(digits: Seq<u32>, digit: u32)
    ensures
        limb_magnitude(digits.push(digit)) as int
            == limb_magnitude(digits) as int + product_limb_weight(digits.len()) * digit as int,
    decreases digits.len(),
{
    let next = digits.push(digit);
    unfold_limb_magnitude(next);
    if digits.len() == 0 {
        assert(next[0] == digit);
        assert(next.drop_first().len() == 0);
    } else {
        let low = digits.drop_first();
        assert(next[0] == digits[0]);
        assert(next.drop_first() =~= low.push(digit));
        lemma_product_limb_append(low, digit);
        unfold_limb_magnitude(digits);
        let m = limb_magnitude(low) as int;
        let w = product_limb_weight(low.len());
        let d = digit as int;
        assert(4294967296int * (m + w * d)
            == 4294967296int * m + (4294967296int * w) * d) by (nonlinear_arith);
    }
}

proof fn lemma_product_limb_update(digits: Seq<u32>, k: nat, digit: u32)
    requires
        k < digits.len(),
    ensures
        limb_magnitude(digits.update(k as int, digit)) as int
            == limb_magnitude(digits) as int
                + product_limb_weight(k) * (digit as int - digits[k as int] as int),
    decreases k,
{
    let next = digits.update(k as int, digit);
    unfold_limb_magnitude(digits);
    unfold_limb_magnitude(next);
    if k == 0 {
        assert(next[0] == digit);
        assert(next.drop_first() =~= digits.drop_first());
    } else {
        let low = digits.drop_first();
        let kp = (k - 1) as nat;
        assert(next[0] == digits[0]);
        assert(low[kp as int] == digits[k as int]);
        assert(next.drop_first() =~= low.update(kp as int, digit));
        lemma_product_limb_update(low, kp, digit);
        let m = limb_magnitude(low) as int;
        let w = product_limb_weight(kp);
        let d = digit as int - digits[k as int] as int;
        assert(4294967296int * (m + w * d)
            == 4294967296int * m + (4294967296int * w) * d) by (nonlinear_arith);
    }
}

proof fn lemma_product_limb_prefix(digits: Seq<u32>, k: nat)
    requires
        k < digits.len(),
    ensures
        limb_magnitude(digits.take((k + 1) as int)) as int
            == limb_magnitude(digits.take(k as int)) as int
                + product_limb_weight(k) * digits[k as int] as int,
{
    assert(digits.take((k + 1) as int) =~= digits.take(k as int).push(digits[k as int]));
    lemma_product_limb_append(digits.take(k as int), digits[k as int]);
}

proof fn lemma_product_limb_transfer(
    a: int, b: int, old_digit: int, carry: int, digit: int, next: int,
    left_weight: int, right_weight: int,
)
    requires
        a * b + old_digit + carry == digit + 4294967296int * next,
    ensures
        (left_weight * right_weight) * (digit - old_digit)
            + (4294967296int * (left_weight * right_weight)) * next
            - (left_weight * right_weight) * carry
            == (a * left_weight) * (right_weight * b),
{
    let w = left_weight * right_weight;
    assert(digit - old_digit + 4294967296int * next - carry == a * b);
    assert(w * (digit - old_digit + 4294967296int * next - carry) == w * (a * b));
    assert(w * (digit - old_digit + 4294967296int * next - carry)
        == w * (digit - old_digit) + (4294967296int * w) * next - w * carry)
        by (nonlinear_arith);
    assert((left_weight * right_weight) * (a * b)
        == (a * left_weight) * (right_weight * b)) by (nonlinear_arith);
}

impl SignedLimbs {
    fn mul_verified(&self, rhs: &Self) -> (s: Self)
        ensures
            s.value() == self.value() * rhs.value(),
    {
        let n = self.digits.len();
        let m = rhs.digits.len();
        let ghost left = self.digits@;
        let ghost right = rhs.digits@;
        if n == 0 || m == 0 {
            proof {
                use vstd::arithmetic::mul::lemma_mul_basics;
                if n == 0 {
                    assert(limb_magnitude(left) == 0);
                    assert(self.value() == 0);
                    lemma_mul_basics(rhs.value());
                } else {
                    assert(limb_magnitude(right) == 0);
                    assert(rhs.value() == 0);
                    lemma_mul_basics(self.value());
                }
            }
            return Self::from_digits(false, Vec::new());
        }

        let mut out = Vec::<u32>::new();
        // Keep room for exactly one row. Each completed row appends its carry.
        // This avoids computing the full product length in usize.
        while out.len() < m
            invariant
                out@.len() <= m,
                limb_magnitude(out@) == 0,
            decreases m - out@.len(),
        {
            proof { lemma_product_limb_append(out@, 0); }
            out.push(0);
        }

        let mut i = 0usize;
        proof {
            use vstd::arithmetic::mul::lemma_mul_basics;
            assert(left.take(0).len() == 0);
            assert(limb_magnitude(left.take(0)) == 0);
            lemma_mul_basics(limb_magnitude(right) as int);
        }
        while i < n
            invariant
                n == left.len(),
                m == right.len(),
                left == self.digits@,
                right == rhs.digits@,
                i <= n,
                out@.len() == i + m,
                limb_magnitude(out@) as int
                    == (limb_magnitude(left.take(i as int)) as int) * limb_magnitude(right) as int,
            decreases n - i,
        {
            let a = self.digits[i] as u64;
            let ghost initial = limb_magnitude(out@) as int;
            let ghost factor = a as int * product_limb_weight(i as nat);
            let mut j = 0usize;
            let mut carry = 0u32;
            let ghost row_len = out.len();
            proof {
                use vstd::arithmetic::mul::lemma_mul_basics;
                assert(right.take(0).len() == 0);
                assert(limb_magnitude(right.take(0)) == 0);
                lemma_mul_basics(factor);
                lemma_mul_basics(product_limb_weight(i as nat));
            }

            // Written digits plus the outstanding carry represent the old
            // accumulator plus this row's processed prefix.
            while j < m
                invariant
                    left == self.digits@,
                    right == rhs.digits@,
                    i < left.len(),
                    j <= m == right.len(),
                    a == left[i as int],
                    out@.len() == row_len,
                    row_len == i + m,
                    initial == limb_magnitude(left.take(i as int)) as int
                        * limb_magnitude(right) as int,
                    factor == (a as int) * product_limb_weight(i as nat),
                    limb_magnitude(out@) as int + product_limb_weight((i + j) as nat) * carry as int
                        == initial + factor * limb_magnitude(right.take(j as int)) as int,
                decreases m - j,
            {
                assert((i as int) + (j as int) < row_len);
                let k = i + j;
                let b = rhs.digits[j] as u64;
                let old_digit = out[k] as u64;
                proof {
                    use vstd::arithmetic::mul::lemma_mul_inequality;
                    lemma_mul_inequality(a as int, u32::MAX as int, b as int);
                    lemma_mul_inequality(b as int, u32::MAX as int, u32::MAX as int);
                    assert((a as int) * b as int + old_digit as int + carry as int <= u64::MAX);
                }
                let sum = a * b + old_digit + carry as u64;
                let digit = (sum % 4294967296u64) as u32;
                let next = (sum / 4294967296u64) as u32;
                proof {
                    use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
                    let old_out = out@;
                    let w = product_limb_weight(k as nat);
                    let u = product_limb_weight(i as nat);
                    let v = product_limb_weight(j as nat);
                    lemma_fundamental_div_mod(sum as int, 4294967296int);
                    assert(sum as int == digit as int + 4294967296int * next as int);
                    lemma_product_limb_prefix(right, j as nat);
                    lemma_product_limb_weight_add(i as nat, j as nat);
                    lemma_product_limb_update(old_out, k as nat, digit);
                    lemma_product_limb_transfer(
                        a as int, b as int, old_digit as int, carry as int,
                        digit as int, next as int, u, v,
                    );
                    assert(product_limb_weight((k + 1) as nat) == 4294967296int * w);
                    let prefix = limb_magnitude(right.take(j as int)) as int;
                    let delta = v * b as int;
                    assert(factor * (prefix + delta) == factor * prefix + factor * delta)
                        by (nonlinear_arith);
                    assert(limb_magnitude(old_out.update(k as int, digit)) as int
                        + product_limb_weight((k + 1) as nat) * next as int
                        == initial + factor * limb_magnitude(right.take((j + 1) as int)) as int);
                }
                out.set(k, digit);
                carry = next;
                j += 1;
            }

            proof {
                let r = limb_magnitude(right) as int;
                let prefix = limb_magnitude(left.take(i as int)) as int;
                let extended = limb_magnitude(left.take((i + 1) as int)) as int;
                let result = limb_magnitude(out@.push(carry)) as int;
                assert(j == m);
                assert(right.take(j as int) =~= right);
                assert(out@.len() == (i as nat) + (j as nat));
                lemma_product_limb_append(out@, carry);
                assert(result == initial + factor * r);
                assert(initial == prefix * r);

                lemma_product_limb_prefix(left, i as nat);
                let w = product_limb_weight(i as nat);
                assert(factor == w * a as int) by {
                    assert((a as int) * w == w * a as int) by (nonlinear_arith);
                }
                assert(left[i as int] as int == a as int);
                assert(extended == prefix + factor);
                assert((prefix + factor) * r == prefix * r + factor * r)
                    by (nonlinear_arith);
                assert(result == extended * r);
            }
            out.push(carry);
            i += 1;
        }

        let negative = self.negative != rhs.negative;
        let ghost magnitude = limb_magnitude(out@) as int;
        proof {
            assert(left.take(n as int) =~= left);
            let a = limb_magnitude(left) as int;
            let b = limb_magnitude(right) as int;
            assert(magnitude == a * b);
            assert(signed_limb_value(negative, out@) == self.value() * rhs.value()) by {
                if self.negative {
                    if rhs.negative {
                        assert((-a) * (-b) == a * b) by (nonlinear_arith);
                    } else {
                        assert((-a) * b == -(a * b)) by (nonlinear_arith);
                    }
                } else if rhs.negative {
                    assert(a * (-b) == -(a * b)) by (nonlinear_arith);
                }
            }
        }
        Self::from_digits(negative, out)
    }
}

pub(crate) fn compare_products(a: &SignedLimbs, b: &SignedLimbs, c: &SignedLimbs, d: &SignedLimbs) -> (o: Ordering)
    ensures
        match o {
            Ordering::Less => a.value() * b.value() < c.value() * d.value(),
            Ordering::Equal => a.value() * b.value() == c.value() * d.value(),
            Ordering::Greater => a.value() * b.value() > c.value() * d.value(),
        },
{
    let lhs = a.mul_verified(b);
    let rhs = c.mul_verified(d);
    lhs.compare_with_big(&rhs)
}

struct BigIntData {
    raw: OnceLock<(BigInt,)>,
    magnitude: SignedLimbs,
}

pub struct BigIntVal {
    inner: Arc<BigIntData>,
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

    pub(crate) fn to_signed_limbs(&self) -> (res: SignedLimbs)
        ensures
            res.value() == self.view_int(),
    {
        match self {
            Self::Small(n) => SignedLimbs::from_i128(*n),
            Self::Big(b) => b.inner.magnitude.copy_signed(false),
        }
    }

    fn from_signed_limbs(limbs: SignedLimbs) -> (res: Self)
        ensures
            res.view_int() == limbs.value(),
    {
        match limbs.try_to_i128() {
            Some(n) => ExactInt::Small(n),
            None => {
                ExactInt::Big(BigIntVal {
                    inner: Arc::new(BigIntData { raw: OnceLock::default(), magnitude: limbs }),
                })
            },
        }
    }

    fn add_or_sub_large(&self, rhs: &Self, subtract: bool) -> (res: Self)
        ensures
            res.view_int() == self.view_int() + signed_right(rhs.view_int(), subtract),
    {
        let limbs = match (self, rhs) {
            (ExactInt::Small(a), ExactInt::Small(b)) =>
                SignedLimbs::from_i128(*a).add_or_sub(&SignedLimbs::from_i128(*b), subtract),
            (ExactInt::Small(a), ExactInt::Big(b)) =>
                SignedLimbs::from_i128(*a).add_or_sub(&b.inner.magnitude, subtract),
            (ExactInt::Big(a), ExactInt::Small(b)) =>
                a.inner.magnitude.add_or_sub(&SignedLimbs::from_i128(*b), subtract),
            (ExactInt::Big(a), ExactInt::Big(b)) =>
                a.inner.magnitude.add_or_sub(&b.inner.magnitude, subtract),
        };
        Self::from_signed_limbs(limbs)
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

    pub fn clone_int(&self) -> (res: Self)
        ensures
            res == *self,
            res.view_int() == self.view_int(),
    {
        match self {
            ExactInt::Small(v) => ExactInt::Small(*v),
            ExactInt::Big(b) => ExactInt::Big(BigIntVal { inner: b.inner.clone() }),
        }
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

    pub fn neg(&self) -> (res: Self)
        ensures
            res.view_int() == -self.view_int(),
    {
        match self {
            ExactInt::Small(v) => {
                if *v != i128::MIN {
                    ExactInt::Small(-*v)
                } else {
                    Self::from_signed_limbs(SignedLimbs::from_i128(*v).negated())
                }
            },
            ExactInt::Big(b) => Self::from_signed_limbs(b.inner.magnitude.negated()),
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

    pub fn add(&self, rhs: &Self) -> (res: Self)
        ensures
            res.view_int() == self.view_int() + rhs.view_int(),
    {
        if let (ExactInt::Small(a), ExactInt::Small(b)) = (self, rhs) {
            if let Some(value) = a.checked_add(*b) {
                return ExactInt::Small(value);
            }
        }
        self.add_or_sub_large(rhs, false)
    }

    pub fn sub(&self, rhs: &Self) -> (res: Self)
        ensures
            res.view_int() == self.view_int() - rhs.view_int(),
    {
        if let (ExactInt::Small(a), ExactInt::Small(b)) = (self, rhs) {
            if let Some(value) = a.checked_sub(*b) {
                return ExactInt::Small(value);
            }
        }
        self.add_or_sub_large(rhs, true)
    }

    pub fn mul(&self, rhs: &Self) -> (res: Self)
        ensures
            res.view_int() == self.view_int() * rhs.view_int(),
    {
        let product = match (self, rhs) {
            (ExactInt::Small(a), ExactInt::Small(b)) => {
                if let Some(value) = a.checked_mul(*b) {
                    return ExactInt::Small(value);
                }
                SignedLimbs::from_i128(*a).mul_verified(&SignedLimbs::from_i128(*b))
            },
            (ExactInt::Small(a), ExactInt::Big(b)) =>
                SignedLimbs::from_i128(*a).mul_verified(&b.inner.magnitude),
            (ExactInt::Big(a), ExactInt::Small(b)) =>
                a.inner.magnitude.mul_verified(&SignedLimbs::from_i128(*b)),
            (ExactInt::Big(a), ExactInt::Big(b)) =>
                a.inner.magnitude.mul_verified(&b.inner.magnitude),
        };
        Self::from_signed_limbs(product)
    }

    /// Euclidean `(q, r)` for strictly positive divisor `d > 0`: `d * q + r == self` and `0 <= r < d`.
    pub fn div_rem_euclid_pos(&self, d: &Self) -> (res: (Self, Self))
        requires
            d.view_int() > 0,
        ensures
            d.view_int() * res.0.view_int() + res.1.view_int() == self.view_int(),
            0 <= res.1.view_int() && res.1.view_int() < d.view_int(),
            res.0.view_int() == self.view_int() / d.view_int(),
            res.1.view_int() == self.view_int() % d.view_int(),
    {
        if let (ExactInt::Small(a), ExactInt::Small(b)) = (self, d) {
            assert!(*b > 0, "divisor must be strictly positive");
            return Self::div_rem_euclid_small(*a, *b);
        }
        assert!(d.is_positive(), "divisor must be strictly positive");
        let (q, r) = match self {
            ExactInt::Small(a) => Self::divide_magnitude(&SignedLimbs::from_i128(*a), d),
            ExactInt::Big(a) => Self::divide_magnitude(&a.inner.magnitude, d),
        };
        let res = if !self.is_negative() {
            (q, r)
        } else if r.is_zero() {
            (q.neg(), r)
        } else {
            (q.neg().sub(&Self::one()), d.sub(&r))
        };
        proof {
            let a = self.view_int();
            let b = d.view_int();
            let q0 = q.view_int();
            let r0 = r.view_int();
            let q1 = res.0.view_int();
            let r1 = res.1.view_int();
            assert(b * q1 + r1 == a) by (nonlinear_arith)
                requires
                    b * q0 + r0 == if a < 0 { -a } else { a },
                    if a >= 0 { q1 == q0 && r1 == r0 }
                    else if r0 == 0 { q1 == -q0 && r1 == 0 }
                    else { q1 == -q0 - 1 && r1 == b - r0 },
            ;
            vstd::arithmetic::mul::lemma_mul_is_commutative(b, q1);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a, b, q1, r1);
        }
        res
    }

    fn div_rem_euclid_small(a: i128, d: i128) -> (res: (Self, Self))
        requires
            d > 0,
        ensures
            d as int * res.0.view_int() + res.1.view_int() == a as int,
            0 <= res.1.view_int() && res.1.view_int() < d,
            res.0.view_int() == (a as int) / (d as int),
            res.1.view_int() == (a as int) % (d as int),
    {
        proof {
            use vstd::arithmetic::div_mod::*;
            let n = a as int;
            let b = d as int;
            let lo = i128::MIN as int;
            let hi = i128::MAX as int;
            assert(lo * b <= n <= hi * b) by (nonlinear_arith)
                requires lo <= n <= hi, lo <= 0, hi >= 0, b >= 1;
            lemma_fundamental_div_mod_converse(lo * b, b, lo, 0);
            lemma_fundamental_div_mod_converse(hi * b, b, hi, 0);
            lemma_div_is_ordered(lo * b, n, b);
            lemma_div_is_ordered(n, hi * b, b);
            lemma_mod_bound(n, b);
            lemma_fundamental_div_mod(n, b);
        }
        let q = a.checked_div_euclid(d).unwrap();
        let r = a.checked_rem_euclid(d).unwrap();
        (ExactInt::Small(q), ExactInt::Small(r))
    }

    // A prefix shorter than the normalized divisor cannot contribute a
    // quotient digit. Seed the remainder once instead of shifting in all
    // those bits during each Euclidean step on similarly sized integers.
    fn division_prefix(words: &Vec<u32>, d: &Self) -> (p: (usize, Self))
        requires
            d.view_int() > 0,
        ensures
            p.0 <= words.len(),
            0 <= p.1.view_int() < d.view_int(),
            p.1.view_int() == limb_magnitude(words@.skip(p.0 as int)),
    {
        if let Self::Big(v) = d {
            let divisor = &v.inner.magnitude;
            proof {
                use_type_invariant(divisor);
                assert(limb_magnitude(divisor.digits@) == d.view_int());
                if divisor.digits.len() == 0 {
                    assert(limb_magnitude(divisor.digits@) == 0);
                }
            }
            let max_prefix = divisor.digits.len() - 1;
            let index = if words.len() > max_prefix { words.len() - max_prefix } else { 0 };
            let mut prefix = Vec::<u32>::with_capacity(words.len() - index);
            let mut i = index;
            while i < words.len()
                invariant
                    index <= i <= words.len(),
                    prefix@ == words@.subrange(index as int, i as int),
                decreases words.len() - i,
            {
                proof {
                    assert(prefix@.push(words@[i as int])
                        =~= words@.subrange(index as int, i as int + 1));
                }
                prefix.push(words[i]);
                i += 1;
            }
            proof {
                assert(prefix@ =~= words@.skip(index as int));
                lemma_magnitude_less_by_length(prefix@, divisor.digits@);
            }
            return (index, Self::from_signed_limbs(SignedLimbs::from_digits(false, prefix)));
        }
        proof { assert(words@.skip(words.len() as int) =~= Seq::<u32>::empty()); }
        (words.len(), Self::zero())
    }

    // Scan the dividend from most significant word to least significant word.
    // Write each quotient word once and keep only the current remainder.
    fn divide_magnitude(limbs: &SignedLimbs, d: &Self) -> (res: (Self, Self))
        requires
            d.view_int() > 0,
        ensures
            d.view_int() * res.0.view_int() + res.1.view_int()
                == if limbs.value() < 0 { -limbs.value() } else { limbs.value() },
            0 <= res.1.view_int() && res.1.view_int() < d.view_int(),
    {
        let words = &limbs.digits;
        let machine_divisor = d.try_to_usize();
        let (mut index, mut rem) = Self::division_prefix(words, d);
        let mut quotient_words = vec![0u32; index];
        proof {
            assert(quotient_words@.skip(index as int) =~= Seq::<u32>::empty());
            assert(limb_magnitude(Seq::<u32>::empty()) == 0);
        }
        while index > 0
            invariant
                index <= quotient_words.len() <= words.len(),
                d.view_int() > 0,
                machine_divisor.is_some() ==> d.view_int() == machine_divisor.unwrap() as int,
                0 <= rem.view_int() < d.view_int(),
                limb_magnitude(words@.skip(index as int)) as int
                    == d.view_int() * (limb_magnitude(quotient_words@.skip(index as int)) as int)
                        + rem.view_int(),
            decreases index,
        {
            index -= 1;
            let word = words[index];
            let ghost old_quotient = quotient_words@.skip(index as int + 1);
            let ghost old_remainder = rem.view_int();
            let (qword, next_rem) = match machine_divisor {
                Some(divisor) => {
                    let remainder = rem.try_to_usize().unwrap();
                    Self::divide_word_by_usize(word, remainder, divisor)
                },
                None => Self::divide_word(word, rem, d),
            };
            rem = next_rem;
            quotient_words[index] = qword;
            proof {
                assert(quotient_words@.skip(index as int).drop_first() =~= old_quotient);
                assert(words@.skip(index as int).drop_first() =~= words@.skip(index as int + 1));
                assert(quotient_words@.skip(index as int)[0] == qword);
                assert(words@.skip(index as int)[0] == word);
                unfold_limb_magnitude(quotient_words@.skip(index as int));
                unfold_limb_magnitude(words@.skip(index as int));
                let b = d.view_int();
                let q_prev = limb_magnitude(old_quotient) as int;
                let x_prev = limb_magnitude(words@.skip(index as int + 1)) as int;
                assert(
                    word as int + 4294967296int * x_prev
                        == b * (qword as int + 4294967296int * q_prev) + rem.view_int()
                ) by (nonlinear_arith)
                    requires
                        x_prev == b * q_prev + old_remainder,
                        4294967296int * old_remainder + word as int
                            == b * qword as int + rem.view_int(),
                ;
            }
        }
        proof {
            assert(words@.skip(0) =~= words@);
            assert(quotient_words@.skip(0) =~= quotient_words@);
        }
        (Self::from_signed_limbs(SignedLimbs::from_digits(false, quotient_words)), rem)
    }

    // A word appended to a usize remainder fits in u128 on every supported
    // target. This keeps division by small constants linear in the word count.
    fn divide_word_by_usize(word: u32, remainder: usize, divisor: usize) -> (res: (u32, Self))
        requires
            remainder < divisor,
        ensures
            4294967296int * remainder as int + word as int
                == divisor as int * res.0 as int + res.1.view_int(),
            0 <= res.1.view_int() && res.1.view_int() < divisor,
    {
        proof { assert(usize::BITS <= 64); }
        let n = 4294967296u128 * remainder as u128 + word as u128;
        let q = n / divisor as u128;
        let r = n % divisor as u128;
        proof {
            use vstd::arithmetic::div_mod::*;
            use vstd::arithmetic::mul::lemma_mul_is_commutative;
            let d = divisor as int;
            let qmax = u32::MAX as int;
            let top = qmax * d + d - 1;
            assert(n <= top) by (nonlinear_arith)
                requires
                    n == 4294967296int * remainder as int + word as int,
                    remainder < divisor, word <= u32::MAX, top == qmax * d + d - 1,
                    d == divisor as int, qmax == u32::MAX as int;
            lemma_fundamental_div_mod_converse(top, d, qmax, d - 1);
            lemma_div_is_ordered(n as int, top, d);
            assert(q <= u32::MAX);
            lemma_mod_bound(n as int, d);
            lemma_fundamental_div_mod(n as int, d);
            lemma_mul_is_commutative(q as int, d);
        }
        (q as u32, Self::from_usize(r as usize))
    }

    // Append one base-2^32 word to the remainder, emitting one quotient word.
    fn divide_word(word: u32, initial: Self, d: &Self) -> (res: (u32, Self))
        requires
            d.view_int() > 0,
            0 <= initial.view_int() < d.view_int(),
        ensures
            4294967296int * initial.view_int() + word as int
                == d.view_int() * res.0 as int + res.1.view_int(),
            0 <= res.1.view_int() && res.1.view_int() < d.view_int(),
    {
        let ghost initial_rem = initial.view_int();
        let mut rem = initial;
        let mut bits = 32u32;
        let mut place = 4294967296u64;
        let mut tail = word as u64;
        let mut quotient = 0u64;
        proof { vstd::arithmetic::power2::lemma2_to64(); }
        while bits > 0
            invariant
                d.view_int() > 0,
                bits <= 32,
                place == vstd::arithmetic::power2::pow2(bits as nat),
                place > 0,
                0 <= tail < place,
                quotient < 4294967296,
                (quotient as int + 1) * place <= 4294967296,
                0 <= rem.view_int() < d.view_int(),
                4294967296int * initial_rem + word
                    == (d.view_int() * quotient + rem.view_int()) * place + tail,
            decreases bits,
        {
            proof {
                vstd::arithmetic::power2::lemma_pow2_unfold(bits as nat);
                vstd::arithmetic::power2::lemma_pow2_pos((bits - 1) as nat);
            }
            let half = place / 2;
            let bit = if tail >= half { 1u64 } else { 0u64 };
            let ghost prev_tail = tail as int;
            if bit == 1 { tail -= half; }
            let ghost prev_rem = rem.view_int();
            rem = rem.add(&rem);
            assert(rem.view_int() == 2 * prev_rem);
            if bit == 1 { rem = rem.add(&Self::one()); }
            assert(rem.view_int() == 2 * prev_rem + bit);
            let take = !rem.lt_int(d);
            if take {
                rem = rem.sub(d);
                assert(rem.view_int() == 2 * prev_rem + bit - d.view_int());
            }
            let ghost prev_q = quotient as int;
            let output_bit = if take { 1u64 } else { 0u64 };
            quotient = 2 * quotient + output_bit;
            proof {
                let b = d.view_int();
                let q = quotient as int;
                let r = rem.view_int();
                let output_bit = if take { 1int } else { 0int };
                assert(q == 2 * prev_q + output_bit);
                assert(output_bit * b == if take { b } else { 0 }) by (nonlinear_arith)
                    requires output_bit == if take { 1int } else { 0int };
                assert(r == (2 * prev_rem + bit) - output_bit * b);
                assert(b * q + r == 2 * (b * prev_q + prev_rem) + bit) by (nonlinear_arith)
                    requires q == 2 * prev_q + output_bit,
                        r == (2 * prev_rem + bit) - output_bit * b;
                assert((b * q + r) * half + tail
                    == (b * prev_q + prev_rem) * place + prev_tail) by (nonlinear_arith)
                    requires b * q + r == 2 * (b * prev_q + prev_rem) + bit,
                        place == 2 * half, tail == prev_tail - bit * half;
                assert((q + 1) * half <= 4294967296) by (nonlinear_arith)
                    requires
                        (prev_q + 1) * place <= 4294967296,
                        q == 2 * prev_q + output_bit, output_bit <= 1,
                        place == 2 * half, half > 0;
                assert(q < 4294967296) by (nonlinear_arith)
                    requires (q + 1) * half <= 4294967296, half > 0, q >= 0;
            }
            bits -= 1;
            place = half;
        }
        proof {
            vstd::arithmetic::power2::lemma2_to64();
            assert(place == 1 && tail == 0);
            let rhs = d.view_int() * quotient + rem.view_int();
            vstd::arithmetic::mul::lemma_mul_basics(rhs);
            assert(4294967296int * initial_rem + word == rhs);
        }
        (quotient as u32, rem)
    }

    pub(crate) fn compare_verified(&self, rhs: &Self) -> (o: Ordering)
        ensures
            match o {
                Ordering::Less => self.view_int() < rhs.view_int(),
                Ordering::Equal => self.view_int() == rhs.view_int(),
                Ordering::Greater => self.view_int() > rhs.view_int(),
            },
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
    use num_traits::Zero;

    fn assert_normalized_result(actual: ExactInt, expected: BigInt) {
        assert_eq!(actual.to_bigint(), expected);
        assert_eq!(matches!(actual, ExactInt::Small(_)), expected.to_i128().is_some());
    }

    #[test]
    fn arithmetic_initializes_shared_native_integer_on_first_borrow() {
        let ExactInt::Big(value) = ExactInt::from_i128(i128::MAX).add(&ExactInt::one()) else {
            panic!("expected promotion to a big integer");
        };
        let other = value.clone();
        assert!(value.inner.raw.get().is_none());
        std::thread::scope(|scope| {
            let from_other = scope.spawn(|| &other.0);
            let from_value = &value.0;
            assert_eq!(from_value, &(BigInt::from(1u8) << 127usize));
            assert!(std::ptr::eq(from_value, from_other.join().unwrap()));
        });
    }

    #[test]
    fn exact_int_arithmetic_normalizes_signed_limb_results() {
        let highest_i128_bit = BigInt::from(1u8) << 127usize;
        let wide_word_boundary = BigInt::from(1u8) << 288usize;
        let pairs = [
            (BigInt::from(i128::MIN), BigInt::from(-1)),
            (BigInt::from(i128::MIN), BigInt::from(1)),
            (BigInt::from(i128::MAX), BigInt::from(-1)),
            (BigInt::from(i128::MAX), BigInt::from(1)),
            (highest_i128_bit.clone(), BigInt::from(0)),
            (-highest_i128_bit, BigInt::from(0)),
            (&wide_word_boundary - 1u8, BigInt::from(1)),
            (wide_word_boundary.clone(), BigInt::from(1)),
            (wide_word_boundary.clone(), -(&wide_word_boundary - 1u8)),
            (wide_word_boundary.clone(), wide_word_boundary),
        ];
        for (lhs, rhs) in pairs {
            for lhs in [lhs.clone(), -lhs] {
                for rhs in [rhs.clone(), -&rhs] {
                    let raw = ExactInt::Big(BigIntVal(lhs.clone()));
                    let raw_clone = raw.clone_int();
                    if let (ExactInt::Big(a), ExactInt::Big(b)) = (&raw, &raw_clone) {
                        assert!(std::ptr::eq(&a.0, &b.0));
                    } else {
                        panic!("cloning a big value changed its representation");
                    }
                    for x in [raw, ExactInt::from_bigint(lhs.clone())] {
                        assert_normalized_result(x.neg(), -&lhs);
                        for y in [ExactInt::Big(BigIntVal(rhs.clone())), ExactInt::from_bigint(rhs.clone())] {
                            assert_normalized_result(x.add(&y), &lhs + &rhs);
                            assert_normalized_result(x.sub(&y), &lhs - &rhs);
                            assert_normalized_result(y.sub(&x), &rhs - &lhs);
                        }
                    }
                }
            }
        }
    }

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
