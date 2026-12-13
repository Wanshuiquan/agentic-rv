//! Exact rational arithmetic (`ExactRat`): normalized `i128` fast path with
//! overflow-safe promotion to signed arbitrary-precision limbs.
//!
//! Corresponds to `ℚ` in `crv-lean/` and Section 4 of `algorithm/02-parallel-and-online-algorithms.md`.

use std::cmp::Ordering;
use std::fmt;
use std::sync::{Arc, OnceLock};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive};
use vstd::prelude::*;

use crate::int_num::{ExactInt, SignedLimbs, compare_products};

/// Import native numerator and denominator digits without reducing the pair.
/// Preserve even invalid raw denominators for validation and total ordering.
/// Verified arithmetic uses the limbs. Imported values retain their original
/// native payload, and arithmetic results materialize that payload when borrowed.
#[allow(non_snake_case)]
pub fn BigRat(value: BigRational) -> BigRat {
    fn digits(value: &BigInt) -> SignedLimbs {
        let (sign, digits) = value.to_u32_digits();
        SignedLimbs::from_digits(sign == num_bigint::Sign::Minus, digits)
    }
    let numerator = digits(value.numer());
    let denominator = digits(value.denom());
    BigRat {
        inner: Arc::new(BigRatData { raw: OnceLock::from((value,)), numerator, denominator }),
    }
}

impl std::ops::Deref for BigRat {
    type Target = (BigRational,);

    fn deref(&self) -> &Self::Target {
        self.inner.raw.get_or_init(|| {
            (
                BigRational::new_raw(
                    self.inner.numerator.to_native(),
                    self.inner.denominator.to_native(),
                ),
            )
        })
    }
}

impl Clone for BigRat {
    fn clone(&self) -> Self {
        self.clone_verified()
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

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExBigRatio<T>(num_rational::Ratio<T>);

struct BigRatData {
    raw: OnceLock<(BigRational,)>,
    numerator: SignedLimbs,
    denominator: SignedLimbs,
}

pub struct BigRat {
    inner: Arc<BigRatData>,
}

pub open spec fn big_rat_view(b: BigRat) -> (int, int) {
    b.value_spec()
}

impl BigRat {
    fn clone_verified(&self) -> (res: Self)
        ensures
            res == *self,
    {
        Self { inner: self.inner.clone() }
    }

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

pub open spec fn rat_cmp_keys(a: (int, int), b: (int, int)) -> (int, int) {
    if rat_wf(a) && rat_wf(b) {
        (a.0 * b.1, b.0 * a.1)
    } else if rat_wf(a) || rat_wf(b) || a.1 != b.1 {
        (a.1, b.1)
    } else {
        (a.0, b.0)
    }
}

spec fn compare_rat_order(o: Ordering, a: int, b: int) -> bool {
    match o {
        Ordering::Less => a < b,
        Ordering::Equal => a == b,
        Ordering::Greater => a > b,
    }
}

fn compare_rat_small(a: i128, b: i128) -> (o: Ordering)
    ensures
        compare_rat_order(o, a as int, b as int),
{
    if a < b {
        Ordering::Less
    } else if a > b {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

enum ComparisonLimb<'a> {
    Borrowed(&'a SignedLimbs),
    Owned(SignedLimbs),
}

impl<'a> ComparisonLimb<'a> {
    spec fn value(&self) -> int {
        match self {
            Self::Borrowed(limbs) => limbs.value(),
            Self::Owned(limbs) => limbs.value(),
        }
    }

    fn as_limbs(&self) -> (limbs: &SignedLimbs)
        ensures
            limbs.value() == self.value(),
    {
        match self {
            Self::Borrowed(limbs) => *limbs,
            Self::Owned(limbs) => limbs,
        }
    }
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

spec fn rat_common_divisor(n: int, d: int, factor: int) -> bool {
    n % factor == 0 && d % factor == 0
}

spec fn rat_reduced(n: int, d: int) -> bool {
    forall|factor: int| factor > 0 && #[trigger] rat_common_divisor(n, d, factor) ==> factor == 1
}

proof fn lemma_rat_gcd_step(a: int, b: int, q: int, r: int, factor: int)
    requires
        factor > 0,
        a == b * q + r,
    ensures
        rat_common_divisor(a, b, factor) == rat_common_divisor(b, r, factor),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish};
    if b % factor == 0 {
        lemma_fundamental_div_mod(b, factor);
        let quotient = b / factor;
        let multiple = quotient * q;
        assert(a == factor * multiple + r) by (nonlinear_arith)
            requires a == b * q + r, b == factor * quotient, multiple == quotient * q;
        lemma_mod_multiples_vanish(multiple, r, factor);
    }
}

fn rat_gcd_verified(n: &ExactInt, d: &ExactInt) -> (gcd: ExactInt)
    requires
        n.view_int() >= 0,
        d.view_int() > 0,
    ensures
        gcd.view_int() > 0,
        forall|k: int| k > 0 ==> #[trigger] rat_common_divisor(n.view_int(), d.view_int(), k)
            == (gcd.view_int() % k == 0),
{
    let mut a = n.clone_int();
    let mut b = d.clone_int();
    while !b.is_zero()
        invariant
            a.view_int() >= 0,
            b.view_int() >= 0,
            a.view_int() > 0 || b.view_int() > 0,
            forall|k: int| k > 0 ==> #[trigger] rat_common_divisor(a.view_int(), b.view_int(), k)
                == rat_common_divisor(n.view_int(), d.view_int(), k),
        decreases b.view_int(),
    {
        let (_q, r) = a.div_rem_euclid_pos(&b);
        proof {
            assert forall|k: int| k > 0 implies #[trigger] rat_common_divisor(b.view_int(), r.view_int(), k)
                == rat_common_divisor(n.view_int(), d.view_int(), k) by {
                lemma_rat_gcd_step(a.view_int(), b.view_int(), _q.view_int(), r.view_int(), k);
            };
        }
        a = b;
        b = r;
    }
    proof {
        assert forall|k: int| k > 0 implies #[trigger] rat_common_divisor(n.view_int(), d.view_int(), k)
            == (a.view_int() % k == 0) by {
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(0, k);
            assert(rat_common_divisor(a.view_int(), b.view_int(), k)
                == rat_common_divisor(n.view_int(), d.view_int(), k));
        };
    }
    a
}

proof fn lemma_rat_divisor_le(n: int, factor: int)
    requires
        n > 0,
        factor > 0,
        n % factor == 0,
    ensures
        factor <= n,
{
    if n < factor {
        vstd::arithmetic::div_mod::lemma_small_mod(n as nat, factor as nat);
    }
}

proof fn lemma_rat_cancel_factor(n: int, factor: int, common: int)
    requires
        factor > 0,
        common > 0,
        n % common == 0,
    ensures
        (n * factor) % (common * factor) == 0,
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
    lemma_fundamental_div_mod(n, common);
    assert(common * factor > 0) by (nonlinear_arith)
        requires common > 0, factor > 0;
    assert(n * factor == (n / common) * (common * factor)) by (nonlinear_arith)
        requires n == common * (n / common);
    lemma_mod_multiples_basic(n / common, common * factor);
}

proof fn lemma_rat_reduced_pair(n: int, d: int, reduced_n: int, reduced_d: int, gcd: int)
    requires
        gcd > 0,
        n == gcd * reduced_n,
        d == gcd * reduced_d,
        forall|k: int| k > 0 ==> #[trigger] rat_common_divisor(n, d, k) == (gcd % k == 0),
    ensures
        rat_reduced(reduced_n, reduced_d),
        rat_reduced(-reduced_n, reduced_d),
{
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
    assert forall|k: int| k > 0 && #[trigger] rat_common_divisor(reduced_n, reduced_d, k)
        implies k == 1 by {
        lemma_rat_cancel_factor(reduced_n, gcd, k);
        lemma_rat_cancel_factor(reduced_d, gcd, k);
        let f = k * gcd;
        vstd::arithmetic::mul::lemma_mul_strictly_positive(k, gcd);
        vstd::arithmetic::mul::lemma_mul_is_commutative(gcd, reduced_n);
        vstd::arithmetic::mul::lemma_mul_is_commutative(gcd, reduced_d);
        assert(rat_common_divisor(n, d, f));
        lemma_rat_divisor_le(gcd, f);
        assert(k <= 1) by (nonlinear_arith)
            requires f <= gcd, f == k * gcd, gcd > 0;
    };
    assert forall|k: int| k > 0 && #[trigger] rat_common_divisor(-reduced_n, reduced_d, k)
        implies k == 1 by {
        lemma_fundamental_div_mod(-reduced_n, k);
        let q = -((-reduced_n) / k);
        assert(reduced_n == q * k) by (nonlinear_arith)
            requires -reduced_n == k * ((-reduced_n) / k), q == -((-reduced_n) / k);
        lemma_mod_multiples_basic(q, k);
        assert(rat_common_divisor(reduced_n, reduced_d, k));
    };
}

fn rat_gcd_small(n: i128, d: i128) -> (gcd: i128)
    requires
        n >= 0,
        d > 0,
    ensures
        gcd > 0,
        forall|k: int| k > 0 ==> #[trigger] rat_common_divisor(n as int, d as int, k)
            == (gcd as int % k == 0),
{
    let mut a = n;
    let mut b = d;
    while b != 0
        invariant
            a >= 0,
            b >= 0,
            a > 0 || b > 0,
            forall|k: int| k > 0 ==> #[trigger] rat_common_divisor(a as int, b as int, k)
                == rat_common_divisor(n as int, d as int, k),
        decreases b,
    {
        let r = a % b;
        proof {
            let quotient = a as int / b as int;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, b as int);
            assert forall|k: int| k > 0 implies #[trigger] rat_common_divisor(b as int, r as int, k)
                == rat_common_divisor(n as int, d as int, k) by {
                lemma_rat_gcd_step(a as int, b as int, quotient, r as int, k);
            };
        }
        a = b;
        b = r;
    }
    proof {
        assert forall|k: int| k > 0 implies #[trigger] rat_common_divisor(n as int, d as int, k)
            == (a as int % k == 0) by {
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(0, k);
            assert(rat_common_divisor(a as int, b as int, k)
                == rat_common_divisor(n as int, d as int, k));
        };
    }
    a
}

proof fn lemma_rat_unit_reduced(n: int)
    ensures
        rat_reduced(n, 1),
{
    assert forall|k: int| k > 0 && #[trigger] rat_common_divisor(n, 1, k)
        implies k == 1 by {
            lemma_rat_divisor_le(1, k);
        };
}

fn reduce_small(num: i128, den: i128) -> (r: ExactRat)
    requires
        den != 0,
        den != i128::MIN,
        num != i128::MIN,
    ensures
        r.wf(),
        r.view_rat().0 * (den as int) == (num as int) * r.view_rat().1,
        rat_reduced(r.view_rat().0, r.view_rat().1),
{
    if num == 0 {
        proof {
            lemma_rat_unit_reduced(0);
            assert(0int * (den as int) == (num as int) * 1int) by (nonlinear_arith)
                requires num == 0;
        }
        return ExactRat::Small { num: 0, den: 1 };
    }
    if den == 1 || den == -1 {
        let rn = if den > 0 { num } else { -num };
        proof { lemma_rat_unit_reduced(rn as int); }
        return ExactRat::Small { num: rn, den: 1 };
    }

    let nn = if num >= 0 { num } else { -num };
    let dd = if den > 0 { den } else { -den };
    let gcd = rat_gcd_small(nn, dd);
    let quotient = nn / gcd;
    let rd = dd / gcd;
    let rn = if (num < 0) != (den < 0) { -quotient } else { quotient };
    proof {
        use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_self_0};
        let g = gcd as int;
        let n = nn as int;
        let d = dd as int;
        let q = quotient as int;
        let s = rd as int;
        let p = rn as int;
        let source_n = num as int;
        let source_d = den as int;

        lemma_mod_self_0(g);
        assert(rat_common_divisor(n, d, g));
        lemma_fundamental_div_mod(n, g);
        lemma_fundamental_div_mod(d, g);
        lemma_rat_reduced_pair(n, d, q, s, g);
        assert(s > 0) by (nonlinear_arith)
            requires d > 0, g > 0, d == g * s;
        assert(p * source_d == source_n * s) by (nonlinear_arith)
            requires
                (if source_d < 0 { -source_d } else { source_d }) == g * s,
                (if source_n < 0 { -source_n } else { source_n }) == g * q,
                p == if (source_n < 0) != (source_d < 0) { -q } else { q };
        assert(rat_reduced(p, s));
    }
    ExactRat::Small { num: rn, den: rd }
}

#[derive(Debug, Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum ExactRat {
    Small { num: i128, den: i128 },
    Big(BigRat),
}

#[verifier::spinoff_prover]
fn integer_sqrt_floor(n: &ExactInt) -> (root: ExactInt)
    requires n.view_int() >= 0,
    ensures 0 <= root.view_int(),
        root.view_int() * root.view_int() <= n.view_int()
            < (root.view_int() + 1) * (root.view_int() + 1),
{
    let one = ExactInt::one();
    let two = ExactInt::from_i128(2);
    let mut lo = ExactInt::zero();
    let mut hi = n.add(&one);
    assert(n.view_int() < hi.view_int()*hi.view_int()) by (nonlinear_arith)
        requires n.view_int() >= 0, hi.view_int() == n.view_int()+1;
    loop
        invariant
            n.view_int() >= 0,
            0 <= lo.view_int() < hi.view_int(),
            lo.view_int()*lo.view_int() <= n.view_int() < hi.view_int()*hi.view_int(),
            one.view_int() == 1, two.view_int() == 2,
        decreases hi.view_int() - lo.view_int(),
    {
        if hi.eq_int(&lo.add(&one)) { return lo; }
        let sum = lo.add(&hi);
        let (mid, _) = sum.div_rem_euclid_pos(&two);
        assert(lo.view_int() < mid.view_int() < hi.view_int());
        if mid.mul(&mid).le_int(n) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
}

/// A Euclidean reduction produces integer factors with a Bézout identity.
#[verifier::spinoff_prover]
proof fn lemma_primitive_integer_pair(a: int, b: int) -> (parts: (int,int,int,int,int))
    requires b >= 0, b == 0 ==> a > 0,
    ensures
        parts.0 > 0, a == parts.0*parts.1, b == parts.0*parts.2,
        parts.3*parts.1 + parts.4*parts.2 == 1,
    decreases b,
{
    if b == 0 {
        assert(a*1 == a && a*0 == 0 && 1*1+0*0 == 1) by (nonlinear_arith);
        return (a,1,0,1,0);
    }
    let q = a/b;
    let r = a%b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a,b);
    let (g,u,v,x,y) = lemma_primitive_integer_pair(b,r);
    assert(a == g*(q*u+v) && b == g*u && y*(q*u+v)+(x-y*q)*u == 1)
        by (nonlinear_arith)
        requires a == b*q+r, b == g*u, r == g*v, x*u+y*v == 1;
    (g,q*u+v,u,y,x-y*q)
}

proof fn lemma_square_of_sum(a: int,b: int)
    ensures (a+b)*(a+b) == a*a+2*a*b+b*b,
{
    assert((a+b)*(a+b) == a*a+2*a*b+b*b) by (nonlinear_arith);
}

proof fn lemma_product_square(a: int,b: int)
    ensures (a*b)*(a*b) == (a*a)*(b*b),
{
    assert((a*b)*(a*b) == (a*a)*(b*b)) by (nonlinear_arith);
}

proof fn lemma_group_cross_product(a:int,b:int,c:int,d:int)
    ensures 2*a*b*(c*d) == (2*a*c*b)*d,
{
    use vstd::arithmetic::mul::{lemma_mul_is_associative,lemma_mul_is_commutative};
    let e = 2*a;
    lemma_mul_is_associative(e*b,c,d);
    lemma_mul_is_associative(e,b,c);
    lemma_mul_is_commutative(b,c);
    lemma_mul_is_associative(e,c,b);
}

proof fn lemma_square_expansion(x:int,y:int,u:int,v:int)
    ensures (x*u+y*v)*(x*u+y*v) == x*x*(u*u)+v*(2*x*y*u+y*y*v),
{
    use vstd::arithmetic::mul::{lemma_mul_is_associative,lemma_mul_is_commutative,lemma_mul_is_distributive_add};
    let a=x*u;
    let b=y*v;
    lemma_square_of_sum(a,b);
    lemma_product_square(x,u);
    lemma_product_square(y,v);
    lemma_mul_is_associative(2,x,u);
    lemma_group_cross_product(x,u,y,v);
    lemma_mul_is_associative(y*y,v,v);
    lemma_mul_is_commutative(2*x*y*u,v);
    lemma_mul_is_commutative(y*y*v,v);
    lemma_mul_is_distributive_add(v,2*x*y*u,y*y*v);
}

#[verifier::spinoff_prover]
proof fn lemma_rational_square_int(n: int, d: int, p: int, q: int) -> (k: int)
    requires d > 0, q > 0, rat_eq(rat_mul((p,q),(p,q)), (n,d)),
    ensures k >= 0, k*k == n*d,
{
    let a = p*d;
    assert(a*a == n*d*q*q) by (nonlinear_arith)
        requires a == p*d, (p*p)*d == n*(q*q);
    let (g,u,v,x,y) = lemma_primitive_integer_pair(a,q);
    assert(u*u == n*d*v*v && v > 0) by (nonlinear_arith)
        requires g > 0, a == g*u, q == g*v, a*a == n*d*q*q, q > 0;
    let n_times_d = n*d;
    let x_sq = x*x;
    let rest = 2*x*y*u+y*y*v;
    let w = x*u+y*v;
    lemma_square_expansion(x,y,u,v);
    assert(u*u == n_times_d*(v*v)) by (nonlinear_arith)
        requires u*u == n*d*v*v, n_times_d == n*d;
    let factor = x_sq*n_times_d*v+rest;
    assert(1 == x_sq*(u*u)+v*rest);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add(v,x_sq*n_times_d*v,rest);
    vstd::arithmetic::mul::lemma_mul_is_commutative(v,x_sq*n_times_d*v);
    vstd::arithmetic::mul::lemma_mul_is_associative(x_sq*n_times_d,v,v);
    vstd::arithmetic::mul::lemma_mul_is_associative(x_sq,n_times_d,v*v);
    assert(v*factor == 1);
    assert(factor >= 1 && v == 1) by (nonlinear_arith)
        requires v > 0, v*factor == 1;
    let k = if u >= 0 {u} else {-u};
    assert(k*k == n*d) by (nonlinear_arith)
        requires k == u || k == -u, u*u == n*d*v*v, v == 1;
    k
}

impl ExactRat {
    /// Exact nonnegative square root, when the rational value is a square.
    #[verifier::spinoff_prover]
    pub(crate) fn exact_sqrt(&self) -> (root: Option<Self>)
        requires self.wf(),
        ensures
            root.is_some() <==> (exists|p: int, q: int| q > 0 &&
                #[trigger] rat_eq(rat_mul((p, q), (p, q)), self.view_rat())),
            root.is_some() ==> root.unwrap().wf() &&
                rat_eq(rat_mul(root.unwrap().view_rat(), root.unwrap().view_rat()), self.view_rat()),
    {
        proof {
            assert forall|p: int, q: int| q > 0 &&
                #[trigger] rat_eq(rat_mul((p,q),(p,q)), self.view_rat()) implies
                exists|k: int| k >= 0 && #[trigger] (k*k) == self.view_rat().0*self.view_rat().1 by {
                let (n,d) = self.view_rat();
                let k = lemma_rational_square_int(n,d,p,q);
                assert(k*k == n*d);
            }
        }
        let (numerator, denominator) = self.exact_parts();
        let product = numerator.mul(&denominator);
        if product.is_negative() {
            assert forall|k: int| k >= 0 implies #[trigger] (k*k) != product.view_int() by {
                assert(k*k >= 0) by (nonlinear_arith);
            }
            return None;
        }
        let k = integer_sqrt_floor(&product);
        if !k.mul(&k).eq_int(&product) {
            proof {
                assert forall|j: int| j >= 0 implies #[trigger] (j*j) != product.view_int() by {
                    let s = k.view_int();
                    let p = product.view_int();
                    if j <= s {
                        assert(j*j < p) by (nonlinear_arith)
                            requires 0 <= j <= s, s*s < p;
                    } else {
                        assert(j*j > p) by (nonlinear_arith)
                            requires 0 <= s && s+1 <= j && p < (s+1)*(s+1);
                    }
                }
            }
            return None;
        }
        let root = Self::from_pair_verified(k.clone_int(),denominator);
        proof {
            let (n,d) = self.view_rat();
            let (a,b) = root.view_rat();
            let s = k.view_int();
            assert(s >= 0 && s*s == n*d);
            assert((a*a)*d == n*(b*b)) by (nonlinear_arith)
                requires d > 0, a*d == s*b, s*s == n*d;
            assert(b > 0 && rat_eq(rat_mul((a,b),(a,b)),self.view_rat()));
        }
        Some(root)
    }

    fn exact_parts(&self) -> (p: (ExactInt, ExactInt))
        ensures
            p.0.view_int() == self.view_rat().0,
            p.1.view_int() == self.view_rat().1,
    {
        match self {
            Self::Small { num, den } => (ExactInt::Small(*num), ExactInt::Small(*den)),
            Self::Big(b) => (b.inner.numerator.to_exact_int(), b.inner.denominator.to_exact_int()),
        }
    }

    fn pack_big_pair(n: ExactInt, d: ExactInt) -> (r: Self)
        ensures
            r.view_rat() == (n.view_int(), d.view_int()),
    {
        let numerator = n.to_signed_limbs();
        let denominator = d.to_signed_limbs();
        Self::Big(BigRat {
            inner: Arc::new(BigRatData { raw: OnceLock::default(), numerator, denominator }),
        })
    }

    fn pack_pair(n: ExactInt, d: ExactInt) -> (r: Self)
        ensures
            r.view_rat() == (n.view_int(), d.view_int()),
    {
        match (&n, &d) {
            (ExactInt::Small(num), ExactInt::Small(den)) => Self::Small { num: *num, den: *den },
            _ => Self::pack_big_pair(n, d),
        }
    }
}

proof fn lemma_rat_eq_scaled_pair(
    r: (int, int), n: int, d: int, scale: int,
)
    requires
        rat_eq(r, (n, d)),
    ensures
        rat_eq(r, (n * scale, d * scale)),
{
    let (a, b) = r;
    assert(a * (d * scale) == (a * d) * scale) by (nonlinear_arith);
    assert((n * scale) * b == (n * b) * scale) by (nonlinear_arith);
}

proof fn lemma_rat_eq_same_den_add(r: (int, int), a: int, b: int, d: int)
    requires
        rat_eq(r, (a + b, d)),
    ensures
        rat_eq(r, rat_add((a, d), (b, d))),
{
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(d, a, b);
    lemma_rat_eq_scaled_pair(r, a + b, d, d);
}

proof fn lemma_rat_eq_same_den_sub(r: (int, int), a: int, b: int, d: int)
    requires
        rat_eq(r, (a - b, d)),
    ensures
        rat_eq(r, rat_sub((a, d), (b, d))),
{
    vstd::arithmetic::mul::lemma_mul_is_distributive_sub_other_way(d, a, b);
    lemma_rat_eq_scaled_pair(r, a - b, d, d);
}

proof fn lemma_rat_div_cross_product(a: (int, int), b: (int, int), q: (int, int))
    requires
        rat_eq(q, (a.0 * b.1, a.1 * b.0)),
    ensures
        q.0 * b.0 * a.1 == a.0 * b.1 * q.1,
{
    let den_left = a.1;
    let num_right = b.0;
    let num_q = q.0;
    assert(num_q * num_right * den_left == num_q * (den_left * num_right))
        by (nonlinear_arith);
}

impl ExactRat {
    pub fn add(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_add(self.view_rat(), rhs.view_rat())),
    {
        if let (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) = (self, rhs) {
            if *d1 == *d2 {
                if let Some(num) = n1.checked_add(*n2) {
                    let r = Self::new(num, *d1);
                    proof { lemma_rat_eq_same_den_add(r.view_rat(), *n1 as int, *n2 as int, *d1 as int); }
                    return r;
                }
            }
            if let (Some(a), Some(b), Some(den)) = (n1.checked_mul(*d2), n2.checked_mul(*d1), d1.checked_mul(*d2)) {
                if let Some(num) = a.checked_add(b) {
                    assert(den > 0) by (nonlinear_arith)
                        requires *d1 > 0, *d2 > 0, den as int == (*d1 as int) * (*d2 as int);
                    return Self::new(num, den);
                }
            }
        }

        let (n1, d1) = self.exact_parts();
        let (n2, d2) = rhs.exact_parts();
        if d1.eq_int(&d2) {
            let ghost common_den = d1.view_int();
            let r = Self::from_pair_verified(n1.add(&n2), d1);
            proof { lemma_rat_eq_same_den_add(r.view_rat(), n1.view_int(), n2.view_int(), common_den); }
            return r;
        }
        let num = n1.mul(&d2).add(&n2.mul(&d1));
        let den = d1.mul(&d2);
        assert(den.view_int() > 0) by (nonlinear_arith)
            requires d1.view_int() > 0, d2.view_int() > 0,
                den.view_int() == d1.view_int() * d2.view_int();
        Self::from_pair_verified(num, den)
    }

    pub fn sub(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_sub(self.view_rat(), rhs.view_rat())),
    {
        if let (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) = (self, rhs) {
            if *d1 == *d2 {
                if let Some(num) = n1.checked_sub(*n2) {
                    let r = Self::new(num, *d1);
                    proof { lemma_rat_eq_same_den_sub(r.view_rat(), *n1 as int, *n2 as int, *d1 as int); }
                    return r;
                }
            }
            if let (Some(a), Some(b), Some(den)) = (n1.checked_mul(*d2), n2.checked_mul(*d1), d1.checked_mul(*d2)) {
                if let Some(num) = a.checked_sub(b) {
                    assert(den > 0) by (nonlinear_arith)
                        requires *d1 > 0, *d2 > 0, den as int == (*d1 as int) * (*d2 as int);
                    return Self::new(num, den);
                }
            }
        }

        let (n1, d1) = self.exact_parts();
        let (n2, d2) = rhs.exact_parts();
        if d1.eq_int(&d2) {
            let ghost common_den = d1.view_int();
            let r = Self::from_pair_verified(n1.sub(&n2), d1);
            proof { lemma_rat_eq_same_den_sub(r.view_rat(), n1.view_int(), n2.view_int(), common_den); }
            return r;
        }
        let num = n1.mul(&d2).sub(&n2.mul(&d1));
        let den = d1.mul(&d2);
        assert(den.view_int() > 0) by (nonlinear_arith)
            requires d1.view_int() > 0, d2.view_int() > 0,
                den.view_int() == d1.view_int() * d2.view_int();
        Self::from_pair_verified(num, den)
    }

    pub fn mul(&self, rhs: &Self) -> (res: Self)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_mul(self.view_rat(), rhs.view_rat())),
    {
        if let (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) = (self, rhs) {
            if let (Some(num), Some(den)) = (n1.checked_mul(*n2), d1.checked_mul(*d2)) {
                assert(den > 0) by (nonlinear_arith)
                    requires *d1 > 0, *d2 > 0, den as int == (*d1 as int) * (*d2 as int);
                return Self::new(num, den);
            }
        }

        let (n1, d1) = self.exact_parts();
        let (n2, d2) = rhs.exact_parts();
        let num = n1.mul(&n2);
        let den = d1.mul(&d2);
        assert(den.view_int() > 0) by (nonlinear_arith)
            requires d1.view_int() > 0, d2.view_int() > 0,
                den.view_int() == d1.view_int() * d2.view_int();
        Self::from_pair_verified(num, den)
    }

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
        proof { vstd::arithmetic::mul::lemma_mul_basics(rhs.view_rat().0); }
        if let (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) = (self, rhs) {
            if let (Some(num), Some(den)) = (n1.checked_mul(*d2), d1.checked_mul(*n2)) {
                assert(den != 0) by (nonlinear_arith)
                    requires *d1 > 0, *n2 != 0, den as int == (*d1 as int) * (*n2 as int);
                let q = Self::new(num, den);
                proof {
                    if den < 0 {
                        // The constructor compares against the pair with both signs flipped.
                        lemma_rat_eq_scaled_pair(q.view_rat(), -(num as int), -(den as int), -1);
                        let n = num as int;
                        let d = den as int;
                        assert(((-n) * (-1int), (-d) * (-1int)) == (n, d)) by (nonlinear_arith);
                    }
                    lemma_rat_div_cross_product(self.view_rat(), rhs.view_rat(), q.view_rat());
                }
                return Some(q);
            }
        }

        // A raw Small denominator of zero was rejected by the former
        // conversion to a reduced rational when the checked fast path failed.
        if let Self::Small { den: 0, .. } = rhs {
            panic!("denominator == 0");
        }
        let (n1, d1) = self.exact_parts();
        let (n2, d2) = rhs.exact_parts();
        let num = n1.mul(&d2);
        let den = d1.mul(&n2);
        assert(den.view_int() != 0) by (nonlinear_arith)
            requires d1.view_int() > 0, n2.view_int() != 0,
                den.view_int() == d1.view_int() * n2.view_int();
        let q = Self::from_pair_verified(num, den);
        proof { lemma_rat_div_cross_product(self.view_rat(), rhs.view_rat(), q.view_rat()); }
        Some(q)
    }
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

    pub fn clone_rat(&self) -> (res: Self)
        ensures
            res == *self,
    {
        match self {
            ExactRat::Small { num, den } => ExactRat::Small { num: *num, den: *den },
            ExactRat::Big(r) => ExactRat::Big(r.clone_verified()),
        }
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

    fn from_pair_verified(n: ExactInt, d: ExactInt) -> (r: Self)
        requires
            d.view_int() != 0,
        ensures
            r.wf(),
            r.view_rat().0 * d.view_int() == n.view_int() * r.view_rat().1,
            rat_reduced(r.view_rat().0, r.view_rat().1),
    {
        // A raw Rust caller can violate the arithmetic preconditions.
        // Never construct a rational result with a zero denominator.
        if d.is_zero() {
            panic!("ExactRat denominator cannot be zero");
        }
        if n.is_zero() {
            proof {
                assert forall|k: int| k > 0 && #[trigger] rat_common_divisor(0, 1, k)
                    implies k == 1 by {
                    lemma_rat_divisor_le(1, k);
                };
            }
            return Self::zero();
        }
        let negative = n.is_negative() != d.is_negative();
        let abs_n = n.abs_int();
        let abs_d = d.abs_int();
        let gcd = rat_gcd_verified(&abs_n, &abs_d);
        let (q, _re_n) = abs_n.div_rem_euclid_pos(&gcd);
        let (rd, _re_d) = abs_d.div_rem_euclid_pos(&gcd);
        proof {
            let g = gcd.view_int();
            let nn = abs_n.view_int();
            let dd = abs_d.view_int();
            vstd::arithmetic::div_mod::lemma_mod_self_0(g);
            assert(rat_common_divisor(nn, dd, g));
            assert(_re_n.view_int() == 0);
            assert(_re_d.view_int() == 0);
            lemma_rat_reduced_pair(nn, dd, q.view_int(), rd.view_int(), g);
            assert(rd.view_int() > 0) by (nonlinear_arith)
                requires dd > 0, g > 0, dd == g * rd.view_int();
        }
        let rn = if negative { q.neg() } else { q.clone_int() };
        proof {
            let nn = n.view_int();
            let dd = d.view_int();
            let p = rn.view_int();
            let s = rd.view_int();
            let g = gcd.view_int();
            assert(p * dd == nn * s) by (nonlinear_arith)
                requires
                    (if dd < 0 { -dd } else { dd }) == g * s,
                    (if nn < 0 { -nn } else { nn }) == g * q.view_int(),
                    p == if (nn < 0) != (dd < 0) { -q.view_int() } else { q.view_int() };
            assert(rat_reduced(p, s));
        }
        let r = Self::pack_pair(rn, rd);
        proof {
            match r { ExactRat::Small { .. } => {}, ExactRat::Big(_) => {} }
        }
        r
    }

    pub fn new(num: i128, den: i128) -> (res: Self)
        requires
            den != 0,
        ensures
            res.wf(),
            den > 0 ==> rat_eq(res.view_rat(), (num as int, den as int)),
            den < 0 ==> rat_eq(res.view_rat(), (-(num as int), -(den as int))),
    {
        if den == 0 {
            panic!("ExactRat denominator cannot be zero");
        }
        let r = if num != i128::MIN && den != i128::MIN {
            reduce_small(num, den)
        } else {
            Self::from_pair_verified(ExactInt::from_i128(num), ExactInt::from_i128(den))
        };
        proof {
            if den < 0 {
                assert(r.view_rat().0 * (-(den as int)) == (-(num as int)) * r.view_rat().1)
                    by (nonlinear_arith)
                    requires r.view_rat().0 * (den as int) == (num as int) * r.view_rat().1;
            }
        }
        r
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

    pub fn neg(&self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res.wf(),
            rat_eq(res.view_rat(), rat_neg(self.view_rat())),
    {
        match self {
            Self::Small { num, den } => {
                if *num != i128::MIN {
                    Self::Small { num: -*num, den: *den }
                } else if *den == 0 {
                    panic!("denominator == 0");
                } else if *den == i128::MIN {
                    // This raw invalid pair normalizes to 1 before negation.
                    Self::pack_big_pair(ExactInt::from_i128(-1), ExactInt::from_i128(1))
                } else {
                    // The overflow path always returns Big, even if reduction
                    // leaves a numerator and denominator that fit in i128.
                    let reduced = Self::new(*num, -*den);
                    let (n, d) = reduced.exact_parts();
                    Self::pack_big_pair(n, d)
                }
            }
            Self::Big(_) => {
                let (n, d) = self.exact_parts();
                let neg = n.neg();
                if d.is_positive() { Self::pack_pair(neg, d) }
                else { Self::pack_big_pair(neg, d) }
            }
        }
    }

    fn comparison_parts(&self) -> (parts: (ComparisonLimb<'_>, ComparisonLimb<'_>))
        ensures
            parts.0.value() == self.view_rat().0,
            parts.1.value() == self.view_rat().1,
    {
        match self {
            Self::Small { num, den } => (
                ComparisonLimb::Owned(SignedLimbs::from_i128(*num)),
                ComparisonLimb::Owned(SignedLimbs::from_i128(*den)),
            ),
            Self::Big(r) => (
                ComparisonLimb::Borrowed(&r.inner.numerator),
                ComparisonLimb::Borrowed(&r.inner.denominator),
            ),
        }
    }

    pub fn cmp_rat(&self, other: &Self) -> (o: Ordering)
        ensures
            match o {
                Ordering::Less => rat_cmp_keys(self.view_rat(), other.view_rat()).0 < rat_cmp_keys(self.view_rat(), other.view_rat()).1,
                Ordering::Equal => rat_cmp_keys(self.view_rat(), other.view_rat()).0 == rat_cmp_keys(self.view_rat(), other.view_rat()).1,
                Ordering::Greater => rat_cmp_keys(self.view_rat(), other.view_rat()).0 > rat_cmp_keys(self.view_rat(), other.view_rat()).1,
            },
    {
        let awf = match self {
            Self::Small { den, .. } => *den > 0,
            Self::Big(r) => r.den_is_positive(),
        };
        let bwf = match other {
            Self::Small { den, .. } => *den > 0,
            Self::Big(r) => r.den_is_positive(),
        };
        if awf && !bwf {
            return Ordering::Greater;
        }
        if !awf && bwf {
            return Ordering::Less;
        }
        if let (Self::Small { num: n1, den: d1 }, Self::Small { num: n2, den: d2 }) = (self, other) {
            if !awf {
                return if *d1 == *d2 {
                    compare_rat_small(*n1, *n2)
                } else {
                    compare_rat_small(*d1, *d2)
                };
            }
            if *d1 == *d2 {
                let order = compare_rat_small(*n1, *n2);
                proof {
                    let den = *d1 as int;
                    match order {
                        Ordering::Less => vstd::arithmetic::mul::lemma_mul_strict_inequality(
                            *n1 as int, *n2 as int, den,
                        ),
                        Ordering::Greater => vstd::arithmetic::mul::lemma_mul_strict_inequality(
                            *n2 as int, *n1 as int, den,
                        ),
                        Ordering::Equal => {},
                    }
                }
                return order;
            }
            if let (Some(lhs), Some(rhs)) = (n1.checked_mul(*d2), n2.checked_mul(*d1)) {
                return compare_rat_small(lhs, rhs);
            }
        }
        let (an, ad) = self.comparison_parts();
        let (bn, bd) = other.comparison_parts();
        if awf {
            compare_products(an.as_limbs(), bd.as_limbs(), bn.as_limbs(), ad.as_limbs())
        } else {
            let one = SignedLimbs::from_i128(1);
            let order = compare_products(ad.as_limbs(), &one, bd.as_limbs(), &one);
            if let Ordering::Equal = order {
                compare_products(an.as_limbs(), &one, bn.as_limbs(), &one)
            } else {
                order
            }
        }
    }

    pub fn lt_rat(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == rat_lt(self.view_rat(), rhs.view_rat()),
    {
        matches!(self.cmp_rat(rhs), Ordering::Less)
    }

    pub fn le_rat(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == rat_le(self.view_rat(), rhs.view_rat()),
    {
        !matches!(self.cmp_rat(rhs), Ordering::Greater)
    }

    pub fn eq_rat(&self, rhs: &Self) -> (b: bool)
        requires
            self.wf(),
            rhs.wf(),
        ensures
            b == rat_eq(self.view_rat(), rhs.view_rat()),
    {
        matches!(self.cmp_rat(rhs), Ordering::Equal)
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
    use num_traits::Zero;

    #[test]
    fn arithmetic_initializes_shared_native_ratio_on_first_borrow() {
        let ExactRat::Big(value) = ExactRat::new(1, i128::MIN) else {
            panic!("expected promotion to a big rational");
        };
        let other = value.clone();
        assert!(value.inner.raw.get().is_none());
        std::thread::scope(|scope| {
            let from_other = scope.spawn(|| &other.0);
            let from_value = &value.0;
            assert_eq!(from_value.numer(), &BigInt::from(-1i8));
            assert_eq!(from_value.denom(), &(BigInt::from(1u8) << 127usize));
            assert!(std::ptr::eq(from_value, from_other.join().unwrap()));
        });
    }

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
