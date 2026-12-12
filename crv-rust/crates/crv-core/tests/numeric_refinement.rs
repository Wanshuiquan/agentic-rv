use std::cmp::Ordering;

use crv_core::{ExactInt, ExactRat, int_num::BigIntVal, num::BigRat};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::ToPrimitive;

fn power_of_two(exponent: usize) -> BigInt {
    BigInt::from(1u8) << exponent
}

fn assert_normalized_int(result: ExactInt, expected: &BigInt) {
    match (result, expected.to_i128()) {
        (ExactInt::Small(value), Some(small)) => assert_eq!(value, small),
        (ExactInt::Big(value), None) => assert_eq!(&value.0, expected),
        (actual, _) => panic!("wrong integer representation for {expected}: {actual:?}"),
    }
}

#[test]
fn integer_arithmetic_matches_backend_across_limb_boundaries() {
    // All-one magnitudes force carry propagation, while lone high bits exercise
    // borrow propagation through zero limbs.
    let mut values = vec![
        BigInt::from(0u8),
        BigInt::from(1u8),
        BigInt::from(-1i8),
        BigInt::from(i128::MIN),
        BigInt::from(i128::MAX),
    ];
    for bits in [32, 64, 128, 257, 1024] {
        let power = power_of_two(bits);
        values.extend([&power - 1u8, -(&power - 1u8), power.clone(), -power]);
    }

    for a in &values {
        for lhs in [
            ExactInt::from_bigint(a.clone()),
            ExactInt::Big(BigIntVal(a.clone())),
        ] {
            let cloned = lhs.clone_int();
            assert_eq!(cloned, lhs);
            assert_eq!(cloned.to_bigint(), *a);
            if let ExactInt::Big(_) = lhs {
                let ExactInt::Big(raw) = cloned else {
                    panic!("cloning changed the integer variant");
                };
                assert_eq!(&raw.0, a);
            }

            assert_normalized_int(lhs.neg(), &-a);
            for b in &values {
                let sum = a + b;
                let difference = a - b;
                let product = a * b;
                for rhs in [
                    ExactInt::from_bigint(b.clone()),
                    ExactInt::Big(BigIntVal(b.clone())),
                ] {
                    assert_normalized_int(lhs.add(&rhs), &sum);
                    assert_normalized_int(lhs.sub(&rhs), &difference);
                    assert_normalized_int(lhs.mul(&rhs), &product);
                }
            }
        }
    }
}

fn raw_rat(num: &BigInt, den: &BigInt) -> ExactRat {
    ExactRat::Big(BigRat(BigRational::new_raw(num.clone(), den.clone())))
}

fn raw_rat_parts(value: &ExactRat) -> (BigInt, BigInt) {
    match value {
        ExactRat::Small { num, den } => (BigInt::from(*num), BigInt::from(*den)),
        ExactRat::Big(value) => (value.0.numer().clone(), value.0.denom().clone()),
    }
}

#[test]
fn rational_comparison_and_negation_match_backend_with_positive_denominators() {
    let wide = power_of_two(1024);
    let common = power_of_two(256) - 1u8;
    let mut cases = Vec::new();
    for (num, den) in [
        (0, 1),
        (0, i128::MAX),
        (1, 3),
        (2, 6),
        (-1, 3),
        (i128::MIN, 1),
        (i128::MAX, 1),
        (i128::MAX, i128::MAX - 1),
        (i128::MAX - 1, i128::MAX),
    ] {
        let num_big = BigInt::from(num);
        let den_big = BigInt::from(den);
        cases.push((
            ExactRat::Small { num, den },
            BigRational::new(num_big.clone(), den_big.clone()),
        ));
        cases.push((
            raw_rat(&num_big, &den_big),
            BigRational::new(num_big, den_big),
        ));
    }
    for (num, den) in [
        (BigInt::from(0u8), wide.clone()),
        (common.clone(), &common * 3u8),
        (-&common, &common * 3u8),
        (&wide - 1u8, wide.clone()),
        (wide.clone(), &wide + 1u8),
        (wide.clone(), &wide - 1u8),
        (-&wide, &wide + 1u8),
        (-wide, BigInt::from(1u8)),
    ] {
        cases.push((raw_rat(&num, &den), BigRational::new(num, den)));
    }

    for (lhs, a) in &cases {
        let cloned = lhs.clone_rat();
        assert_eq!(&cloned, lhs);
        assert_eq!(raw_rat_parts(&cloned), raw_rat_parts(lhs));

        let (num, den) = raw_rat_parts(&lhs.neg());
        assert!(den > BigInt::from(0u8));
        assert_eq!(BigRational::new(num, den), -a);

        for (rhs, b) in &cases {
            let expected = a.cmp(b);
            assert_eq!(lhs.cmp_rat(rhs), expected, "{a} versus {b}");
            assert_eq!(lhs.lt_rat(rhs), expected == Ordering::Less);
            assert_eq!(lhs.le_rat(rhs), expected != Ordering::Greater);
            assert_eq!(lhs.eq_rat(rhs), expected == Ordering::Equal);
            assert_eq!(lhs.cmp(rhs), expected);
        }
    }
}

#[test]
fn rational_constructor_matches_backend_at_signed_i128_limits() {
    for num in [0, 1, -1, i128::MIN, i128::MAX] {
        for den in [1, -1, i128::MIN, i128::MAX] {
            let expected = BigRational::new(BigInt::from(num), BigInt::from(den));
            let actual = ExactRat::new(num, den);
            let fits = expected.numer().to_i128().is_some() && expected.denom().to_i128().is_some();
            assert_eq!(
                matches!(actual, ExactRat::Small { .. }),
                fits,
                "{num}/{den}"
            );
            let (n, d) = raw_rat_parts(&actual);
            assert_eq!(
                (&n, &d),
                (expected.numer(), expected.denom()),
                "{num}/{den}"
            );
        }
    }
}

#[test]
fn rational_total_order_preserves_raw_invalid_denominator_order() {
    let wide = power_of_two(513);
    let mut cases = Vec::new();
    for (num, den) in [
        (1, -3),
        (2, -6),
        (-1, -3),
        (i128::MIN, -3),
        (i128::MAX, -3),
        (0, 0),
        (1, 0),
        (-1, 0),
        (-1, 3),
        (1, 3),
    ] {
        let num_big = BigInt::from(num);
        let den_big = BigInt::from(den);
        cases.push((
            ExactRat::Small { num, den },
            (den_big.clone(), num_big.clone()),
        ));
        cases.push((raw_rat(&num_big, &den_big), (den_big, num_big)));
    }
    for (num, den) in [
        (wide.clone(), BigInt::from(-3i8)),
        (-&wide, BigInt::from(0u8)),
        (BigInt::from(1u8), -wide),
    ] {
        cases.push((raw_rat(&num, &den), (den, num)));
    }

    let zero = BigInt::from(0u8);
    for (lhs, (left_den, left_num)) in &cases {
        let (num, den) = raw_rat_parts(&lhs.clone_rat());
        assert_eq!((&num, &den), (left_num, left_den));

        for (rhs, (right_den, right_num)) in &cases {
            let expected = match (left_den > &zero, right_den > &zero) {
                (true, true) => BigRational::new(left_num.clone(), left_den.clone())
                    .cmp(&BigRational::new(right_num.clone(), right_den.clone())),
                (false, false) => (left_den, left_num).cmp(&(right_den, right_num)),
                (true, false) => Ordering::Greater,
                (false, true) => Ordering::Less,
            };
            assert_eq!(lhs.cmp(rhs), expected);
            assert_eq!(lhs.cmp_rat(rhs), expected);
            assert_eq!(lhs == rhs, expected == Ordering::Equal);
        }
    }
}

#[test]
fn euclidean_division_matches_backend_for_positive_divisors() {
    let edge = power_of_two(128);
    let far = power_of_two(1024);
    let numerators = [
        BigInt::from(0u8),
        BigInt::from(i128::MIN),
        BigInt::from(i128::MIN + 1),
        BigInt::from(i128::MAX),
        &edge + 1u8,
        -&edge,
        -(&edge + 1u8),
        &far - 1u8,
        -(&far + 1u8),
    ];
    let denominators = [
        BigInt::from(1u8),
        BigInt::from(3u8),
        power_of_two(32),
        BigInt::from(i128::MAX),
        edge.clone(),
        edge + 1u8,
        &far - 1u8,
        far + 1u8,
    ];

    for a in &numerators {
        for d in &denominators {
            let expected_r = ((a % d) + d) % d;
            let expected_q = (a - &expected_r) / d;
            for x in [
                ExactInt::from_bigint(a.clone()),
                ExactInt::Big(BigIntVal(a.clone())),
            ] {
                for y in [
                    ExactInt::from_bigint(d.clone()),
                    ExactInt::Big(BigIntVal(d.clone())),
                ] {
                    let (q, r) = x.div_rem_euclid_pos(&y);
                    assert_normalized_int(q, &expected_q);
                    assert_normalized_int(r, &expected_r);
                }
            }
        }
    }
}
