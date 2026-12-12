use crv_core::{ExactRat, num::BigRat};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{ToPrimitive, Zero};

#[derive(Debug, PartialEq, Eq)]
struct Representation {
    is_big: bool,
    numerator: BigInt,
    denominator: BigInt,
}

impl Representation {
    fn of(value: &ExactRat) -> Self {
        match value {
            ExactRat::Small { num, den } => Self {
                is_big: false,
                numerator: BigInt::from(*num),
                denominator: BigInt::from(*den),
            },
            ExactRat::Big(value) => Self {
                is_big: true,
                numerator: value.0.numer().clone(),
                denominator: value.0.denom().clone(),
            },
        }
    }

    fn rational(&self) -> BigRational {
        BigRational::new(self.numerator.clone(), self.denominator.clone())
    }
}

fn raw_big(numerator: BigInt, denominator: BigInt) -> ExactRat {
    ExactRat::Big(BigRat(BigRational::new_raw(numerator, denominator)))
}

fn assert_normalized(
    actual: ExactRat,
    expected: BigRational,
    lhs: &BigRational,
    op: &str,
    rhs: &BigRational,
) {
    let want_big = expected.numer().to_i128().is_none() || expected.denom().to_i128().is_none();
    assert_eq!(
        Representation::of(&actual),
        Representation {
            is_big: want_big,
            numerator: expected.numer().clone(),
            denominator: expected.denom().clone(),
        },
        "{lhs} {op} {rhs}",
    );
}

#[test]
fn arithmetic_matches_canonical_big_rational() {
    let mut cases: Vec<ExactRat> = [
        (0, 1),
        (0, i128::MAX),
        (1, 1),
        (-1, 1),
        (i128::MIN, 1),
        (i128::MAX, 1),
        (i128::MAX, 2),
        (i128::MIN, i128::MAX),
        (i128::MAX, i128::MAX - 1),
        (3, 7),
        (-3, 7),
        (7, 3),
        (-7, 3),
        (12, 28),
    ]
    .into_iter()
    .map(|(num, den)| ExactRat::Small { num, den })
    .collect();

    let wide = BigInt::from(1u8) << 1024usize;
    let nearby = &wide + 1u8;
    cases.extend([
        raw_big(BigInt::from(0u8), wide.clone()),
        // These explicit Big operands can return to Small by cancellation,
        // either with each other or with the matching Small fractions above.
        raw_big(&wide * 3u8, &wide * 7u8),
        raw_big(-(&wide * 3u8), &wide * 7u8),
        raw_big(wide.clone(), nearby.clone()),
        raw_big(nearby.clone(), wide.clone()),
        raw_big(-nearby, wide.clone()),
        raw_big(wide.clone(), BigInt::from(1u8)),
        raw_big(-wide, BigInt::from(1u8)),
    ]);

    for lhs in &cases {
        let lhs_before = Representation::of(lhs);
        let a = lhs_before.rational();
        for rhs in &cases {
            let rhs_before = Representation::of(rhs);
            let b = rhs_before.rational();
            assert_normalized(lhs.add(rhs), &a + &b, &a, "+", &b);
            assert_normalized(lhs.sub(rhs), &a - &b, &a, "-", &b);
            assert_normalized(lhs.mul(rhs), &a * &b, &a, "*", &b);
            if b.is_zero() {
                assert!(lhs.div_checked(rhs).is_none(), "{a} / {b}");
            } else {
                let quotient = lhs.div_checked(rhs).unwrap_or_else(|| panic!("{a} / {b}"));
                assert_normalized(quotient, &a / &b, &a, "/", &b);
            }
            assert_eq!(Representation::of(lhs), lhs_before, "changed left operand");
            assert_eq!(Representation::of(rhs), rhs_before, "changed right operand");
        }
    }
}

#[test]
fn raw_inputs_cannot_produce_a_zero_denominator() {
    // These calls are outside the well-formed-input Verus contracts.
    // Preserve the Rust rejection behavior when a raw value reaches arithmetic.
    let one = ExactRat::one();
    let invalid = raw_big(1.into(), 0.into());
    assert!(std::panic::catch_unwind(|| one.add(&invalid)).is_err());
    assert!(std::panic::catch_unwind(|| one.sub(&invalid)).is_err());
    assert!(std::panic::catch_unwind(|| one.mul(&invalid)).is_err());
    assert!(std::panic::catch_unwind(|| invalid.div_checked(&one)).is_err());
    let invalid_zero = raw_big(0.into(), (-1).into());
    assert!(std::panic::catch_unwind(|| one.div_checked(&invalid_zero)).is_err());
    assert!(invalid.div_checked(&ExactRat::zero()).is_none());
    assert!(std::panic::catch_unwind(|| ExactRat::new(1, 0)).is_err());
}
