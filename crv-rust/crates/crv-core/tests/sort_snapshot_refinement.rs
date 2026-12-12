use std::collections::{BTreeMap, BTreeSet};

use crv_core::int_num::BigIntVal;
use crv_core::lia_compiler::{IntIndexedTrace, IntSnapshot};
use crv_core::lia_rqc::build_lia_sample_points;
use crv_core::num::BigRat;
use crv_core::rqc::build_sample_points;
use crv_core::{ExactInt, ExactRat, IndexedTrace, Snapshot};
use num_bigint::BigInt;
use num_rational::BigRational;

fn power_of_two(bits: usize) -> BigInt {
    BigInt::from(1u8) << bits
}

fn raw_rat(num: impl Into<BigInt>, den: impl Into<BigInt>) -> ExactRat {
    ExactRat::Big(BigRat(BigRational::new_raw(num.into(), den.into())))
}

// Include the representation in tests of stable deduplication and copying.
fn rat_fields(value: &ExactRat) -> (BigInt, BigInt, bool) {
    match value {
        ExactRat::Small { num, den } => ((*num).into(), (*den).into(), false),
        ExactRat::Big(big) => (big.0.numer().clone(), big.0.denom().clone(), true),
    }
}

fn rat_value(value: &ExactRat) -> BigRational {
    let (num, den, _) = rat_fields(value);
    BigRational::new(num, den)
}

fn assert_increasing<T: Ord>(xs: &[T]) {
    assert!(xs.windows(2).all(|pair| pair[0] < pair[1]));
}

fn shuffle<T>(xs: &mut [T]) {
    let mut state = 0x49d1_a2a7_u32;
    for end in (1..xs.len()).rev() {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        xs.swap(end, (state as usize) % (end + 1));
    }
}

fn assert_rational_samples(roots: &[ExactRat]) {
    let mut first_by_value = BTreeMap::new();
    for root in roots {
        first_by_value
            .entry(rat_value(root))
            .or_insert_with(|| rat_fields(root));
    }
    let one = BigRational::from_integer(BigInt::from(1));
    let samples = build_sample_points(roots);
    let actual = samples.iter().map(rat_value).collect::<Vec<_>>();
    assert_increasing(&actual);

    let roots = first_by_value.keys().collect::<Vec<_>>();
    let Some(first) = roots.first() else {
        assert_eq!(actual, [BigRational::from_integer(BigInt::from(0))]);
        return;
    };
    assert_eq!(samples.len(), 2 * roots.len() + 1);
    let mut expected = vec![*first - &one];
    for (index, root) in roots.iter().copied().enumerate() {
        expected.push(root.clone());
        expected.push(match roots.get(index + 1) {
            Some(next) => (root + *next) / BigInt::from(2),
            None => root + &one,
        });
        assert_eq!(rat_fields(&samples[2 * index + 1]), first_by_value[root]);
    }
    assert_eq!(actual, expected);
}

#[test]
fn rational_samples_preserve_first_representatives_and_exact_midpoints() {
    assert_rational_samples(&[]);
    let wide = power_of_two(259);
    let mut roots = vec![
        raw_rat(2, 6),
        ExactRat::Small { num: 1, den: 3 },
        raw_rat(&wide * 3u8, &wide * 9u8),
        raw_rat(-&wide, BigInt::from(3)),
        raw_rat(&wide + 1u8, wide.clone()),
        raw_rat(wide.clone(), wide),
        ExactRat::Small {
            num: i128::MIN,
            den: 1,
        },
        raw_rat(i128::MIN, 1),
        ExactRat::Small {
            num: i128::MAX,
            den: 1,
        },
        raw_rat(i128::MAX, 1),
    ];
    // Distinct half-integers and many equal values stored at different scales.
    for n in -127..=127 {
        roots.extend([
            raw_rat(3 * n, 6),
            ExactRat::Small { num: n, den: 2 },
            ExactRat::Small { num: 2 * n, den: 4 },
        ]);
    }

    assert_rational_samples(&roots);
    roots.reverse();
    assert_rational_samples(&roots);
    shuffle(&mut roots);
    assert_rational_samples(&roots);
}

fn assert_integer_samples(cuts: &[ExactInt], period: usize) {
    let unique = cuts
        .iter()
        .map(ExactInt::to_bigint)
        .collect::<BTreeSet<_>>();
    let mut expected = BTreeSet::new();
    if let Some(first) = unique.first() {
        for offset in 1..=period {
            expected.insert(first - offset);
        }
        // The union of the neighborhoods is the same as the non-overlapping
        // truncated blocks. Construct it through a set so overlap is tested.
        for cut in &unique {
            for offset in 0..=period {
                expected.insert(cut + offset);
            }
        }
    } else {
        expected.extend((0..period).map(BigInt::from));
    }
    let actual = build_lia_sample_points(cuts, period)
        .iter()
        .map(ExactInt::to_bigint)
        .collect::<Vec<_>>();
    assert_increasing(&actual);
    assert_eq!(actual, expected.into_iter().collect::<Vec<_>>());
}

#[test]
fn integer_samples_match_neighborhood_union_with_overlapping_cuts() {
    assert_integer_samples(&[], 3);
    let wide = power_of_two(259);
    let mut cuts = vec![
        ExactInt::Big(BigIntVal(BigInt::from(i128::MIN))),
        ExactInt::Small(i128::MIN),
        ExactInt::Big(BigIntVal(BigInt::from(i128::MAX))),
        ExactInt::Small(i128::MAX),
        ExactInt::from_bigint(-&wide),
        ExactInt::from_bigint(&wide - 1u8),
        ExactInt::from_bigint(wide),
    ];
    for n in -127..=127 {
        let n = 3 * n;
        cuts.extend([
            ExactInt::Small(n),
            ExactInt::Big(BigIntVal(BigInt::from(n))),
            ExactInt::Small(n + 1),
        ]);
    }

    assert_integer_samples(&cuts, 1);
    cuts.reverse();
    assert_integer_samples(&cuts, 5);
    shuffle(&mut cuts);
    assert_integer_samples(&cuts, 3);
}

const RELATION: &str = "R\u{301}_東京_🙂";
const EMPTY_RELATION: &str = "∅";
const NULLARY_RELATION: &str = "空引数";
const SLICE_ADDITION: &str = "slice_追加";
const SOURCE_ADDITION: &str = "source_追加";

fn timestamps() -> Vec<ExactRat> {
    let wide = power_of_two(180);
    let translate = |n: u32| raw_rat((&wide + n) * 2u8, 2);
    vec![
        translate(0),
        translate(1),
        translate(1),
        translate(3),
        translate(4),
        translate(8),
    ]
}

fn selected_indices(ts: &[ExactRat], anchor: usize, dm: &ExactRat, dp: &ExactRat) -> Vec<usize> {
    let at = rat_value(&ts[anchor]);
    let low = &at - rat_value(dm);
    let high = &at + rat_value(dp);
    ts.iter()
        .enumerate()
        .filter_map(|(i, time)| {
            let time = rat_value(time);
            (low <= time && time <= high).then_some(i)
        })
        .collect()
}

fn relation_fields<T, V>(
    relations: &[(String, Vec<Vec<T>>)],
    encode: impl Fn(&T) -> V,
) -> Vec<(String, Vec<Vec<V>>)> {
    relations
        .iter()
        .map(|(name, rows)| {
            let rows = rows
                .iter()
                .map(|row| row.iter().map(&encode).collect())
                .collect();
            (name.clone(), rows)
        })
        .collect()
}

fn int_fields(value: &ExactInt) -> (BigInt, bool) {
    (value.to_bigint(), matches!(value, ExactInt::Big(_)))
}

#[test]
fn rational_trace_slices_preserve_snapshot_content_and_isolate_writes() {
    let ts = timestamps();
    let mut snapshots = Vec::new();
    for i in 0..ts.len() {
        let mut snap = Snapshot::new();
        if i != 2 {
            let row = vec![
                ExactRat::from_i128(i as i128),
                raw_rat(power_of_two(259) + i, 3),
                ExactRat::Small { num: 2, den: 6 },
                raw_rat(1, 3),
            ];
            snap.try_insert(RELATION, vec![row.clone(), vec![], row])
                .unwrap();
            snap.try_insert(EMPTY_RELATION, vec![]).unwrap();
            snap.try_insert(NULLARY_RELATION, vec![vec![], vec![]])
                .unwrap();
        }
        snapshots.push(snap);
    }
    let base = usize::MAX - ts.len();
    let original = IndexedTrace::try_new(ts, snapshots, base).unwrap();
    for (anchor, dm, dp) in [(1, 0, 0), (3, 2, 1), (0, 1, 8), (5, 1, 0)] {
        let dm = ExactRat::from_i64(dm);
        let dp = ExactRat::from_i64(dp);
        let included = selected_indices(original.ts(), anchor, &dm, &dp);
        let (sliced, local) = original.slice_trace(anchor, &dm, &dp);
        assert_eq!(sliced.base_idx(), base + included[0]);
        assert_eq!(sliced.global_idx(local), base + anchor);
        assert_eq!(sliced.ts().len(), included.len());
        assert_eq!(sliced.snapshots().len(), included.len());
        for (new, old) in included.into_iter().enumerate() {
            assert_eq!(
                rat_fields(&original.ts()[old]),
                rat_fields(&sliced.ts()[new])
            );
            assert_eq!(
                relation_fields(sliced.snapshots()[new].relations(), rat_fields),
                relation_fields(original.snapshots()[old].relations(), rat_fields),
            );
        }
    }
    let (sliced, _) = original.slice_trace(1, &ExactRat::zero(), &ExactRat::zero());
    let source = &original.snapshots()[1];
    let slice = &sliced.snapshots()[0];
    let expected = relation_fields(source.relations(), rat_fields);
    let mut slice_write = slice.clone();
    let mut source_write = source.clone();
    let slice_value = [raw_rat(5, 7)];
    let source_value = [ExactRat::from_i64(-19)];
    slice_write
        .try_insert(RELATION, vec![slice_value.to_vec()])
        .unwrap();
    slice_write
        .try_insert(SLICE_ADDITION, vec![vec![]])
        .unwrap();
    source_write
        .try_insert(RELATION, vec![source_value.to_vec()])
        .unwrap();
    source_write
        .try_insert(SOURCE_ADDITION, vec![vec![]])
        .unwrap();

    assert!(slice_write.holds(RELATION, &slice_value));
    assert!(slice_write.holds(SLICE_ADDITION, &[]));
    assert!(!slice_write.holds(RELATION, &source_value));
    assert!(!slice_write.holds(SOURCE_ADDITION, &[]));
    assert!(source_write.holds(RELATION, &source_value));
    assert!(source_write.holds(SOURCE_ADDITION, &[]));
    assert!(!source_write.holds(RELATION, &slice_value));
    assert!(!source_write.holds(SLICE_ADDITION, &[]));
    for untouched in [source, slice] {
        assert_eq!(relation_fields(untouched.relations(), rat_fields), expected);
    }
    drop(original);
    assert!(sliced.snapshots()[0].holds(NULLARY_RELATION, &[]));
    assert!(sliced.snapshots()[1].relations().is_empty());
}

#[test]
fn integer_trace_slices_preserve_snapshot_content_and_isolate_writes() {
    let ts = timestamps();
    let mut snapshots = Vec::new();
    for i in 0..ts.len() {
        let mut snap = IntSnapshot::new();
        if i != 2 {
            let row = vec![
                ExactInt::from_usize(i),
                ExactInt::from_bigint(-(power_of_two(259) + i)),
                ExactInt::Big(BigIntVal(BigInt::from(i))),
            ];
            snap.insert(RELATION, vec![row.clone(), vec![], row]);
            snap.insert(EMPTY_RELATION, vec![]);
            snap.insert(NULLARY_RELATION, vec![vec![], vec![]]);
        }
        snapshots.push(snap);
    }
    let base = usize::MAX - ts.len();
    let original = IntIndexedTrace::try_new(ts, snapshots, base).unwrap();
    for (anchor, dm, dp) in [(1, 0, 0), (3, 2, 1), (0, 1, 8), (5, 1, 0)] {
        let dm = ExactRat::from_i64(dm);
        let dp = ExactRat::from_i64(dp);
        let included = selected_indices(original.ts(), anchor, &dm, &dp);
        let (sliced, local) = original.slice_trace(anchor, &dm, &dp);
        assert_eq!(sliced.base_idx(), base + included[0]);
        assert_eq!(sliced.global_idx(local), base + anchor);
        assert_eq!(sliced.ts().len(), included.len());
        assert_eq!(sliced.snapshots().len(), included.len());
        for (new, old) in included.into_iter().enumerate() {
            assert_eq!(
                rat_fields(&original.ts()[old]),
                rat_fields(&sliced.ts()[new])
            );
            assert_eq!(
                relation_fields(sliced.snapshots()[new].relations(), int_fields),
                relation_fields(original.snapshots()[old].relations(), int_fields),
            );
        }
    }
    let (sliced, _) = original.slice_trace(1, &ExactRat::zero(), &ExactRat::zero());
    let source = &original.snapshots()[1];
    let slice = &sliced.snapshots()[0];
    let expected = relation_fields(source.relations(), int_fields);
    let mut slice_write = slice.clone();
    let mut source_write = source.clone();
    let slice_value = [ExactInt::from_bigint(power_of_two(259))];
    let source_value = [ExactInt::from_i64(-19)];
    slice_write.insert(RELATION, vec![slice_value.to_vec()]);
    slice_write.insert(SLICE_ADDITION, vec![vec![]]);
    source_write.insert(RELATION, vec![source_value.to_vec()]);
    source_write.insert(SOURCE_ADDITION, vec![vec![]]);

    assert!(slice_write.holds(RELATION, &slice_value));
    assert!(slice_write.holds(SLICE_ADDITION, &[]));
    assert!(!slice_write.holds(RELATION, &source_value));
    assert!(!slice_write.holds(SOURCE_ADDITION, &[]));
    assert!(source_write.holds(RELATION, &source_value));
    assert!(source_write.holds(SOURCE_ADDITION, &[]));
    assert!(!source_write.holds(RELATION, &slice_value));
    assert!(!source_write.holds(SLICE_ADDITION, &[]));
    for untouched in [source, slice] {
        assert_eq!(relation_fields(untouched.relations(), int_fields), expected);
    }
    drop(original);
    assert!(sliced.snapshots()[0].holds(NULLARY_RELATION, &[]));
    assert!(sliced.snapshots()[1].relations().is_empty());
}
