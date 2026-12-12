use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_parallel::online::{SinceQueue as RustQueue, SingleAnchor as RustAnchor};
use crv_peregrine::{SinceQueue, SingleAnchor};

type Event = (ExactRat, bool, bool);

fn interval(
    left_half_units: i128,
    left_open: bool,
    right: RightBound,
    right_open: bool,
) -> Interval {
    Interval {
        left: ExactRat::new(left_half_units, 2),
        right,
        left_open,
        right_open,
    }
}

fn live_witnesses(history: &[Event]) -> impl Iterator<Item = &ExactRat> {
    // The witness itself is excluded from the guard check, even when timestamps tie.
    history.iter().enumerate().filter_map(|(j, (t, _, eta))| {
        (*eta && history[j + 1..].iter().all(|(_, theta, _)| *theta)).then_some(t)
    })
}

fn check_trace(iv: &Interval, trace: &[Event]) {
    assert!(iv.is_well_formed());
    let mut generated = SinceQueue::new(iv.clone());
    let mut reference = RustQueue::new(iv.clone());
    let mut generated_anchor = SingleAnchor::new(iv.clone());
    let mut reference_anchor = RustAnchor::new(iv.clone());
    assert_eq!(generated_anchor.is_some(), iv.contains(&ExactRat::zero()));
    assert_eq!(generated_anchor.is_some(), reference_anchor.is_some());

    let mut pushes = 0;
    for (i, (time, theta, eta)) in trace.iter().enumerate() {
        let history = &trace[..=i];
        let verdict = live_witnesses(history).any(|t| iv.contains(&time.sub(t)));
        let live: Vec<_> = live_witnesses(history)
            .filter(|t| iv.upper_ok(&time.sub(t)))
            .cloned()
            .collect();
        let actual = generated.step_in_place(time.clone(), *theta, *eta);
        assert_eq!(actual, verdict, "{iv:?}, prefix {history:?}");
        assert_eq!(actual, reference.step_in_place(time.clone(), *theta, *eta));
        assert_eq!(generated.anchors_vec(), live);
        assert_eq!(generated.anchors_vec(), reference.anchors_vec());

        if let (Some(anchor), Some(rust_anchor)) =
            (generated_anchor.as_mut(), reference_anchor.as_mut())
        {
            assert_eq!(anchor.step(time.clone(), *theta, *eta), verdict);
            assert_eq!(rust_anchor.step(time.clone(), *theta, *eta), verdict);
            assert_eq!(anchor.latest(), rust_anchor.latest());
            assert_eq!(anchor.latest().as_ref(), live.last());
        }

        pushes += usize::from(*eta);
        let (actual_pushes, removed, scans) = generated.counts();
        assert_eq!(actual_pushes, pushes);
        assert_eq!(actual_pushes, removed + generated.anchors_len());
        let events = i + 1;
        assert!(actual_pushes + removed <= 2 * events);
        assert!((events..=events + removed).contains(&scans));
    }
}

#[test]
fn exhaustive_four_event_prefixes() {
    let intervals = [
        Interval::closed_point(ExactRat::zero()),
        interval(0, false, RightBound::Finite(ExactRat::one()), true),
        interval(0, true, RightBound::Finite(ExactRat::one()), false),
        interval(1, false, RightBound::Finite(ExactRat::one()), false),
        interval(1, true, RightBound::Finite(ExactRat::one()), true),
        interval(0, false, RightBound::Infinite, false),
        interval(1, true, RightBound::Infinite, true),
    ];
    for increments in 0..8 {
        for flags in 0..256 {
            let mut half_units = 0;
            let trace: Vec<_> = (0..4)
                .map(|i| {
                    if i > 0 {
                        half_units += (increments >> (i - 1)) & 1;
                    }
                    (
                        ExactRat::new(half_units, 2),
                        flags & (1 << (2 * i)) != 0,
                        flags & (1 << (2 * i + 1)) != 0,
                    )
                })
                .collect();
            for iv in &intervals {
                check_trace(iv, &trace);
            }
        }
    }
}

#[test]
fn exact_time_subtraction_and_comparison_can_use_big_rationals() {
    let earlier = ExactRat::new(1, i128::MAX);
    let later = ExactRat::new(1, i128::MAX - 1);
    let age = later.sub(&earlier);
    assert!(matches!(age, ExactRat::Big(_)));
    let trace = [(earlier, false, true), (later, true, false)];
    check_trace(&Interval::closed_point(age.clone()), &trace);
    check_trace(&interval(0, false, RightBound::Finite(age), true), &trace);

    let beyond_i128 = ExactRat::from_i128(i128::MAX).add(&ExactRat::one());
    assert!(matches!(beyond_i128, ExactRat::Big(_)));
    let trace = [
        (beyond_i128.clone(), false, true),
        (beyond_i128.add(&ExactRat::new(1, 2)), true, false),
        (beyond_i128.add(&ExactRat::one()), true, true),
        (beyond_i128.add(&ExactRat::one()), false, true),
    ];
    check_trace(
        &interval(0, false, RightBound::Finite(ExactRat::one()), false),
        &trace,
    );
}

#[test]
fn expiring_and_clearing_a_long_queue_charge_each_removed_anchor_once() {
    let n = 4096;
    let mut queue = SinceQueue::new(Interval::closed(ExactRat::one(), ExactRat::one()));
    for _ in 0..n {
        assert!(!queue.step_in_place(ExactRat::zero(), true, true));
    }
    assert_eq!(queue.anchors_len(), n);
    assert_eq!(queue.counts(), (n, 0, n));

    let two = ExactRat::from_i64(2);
    assert!(!queue.step_in_place(two.clone(), true, false));
    assert_eq!(queue.anchors_len(), 0);
    assert_eq!(queue.counts(), (n, n, 2 * n + 1));

    for _ in 0..n {
        assert!(!queue.step_in_place(two.clone(), true, true));
    }
    assert!(!queue.step_in_place(two, false, true));
    assert_eq!(queue.anchors_len(), 1);
    assert_eq!(queue.counts(), (2 * n + 1, 2 * n, 3 * n + 2));
}
