use std::hint::black_box;
use std::time::{Duration, Instant};

use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_parallel::online::{SinceQueue as RustQueue, SingleAnchor as RustAnchor};
use crv_peregrine::{SinceQueue, SingleAnchor};

fn interval() -> Interval {
    Interval {
        left: ExactRat::one(),
        right: RightBound::Infinite,
        left_open: false,
        right_open: false,
    }
}

fn measure(n: usize, anchor: bool, mut step: impl FnMut(ExactRat, bool, bool) -> bool) -> Duration {
    let time = ExactRat::zero();
    let start = Instant::now();
    for i in 0..n {
        // Keep every FIFO witness. For SingleAnchor alternate replacing,
        // retaining, and clearing, with zero-age witnesses at the closed point.
        let theta = !anchor || i % 7 != 0;
        let eta = !anchor || i % 3 == 0;
        black_box(step(
            black_box(time.clone()),
            black_box(theta),
            black_box(eta),
        ));
    }
    start.elapsed()
}

fn median(repetitions: usize, mut run: impl FnMut() -> Duration) -> u128 {
    run(); // Warm up code and allocator with a disposable monitor.
    let mut samples: Vec<_> = (0..repetitions).map(|_| run()).collect();
    samples.sort_unstable();
    samples[repetitions / 2].as_nanos()
}

fn main() {
    println!(
        "events,generated_in_place_ns,rust_in_place_ns,rust_clone_ns,generated_anchor_ns,rust_anchor_ns"
    );
    // With equal timestamps and no expiry, the FIFO grows by one per event.
    for n in [1024, 2048, 4096, 8192] {
        let generated = median(31, || {
            let mut queue = SinceQueue::new(interval());
            let elapsed = measure(n, false, |t, theta, eta| queue.step_in_place(t, theta, eta));
            assert_eq!(queue.anchors_len(), n);
            assert_eq!(queue.counts(), (n, 0, n));
            elapsed
        });
        let in_place = median(31, || {
            let mut queue = RustQueue::new(interval());
            let elapsed = measure(n, false, |t, theta, eta| queue.step_in_place(t, theta, eta));
            assert_eq!(queue.anchors_len(), n);
            elapsed
        });
        let cloned = median(5, || {
            let mut queue = RustQueue::new(interval());
            let elapsed = measure(n, false, |t, theta, eta| queue.step(t, theta, eta));
            assert_eq!(queue.anchors_len(), n);
            elapsed
        });
        // The single-anchor specialization requires an interval containing zero.
        let point = Interval::closed_point(ExactRat::zero());
        let anchor = median(31, || {
            let mut monitor = SingleAnchor::new(point.clone()).unwrap();
            measure(n, true, |t, theta, eta| monitor.step(t, theta, eta))
        });
        let rust_anchor = median(31, || {
            let mut monitor = RustAnchor::new(point.clone()).unwrap();
            measure(n, true, |t, theta, eta| monitor.step(t, theta, eta))
        });
        println!("{n},{generated},{in_place},{cloned},{anchor},{rust_anchor}");
    }
}
