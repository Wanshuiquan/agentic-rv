use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::rqc::{LowerBound, UpperBound, helly_decide};
use crv_parallel::offline::{
    ScanMode, co_rank, merge_ranks, parallel_since, parallel_since_with_mode, parallel_until,
    parallel_until_with_mode,
};
use crv_parallel::online::{HellyContribution, HellyDeque, SinceQueue, SingleAnchor, WindowBuffer};
use crv_parallel::partition::{PartitionTuple, PartitionedTrace, parallel_partitioned_temporal};
use crv_parallel::scan_tree::{prefix_max_scan, prefix_max_seq};

struct Lcg(u64);

impl Lcg {
    fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        (self.0 >> 32) as u32
    }

    fn gen_bool(&mut self, num: u32, den: u32) -> bool {
        (self.next_u32() % den) < num
    }

    fn gen_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + ((self.next_u32() as u64) % span) as i64
    }
}

fn since_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    (0..ts.len())
        .map(|i| {
            (0..=i).any(|j| {
                let d = ts[i].sub(&ts[j]);
                iv.contains(&d) && eta[j] && ((j + 1)..=i).all(|k| theta[k])
            })
        })
        .collect()
}

fn until_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    (0..ts.len())
        .map(|i| {
            (i..ts.len()).any(|j| {
                let d = ts[j].sub(&ts[i]);
                iv.contains(&d) && eta[j] && (i..j).all(|k| theta[k])
            })
        })
        .collect()
}

fn helly_window_ref(w: &ExactRat, hist: &[HellyContribution], now: &ExactRat) -> bool {
    let cutoff = now.sub(w);
    let active: Vec<&HellyContribution> = hist
        .iter()
        .filter(|c| !c.ts.lt_rat(&cutoff) && c.ts.le_rat(now))
        .collect();
    let guards = active.iter().all(|c| c.guard_ok);
    let lowers: Vec<LowerBound> = active.iter().filter_map(|c| c.opt_lower.clone()).collect();
    let uppers: Vec<UpperBound> = active.iter().filter_map(|c| c.opt_upper.clone()).collect();
    let excl: Vec<ExactRat> = active.iter().filter_map(|c| c.opt_excl.clone()).collect();
    helly_decide(guards, &lowers, &uppers, &excl).0
}

#[test]
fn offline_dual_scan_parity_merge_bsearch_and_i128_fallback() {
    let intervals = vec![
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
        Interval::closed_point(ExactRat::zero()),
        Interval::closed_point(ExactRat::from_i64(2)),
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(3)),
            left_open: true,
            right_open: true,
        },
        Interval {
            left: ExactRat::new(1, 2),
            right: RightBound::Finite(ExactRat::new(7, 2)),
            left_open: true,
            right_open: false,
        },
        Interval::unbounded(ExactRat::from_i64(1), false),
    ];

    let mut rng = Lcg(0x1122_3344_5566_7788);
    for len in [0usize, 1, 2, 17, 320] {
        let mut ts = Vec::with_capacity(len);
        let mut cur = ExactRat::zero();
        for _ in 0..len {
            let step = match rng.gen_range(0, 4) {
                0 => ExactRat::zero(), // duplicate timestamp!
                1 => ExactRat::new(1, 2),
                2 => ExactRat::one(),
                _ => ExactRat::new(7, 3),
            };
            cur = cur.add(&step);
            ts.push(cur.clone());
        }
        let theta: Vec<bool> = (0..len).map(|_| rng.gen_bool(3, 4)).collect();
        let eta: Vec<bool> = (0..len).map(|_| rng.gen_bool(1, 3)).collect();

        for iv in &intervals {
            let exp_s = since_ref(&ts, &theta, &eta, iv);
            let exp_u = until_ref(&ts, &theta, &eta, iv);

            assert_eq!(parallel_since(&ts, &theta, &eta, iv), exp_s);
            assert_eq!(
                parallel_since_with_mode(&ts, &theta, &eta, iv, ScanMode::BinarySearch),
                exp_s
            );
            assert_eq!(parallel_until(&ts, &theta, &eta, iv), exp_u);
            assert_eq!(
                parallel_until_with_mode(&ts, &theta, &eta, iv, ScanMode::BinarySearch),
                exp_u
            );
        }
    }

    // Force i128 scaling overflow -> BigRational ExactRat fallback
    let big_ts = vec![
        ExactRat::from_i128(i128::MAX - 10),
        ExactRat::from_i128(i128::MAX - 5),
        ExactRat::from_i128(i128::MAX - 2),
    ];
    let iv = Interval::closed(ExactRat::from_i64(1), ExactRat::from_i64(4));
    let th = vec![true, true, true];
    let et = vec![true, false, false];
    assert_eq!(parallel_since(&big_ts, &th, &et, &iv), since_ref(&big_ts, &th, &et, &iv));
    assert_eq!(parallel_until(&big_ts, &th, &et, &iv), until_ref(&big_ts, &th, &et, &iv));
}

#[test]
fn online_since_queue_and_single_anchor_parity() {
    let mut rng = Lcg(0xAABB_CCDD_EEFF_0011);
    let ts: Vec<ExactRat> = (0..80)
        .scan(ExactRat::zero(), |acc, _| {
            if rng.gen_bool(1, 3) {
                *acc = acc.add(&ExactRat::zero());
            } else {
                *acc = acc.add(&ExactRat::new(rng.gen_range(1, 4) as i128, 2));
            }
            Some(acc.clone())
        })
        .collect();
    let theta: Vec<bool> = (0..80).map(|_| rng.gen_bool(3, 4)).collect();
    let eta: Vec<bool> = (0..80).map(|_| rng.gen_bool(2, 5)).collect();

    // Positive left endpoint (0 ∉ I): SinceQueue required, SingleAnchor::new == None
    let iv_pos = Interval::closed(ExactRat::one(), ExactRat::from_i64(4));
    assert!(SingleAnchor::new(iv_pos.clone()).is_none());
    let mut q_pos = SinceQueue::new(iv_pos.clone());
    let exp_pos = since_ref(&ts, &theta, &eta, &iv_pos);
    for i in 0..ts.len() {
        let got = q_pos.step(ts[i].clone(), theta[i], eta[i]);
        assert_eq!(got, exp_pos[i], "SinceQueue mismatch at step {i}");
    }

    // Zero included (0 ∈ I): SingleAnchor agrees with SinceQueue & since_ref
    let iv_zero = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: false,
        right_open: true,
    };
    let mut q_zero = SinceQueue::new(iv_zero.clone());
    let mut s_zero = SingleAnchor::new(iv_zero.clone()).expect("0 in [0, 5)");
    let exp_zero = since_ref(&ts, &theta, &eta, &iv_zero);
    for i in 0..ts.len() {
        let gq = q_zero.step(ts[i].clone(), theta[i], eta[i]);
        let gs = s_zero.step(ts[i].clone(), theta[i], eta[i]);
        assert_eq!(gq, exp_zero[i]);
        assert_eq!(gs, exp_zero[i]);
    }
}

#[test]
fn online_helly_deque_and_duplicate_exclusions() {
    let window = ExactRat::from_i64(5);
    let mut dq = HellyDeque::new(window.clone());
    let mut hist: Vec<HellyContribution> = Vec::new();

    // Targeted duplicate exclusion + closed singleton expiry sequence
    let targeted = vec![
        HellyContribution {
            ts: ExactRat::from_i64(1),
            guard_ok: true,
            opt_lower: Some(LowerBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_upper: None,
            opt_excl: Some(ExactRat::from_i64(5)), // excl count = 1
        },
        HellyContribution {
            ts: ExactRat::from_i64(4),
            guard_ok: true,
            opt_lower: None,
            opt_upper: Some(UpperBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_excl: Some(ExactRat::from_i64(5)), // excl count = 2 at ts=4
        },
        HellyContribution {
            ts: ExactRat::from_i64(7), // expires ts=1 (count drops 2 -> 1; still blocked!)
            guard_ok: true,
            opt_lower: Some(LowerBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_upper: None,
            opt_excl: None,
        },
        HellyContribution {
            ts: ExactRat::from_i64(10), // expires ts=4 (upper 5 gone, count drops 1 -> 0; unblocked!)
            guard_ok: true,
            opt_lower: None,
            opt_upper: Some(UpperBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_excl: None,
        },
    ];

    for c in targeted {
        let got = dq.step(&c);
        hist.push(c.clone());
        let expected = helly_window_ref(&window, &hist, &c.ts);
        assert_eq!(got, expected);
    }

    // Randomized fuzz comparison against helly_window_ref
    let mut rng = Lcg(0x5555_6666_7777_8888);
    let mut dq2 = HellyDeque::new(ExactRat::from_i64(4));
    let mut hist2: Vec<HellyContribution> = Vec::new();
    let mut t = ExactRat::zero();
    for _ in 0..150 {
        t = t.add(&ExactRat::new(rng.gen_range(0, 3) as i128, 2));
        let guard_ok = rng.gen_bool(7, 8);
        let opt_lower = if rng.gen_bool(1, 2) {
            Some(LowerBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(0, 6)),
                strict: rng.gen_bool(1, 2),
            })
        } else {
            None
        };
        let opt_upper = if rng.gen_bool(1, 2) {
            Some(UpperBound::Finite {
                val: ExactRat::from_i64(rng.gen_range(2, 8)),
                strict: rng.gen_bool(1, 2),
            })
        } else {
            None
        };
        let opt_excl = if rng.gen_bool(1, 3) {
            Some(ExactRat::from_i64(rng.gen_range(0, 8)))
        } else {
            None
        };
        let c = HellyContribution {
            ts: t.clone(),
            guard_ok,
            opt_lower,
            opt_upper,
            opt_excl,
        };
        let got = dq2.step(&c);
        hist2.push(c.clone());
        assert_eq!(got, helly_window_ref(&ExactRat::from_i64(4), &hist2, &c.ts));
    }
}

#[test]
fn window_buffer_and_partition_runner() {
    let mut buf = WindowBuffer::new();
    for i in 0..10 {
        buf.push(ExactRat::from_i64(i * 2), i as usize);
    }
    let dropped = buf.evict(
        &ExactRat::from_i64(6),
        &ExactRat::from_i64(18),
        &ExactRat::from_i64(10),
    );
    assert_eq!(dropped, 3); // 0, 2, 4 dropped; base_idx -> 3
    assert_eq!(buf.base_idx(), 3);
    assert_eq!(buf.len(), 7);

    // Partitioned trace evaluation across 3 interleaved keys
    let keys = vec![
        PartitionTuple(vec!["alice".into()]),
        PartitionTuple(vec!["bob".into()]),
        PartitionTuple(vec!["alice".into()]),
        PartitionTuple(vec!["bob".into()]),
        PartitionTuple(vec!["alice".into()]),
    ];
    let ts = vec![1, 2, 4, 10, 6] // alice: [1, 4, 6]; bob: [2, 10]
        .into_iter()
        .map(ExactRat::from_i64)
        .collect::<Vec<_>>();
    // Wait: fix per-partition monotone order (alice ts=[1,4,6], bob ts=[2,10]): globally 1,2,4,5,6? Let's keep global ts non-decreasing too: [1, 2, 4, 5, 10]
    let _ = ts;
    let pt = PartitionedTrace {
        keys,
        ts: vec![1, 2, 4, 5, 10].into_iter().map(ExactRat::from_i64).collect(),
        theta: vec![true, true, true, false, true],
        eta: vec![true, true, false, false, false],
    };
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let out = parallel_partitioned_temporal(&pt, &iv, false, ScanMode::MergeRank);
    // alice idx 0(t=1): eta=true -> true; idx 2(t=4, d=3): true; idx 4(t=10, d=9>5): false
    // bob idx 1(t=2): true; idx 3(t=5): eta=false, theta=false -> false
    assert_eq!(out, vec![true, true, true, false, false]);
}

#[test]
#[should_panic(expected = "cutoff_ts must not exceed now_ts - max_horizon")]
fn window_buffer_evict_rejects_unsafe_cutoff() {
    let mut buf = WindowBuffer::new();
    buf.push(ExactRat::zero(), 0);
    let _ = buf.evict(
        &ExactRat::from_i64(5),
        &ExactRat::from_i64(10),
        &ExactRat::from_i64(8), // now - max_horizon = 2 < 5!
    );
}

#[test]
fn in_place_since_queue_and_helly_deque_parity() {
    let mut rng = Lcg(0xCAFE_1234_5678_9ABC);
    let ts: Vec<ExactRat> = (0..180)
        .scan(ExactRat::zero(), |acc, _| {
            if rng.gen_bool(1, 3) {
                *acc = acc.add(&ExactRat::zero());
            } else {
                *acc = acc.add(&ExactRat::new(rng.gen_range(1, 5) as i128, 2));
            }
            Some(acc.clone())
        })
        .collect();
    let theta: Vec<bool> = (0..ts.len()).map(|_| rng.gen_bool(4, 5)).collect();
    let eta: Vec<bool> = (0..ts.len()).map(|_| rng.gen_bool(2, 5)).collect();

    for iv in [
        Interval::closed(ExactRat::one(), ExactRat::from_i64(5)),
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(6)),
            left_open: false,
            right_open: true,
        },
    ] {
        let mut q_pure = SinceQueue::new(iv.clone());
        let mut q_inp = SinceQueue::new(iv);
        for i in 0..ts.len() {
            let v_pure = q_pure.step(ts[i].clone(), theta[i], eta[i]);
            let v_inp = q_inp.step_in_place(ts[i].clone(), theta[i], eta[i]);
            assert_eq!(v_inp, v_pure, "SinceQueue verdict mismatch at {i}");
            assert_eq!(q_inp, q_pure, "SinceQueue full state mismatch at {i}");
        }
    }

    let window = ExactRat::from_i64(5);
    let mut dq_pure = HellyDeque::new(window.clone());
    let mut dq_inp = HellyDeque::new(window);
    assert_eq!(dq_inp.queue_lens(), (0, 0, 0, 0, 0));

    let targeted = vec![
        HellyContribution {
            ts: ExactRat::from_i64(1),
            guard_ok: true,
            opt_lower: Some(LowerBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_upper: None,
            opt_excl: Some(ExactRat::from_i64(5)),
        },
        HellyContribution {
            ts: ExactRat::from_i64(4),
            guard_ok: true,
            opt_lower: None,
            opt_upper: Some(UpperBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_excl: Some(ExactRat::from_i64(5)),
        },
        HellyContribution {
            ts: ExactRat::from_i64(7),
            guard_ok: true,
            opt_lower: Some(LowerBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_upper: None,
            opt_excl: None,
        },
        HellyContribution {
            ts: ExactRat::from_i64(10),
            guard_ok: true,
            opt_lower: None,
            opt_upper: Some(UpperBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }),
            opt_excl: None,
        },
    ];
    for (idx, c) in targeted.iter().enumerate() {
        let vp = dq_pure.step(c);
        let vi = dq_inp.step_in_place(c);
        assert_eq!(vi, vp, "targeted HellyDeque verdict mismatch at {idx}");
        assert_eq!(dq_inp, dq_pure, "targeted HellyDeque state mismatch at {idx}");
    }

    let mut t = ExactRat::from_i64(10);
    for step_idx in 0..200 {
        t = t.add(&ExactRat::new(rng.gen_range(0, 3) as i128, 2));
        let c = HellyContribution {
            ts: t.clone(),
            guard_ok: rng.gen_bool(7, 8),
            opt_lower: if rng.gen_bool(1, 2) {
                Some(LowerBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(0, 6)),
                    strict: rng.gen_bool(1, 2),
                })
            } else {
                None
            },
            opt_upper: if rng.gen_bool(1, 2) {
                Some(UpperBound::Finite {
                    val: ExactRat::from_i64(rng.gen_range(2, 8)),
                    strict: rng.gen_bool(1, 2),
                })
            } else {
                None
            },
            opt_excl: if rng.gen_bool(1, 3) {
                Some(ExactRat::from_i64(rng.gen_range(0, 8)))
            } else {
                None
            },
        };
        let vp = dq_pure.step(&c);
        let vi = dq_inp.step_in_place(&c);
        assert_eq!(vi, vp, "random HellyDeque verdict mismatch at {step_idx}");
        assert_eq!(dq_inp, dq_pure, "random HellyDeque state mismatch at {step_idx}");
    }
}

#[test]
fn wave8_co_rank_zst_parallel_until_and_scan_tree_parity() {
    // 1. Finding #5: ZST `co_rank` at `usize::MAX` boundary without debug panic or release wrap.
    let zst_max = vec![(); usize::MAX];
    let zst_one = [()];
    assert_eq!(co_rank(false, 1, &zst_max, &zst_one), (1, 0));
    assert_eq!(co_rank(true, 1, &zst_max, &zst_one), (0, 1));
    assert_eq!(
        co_rank(false, usize::MAX, &zst_max, &zst_one),
        (usize::MAX, 0)
    );

    // 2. Finding #2 (`scan_tree::scan_max_par`): Blelloch binary-tree parity vs `prefix_max_seq`.
    let mut rng = Lcg(0x5CA1_7EEE_2026_0008);
    for len in [0usize, 1, 256, 257, 512, 513, 1500, 4099] {
        let codes: Vec<usize> = (0..len)
            .map(|i| {
                if rng.gen_bool(1, 7) {
                    (rng.next_u32() as usize) % (len + 10)
                } else {
                    i % 37
                }
            })
            .collect();
        let got = prefix_max_scan(&codes);
        let exp = prefix_max_seq(&codes);
        assert_eq!(got, exp, "prefix_max_scan vs prefix_max_seq mismatch at len={len}");
    }

    // 3. Finding #2 (`parallel_until` & `compute_bounds_merge`): large trace + multi-window parity.
    let n = 1600usize;
    let mut ts = Vec::with_capacity(n);
    let mut theta = Vec::with_capacity(n);
    let mut eta = Vec::with_capacity(n);
    let mut cur = ExactRat::zero();
    for _ in 0..n {
        if !rng.gen_bool(1, 5) {
            cur = cur.add(&ExactRat::new(rng.gen_range(1, 5) as i128, 6));
        }
        ts.push(cur.clone());
        theta.push(rng.gen_bool(4, 5));
        eta.push(rng.gen_bool(1, 4));
    }
    let windows = vec![
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(4)),
            left_open: true,
            right_open: true,
        },
        Interval::closed(ExactRat::one(), ExactRat::from_i64(5)),
        Interval::unbounded(ExactRat::zero(), false),
    ];
    for iv in &windows {
        let out_merge = parallel_until(&ts, &theta, &eta, iv);
        let out_bsearch = parallel_until_with_mode(&ts, &theta, &eta, iv, ScanMode::BinarySearch);
        let out_ref = until_ref(&ts, &theta, &eta, iv);
        assert_eq!(out_merge, out_ref, "parallel_until merge vs ref mismatch on {iv:?}");
        assert_eq!(out_bsearch, out_ref, "parallel_until bsearch vs ref mismatch on {iv:?}");

        let out_since_m = parallel_since(&ts, &theta, &eta, iv);
        let out_since_r = since_ref(&ts, &theta, &eta, iv);
        assert_eq!(out_since_m, out_since_r, "parallel_since mismatch on {iv:?}");
    }
}

#[test]
fn wave9_merge_ranks_zst_and_large_scan_tree_parity() {
    let zst_max = vec![(); usize::MAX];
    let zst_one = [()];
    assert_eq!(merge_ranks(false, &zst_max, &zst_one), vec![usize::MAX]);
    assert_eq!(merge_ranks(true, &zst_max, &zst_one), vec![0]);

    // Check both co-ranked block merge (balanced) and binary-search fast path (skewed) vs reference.
    let mut rng = Lcg(0x9009_1234_5678_0009);
    let mut xs: Vec<i64> = (0..3000)
        .map(|i| (i / 3) as i64 + rng.gen_range(0, 1))
        .collect();
    xs.sort();
    let ys_bal: Vec<i64> = (0..2500).map(|i| (i / 2) as i64).collect();
    let ys_skew: Vec<i64> = (0..7).map(|i| (i * 150) as i64).collect();
    for right_first in [false, true] {
        for ys in [&ys_bal[..], &ys_skew[..]] {
            let got = merge_ranks(right_first, &xs, ys);
            let exp: Vec<usize> = ys
                .iter()
                .map(|y| {
                    xs.iter()
                        .filter(|x| if right_first { *x < y } else { *x <= y })
                        .count()
                })
                .collect();
            assert_eq!(got, exp, "merge_ranks mismatch right_first={right_first}");
        }
    }

    // Large scan_max_par parity (131,072 entries => 1023 ScanTree nodes dropped in parallel).
    let large_codes: Vec<usize> = (0..131_072usize)
        .map(|i| {
            if rng.gen_bool(1, 11) {
                (rng.next_u32() as usize) % 200_000
            } else {
                (i * 17) % 1021
            }
        })
        .collect();
    assert_eq!(prefix_max_scan(&large_codes), prefix_max_seq(&large_codes));
}
