use crate::provenance::try_alloc_vec;
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{ExactRat, IndexedTrace, Interval, Snapshot};
use crv_cuda::{HellyEventInput, HellyWindowQuery};
use crv_parallel::{HellyContribution, PartitionTuple, PartitionedTrace};
use num_bigint::BigInt;
use num_rational::BigRational;

#[derive(Debug, Clone)]
pub struct SplitMix64(pub u64);

impl SplitMix64 {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    pub fn gen_range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }

    pub fn gen_bool(&mut self, p_num: u64, p_den: u64) -> bool {
        (self.next_u64() % p_den) < p_num
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SkewKind {
    Uniform,
    HeavyTies,
}

impl SkewKind {
    pub fn label(self) -> &'static str {
        match self {
            SkewKind::Uniform => "uniform",
            SkewKind::HeavyTies => "heavy_ties",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitWidthKind {
    SmallI128,
    MixedPrimesLcmOverflow,
    BigRationalExact,
}

impl BitWidthKind {
    pub fn label(self) -> &'static str {
        match self {
            BitWidthKind::SmallI128 => "small_i128",
            BitWidthKind::MixedPrimesLcmOverflow => "mixed_primes_lcm_overflow",
            BitWidthKind::BigRationalExact => "big_rational_exact",
        }
    }
}

const SMALL_DENS: [i128; 4] = [1, 2, 3, 4];
// Product of first 28 primes exceeds u128::MAX (~3.4e38), forcing CommonDenominatorOverflow while each rat fits in i128!
const MIXED_PRIMES: [i128; 28] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
];

fn gen_step_rat(rng: &mut SplitMix64, skew: SkewKind, bitwidth: BitWidthKind, idx: usize) -> ExactRat {
    match skew {
        SkewKind::HeavyTies => {
            // [M-13] Heavy simultaneous-timestamp cluster bursts (0..0, 1..1, ...).
            if idx % 64 != 0 && rng.gen_bool(9, 10) {
                return ExactRat::zero();
            }
        }
        SkewKind::Uniform => {
            if rng.gen_bool(1, 10) {
                return ExactRat::zero();
            }
        }
    }
    match bitwidth {
        BitWidthKind::SmallI128 => {
            let num = rng.gen_range_i64(1, 5) as i128;
            let den = SMALL_DENS[rng.next_usize(SMALL_DENS.len())];
            ExactRat::new(num, den)
        }
        BitWidthKind::MixedPrimesLcmOverflow => {
            // Cycle through prime denominators so any trace of length >= 26 overflows i128 LCM.
            let p = MIXED_PRIMES[idx % MIXED_PRIMES.len()];
            let num = rng.gen_range_i64(1, 5) as i128;
            ExactRat::new(num, p)
        }
        BitWidthKind::BigRationalExact => {
            // Force exact ExactRat::Big representations with >128-bit denominators.
            let base = (BigInt::from(1u8) << 130) + BigInt::from(MIXED_PRIMES[idx % MIXED_PRIMES.len()]);
            let num = BigInt::from(rng.gen_range_i64(1, 7));
            ExactRat::from_big_rational(BigRational::new(num, base))
        }
    }
}

pub fn try_gen_temporal_trace(
    seed: u64,
    n: usize,
    skew: SkewKind,
    bitwidth: BitWidthKind,
) -> Result<(Vec<ExactRat>, Vec<bool>, Vec<bool>), String> {
    let mut rng = SplitMix64(seed);
    let mut ts = try_alloc_vec(n, "gen_temporal_trace.ts")?;
    let mut theta = try_alloc_vec(n, "gen_temporal_trace.theta")?;
    let mut eta = try_alloc_vec(n, "gen_temporal_trace.eta")?;
    let mut cur = ExactRat::zero();
    for i in 0..n {
        let t = match bitwidth {
            BitWidthKind::SmallI128 => {
                if i > 0 {
                    let delta = gen_step_rat(&mut rng, skew, bitwidth, i);
                    cur = cur.add(&delta);
                }
                cur.clone()
            }
            BitWidthKind::MixedPrimesLcmOverflow => {
                let group = match skew {
                    SkewKind::HeavyTies => (i / 16) as i128,
                    SkewKind::Uniform => i as i128,
                };
                if skew == SkewKind::HeavyTies && i % 16 != 0 {
                    ts.last().cloned().unwrap_or_else(|| ExactRat::new(1, MIXED_PRIMES[0]))
                } else {
                    let p = MIXED_PRIMES[i % MIXED_PRIMES.len()];
                    ExactRat::new(group * p + 1, p)
                }
            }
            BitWidthKind::BigRationalExact => {
                if skew == SkewKind::HeavyTies && i > 0 && i % 16 != 0 {
                    ts.last().cloned().unwrap()
                } else {
                    let base_den = (BigInt::from(1u8) << 130)
                        + BigInt::from(MIXED_PRIMES[i % MIXED_PRIMES.len()]);
                    let whole = BigInt::from((i as u64) + 1);
                    let num = whole * &base_den + BigInt::from(rng.gen_range_i64(1, 5));
                    ExactRat::from_big_rational(BigRational::new(num, base_den))
                }
            }
        };
        ts.push(t);
        theta.push(rng.gen_bool(4, 5));
        eta.push(rng.gen_bool(1, 4));
    }
    Ok((ts, theta, eta))
}

pub fn gen_temporal_trace(
    seed: u64,
    n: usize,
    skew: SkewKind,
    bitwidth: BitWidthKind,
) -> (Vec<ExactRat>, Vec<bool>, Vec<bool>) {
    try_gen_temporal_trace(seed, n, skew, bitwidth)
        .expect("gen_temporal_trace allocation within 2 GiB safety limit")
}

pub fn try_gen_partitioned_trace(
    seed: u64,
    n: usize,
    k_parts: usize,
    skew: SkewKind,
) -> Result<PartitionedTrace, String> {
    let mut rng = SplitMix64(seed);
    let k = k_parts.max(1);
    let mut cur_per_seg = try_alloc_vec::<ExactRat>(k, "gen_partitioned_trace.cur_per_seg")?;
    cur_per_seg.resize(k, ExactRat::zero());
    let mut keys = try_alloc_vec(n, "gen_partitioned_trace.keys")?;
    let mut ts = try_alloc_vec(n, "gen_partitioned_trace.ts")?;
    let mut theta = try_alloc_vec(n, "gen_partitioned_trace.theta")?;
    let mut eta = try_alloc_vec(n, "gen_partitioned_trace.eta")?;

    for i in 0..n {
        let seg = match skew {
            SkewKind::Uniform => rng.next_usize(k),
            SkewKind::HeavyTies => {
                if rng.gen_bool(7, 10) {
                    rng.next_usize((k / 8).max(1))
                } else {
                    rng.next_usize(k)
                }
            }
        };
        let delta = gen_step_rat(&mut rng, skew, BitWidthKind::SmallI128, i);
        cur_per_seg[seg] = cur_per_seg[seg].add(&delta);
        keys.push(PartitionTuple(vec![format!("tenant_{seg:04}")]));
        ts.push(cur_per_seg[seg].clone());
        theta.push(rng.gen_bool(4, 5));
        eta.push(rng.gen_bool(1, 4));
    }

    Ok(PartitionedTrace {
        keys,
        ts,
        theta,
        eta,
    })
}

pub fn gen_partitioned_trace(
    seed: u64,
    n: usize,
    k_parts: usize,
    skew: SkewKind,
) -> PartitionedTrace {
    try_gen_partitioned_trace(seed, n, k_parts, skew)
        .expect("gen_partitioned_trace allocation within 2 GiB safety limit")
}

pub fn try_gen_helly_batch(
    seed: u64,
    n: usize,
    k_parts: usize,
    window_events: usize,
) -> Result<(Vec<usize>, Vec<HellyEventInput>, Vec<HellyWindowQuery>), String> {
    let mut rng = SplitMix64(seed);
    let k = k_parts.max(1);
    let seg_offsets_len = k
        .checked_add(1)
        .ok_or_else(|| format!("try_gen_helly_batch: k_parts={k_parts} + 1 overflows usize"))?;
    let mut seg_offsets = try_alloc_vec(seg_offsets_len, "gen_helly_batch.seg_offsets")?;
    seg_offsets.push(0usize);
    let base_len = n / k;
    let rem = n % k;
    let mut acc = 0usize;
    for s in 0..k {
        acc += base_len + usize::from(s < rem);
        seg_offsets.push(acc);
    }

    let mut events = try_alloc_vec(n, "gen_helly_batch.events")?;
    for idx in 0..n {
        let singleton_mode = rng.gen_bool(1, 5);
        let guard_ok = rng.gen_bool(19, 20);
        let (lowers, uppers, excluded) = if singleton_mode {
            let v = ExactRat::new(rng.gen_range_i64(0, 6) as i128, 2);
            (
                vec![LowerBound::Finite {
                    val: v.clone(),
                    strict: false,
                }],
                vec![UpperBound::Finite {
                    val: v.clone(),
                    strict: false,
                }],
                if rng.gen_bool(1, 3) { vec![v] } else { vec![] },
            )
        } else {
            let l = if rng.gen_bool(1, 2) {
                vec![LowerBound::Finite {
                    val: ExactRat::new(rng.gen_range_i64(-2, 4) as i128, 2),
                    strict: rng.gen_bool(1, 2),
                }]
            } else {
                vec![]
            };
            let u = if rng.gen_bool(1, 2) {
                vec![UpperBound::Finite {
                    val: ExactRat::new(rng.gen_range_i64(2, 8) as i128, 2),
                    strict: rng.gen_bool(1, 2),
                }]
            } else {
                vec![]
            };
            let e = if rng.gen_bool(1, 3) {
                vec![ExactRat::new(rng.gen_range_i64(0, 8) as i128, 2)]
            } else {
                vec![]
            };
            (l, u, e)
        };
        events.push(HellyEventInput {
            guard_ok,
            lowers,
            uppers,
            excluded,
        });
        let _ = idx;
    }

    let mut queries = try_alloc_vec(n, "gen_helly_batch.queries")?;
    let w = window_events.max(1);
    for seg_id in 0..k {
        let s0 = seg_offsets[seg_id];
        let s1 = seg_offsets[seg_id + 1];
        for i in s0..s1 {
            let lo_idx = i.saturating_sub(w - 1).max(s0);
            queries.push(HellyWindowQuery {
                seg_id,
                lo_idx,
                stop_idx: i + 1,
                query_guard_ok: true,
            });
        }
    }
    Ok((seg_offsets, events, queries))
}

pub fn gen_helly_batch(
    seed: u64,
    n: usize,
    k_parts: usize,
    window_events: usize,
) -> (Vec<usize>, Vec<HellyEventInput>, Vec<HellyWindowQuery>) {
    try_gen_helly_batch(seed, n, k_parts, window_events)
        .expect("gen_helly_batch allocation within 2 GiB safety limit")
}

/// Generate a small unseen rational/decimal calibration trace for Claim 1/2 verification.
pub fn gen_unseen_calibration_trace(seed: u64, n: usize, spread_sat: bool) -> IndexedTrace {
    let mut rng = SplitMix64(seed);
    let mut ts = Vec::with_capacity(n);
    let mut snaps = Vec::with_capacity(n);
    let mut t = ExactRat::zero();
    let offset = ExactRat::new(rng.gen_range_i64(-50, 50) as i128, 7);
    for i in 0..n {
        if i > 0 {
            t = t.add(&ExactRat::new(rng.gen_range_i64(1, 3) as i128, 2));
        }
        let x = ExactRat::new(rng.gen_range_i64(0, 20) as i128, 3);
        let eps = if spread_sat {
            // Spread <= 1/2 centered at `offset` -> guaranteed satisfiable around unseen `offset`.
            ExactRat::new(rng.gen_range_i64(-1, 1) as i128, 4)
        } else if i % 2 == 0 {
            ExactRat::new(1, 2)
        } else {
            ExactRat::new(-1, 2)
        };
        let y = x.add(&offset).add(&eps);
        let mut s = Snapshot::new();
        s.insert("M", vec![vec![x, y]]);
        ts.push(t.clone());
        snaps.push(s);
    }
    IndexedTrace::from_parts(ts, snaps, (seed % 100) as usize).expect("valid generated calibration trace")
}

/// Generate burst-and-jump traces stressing `[M-5]` batch expiry on `SinceQueue`.
pub fn gen_burst_jump_temporal_trace(
    seed: u64,
    n: usize,
    burst_q: usize,
    window: i64,
) -> (Vec<ExactRat>, Vec<bool>, Vec<bool>, Interval) {
    let mut rng = SplitMix64(seed);
    let q = burst_q.max(1);
    let mut ts = Vec::with_capacity(n);
    let mut theta = Vec::with_capacity(n);
    let mut eta = Vec::with_capacity(n);
    let mut cur = ExactRat::zero();
    let tiny = ExactRat::new(1, (q as i128) * 10);
    let jump = ExactRat::from_i64(window + 5);

    for i in 0..n {
        if i > 0 {
            if i % q == 0 {
                cur = cur.add(&jump);
            } else {
                cur = cur.add(&tiny);
            }
        }
        ts.push(cur.clone());
        // Keep theta mostly true so queues stay full across each burst before jumping.
        theta.push(true);
        eta.push(i % q == 0 || rng.gen_bool(4, 5));
    }
    let iv = Interval::closed(ExactRat::from_i64(1), ExactRat::from_i64(window));
    (ts, theta, eta, iv)
}

/// Generate burst-and-jump `HellyContribution` sequence keeping all 4 queues non-empty before jumps.
pub fn gen_burst_jump_helly_trace(
    seed: u64,
    n: usize,
    burst_q: usize,
    window: i64,
) -> (ExactRat, Vec<HellyContribution>) {
    let mut rng = SplitMix64(seed);
    let q = burst_q.max(1);
    let mut out = Vec::with_capacity(n);
    let mut cur = ExactRat::zero();
    let tiny = ExactRat::new(1, (q as i128) * 10);
    let jump = ExactRat::from_i64(window + 5);

    for i in 0..n {
        if i > 0 {
            if i % q == 0 {
                cur = cur.add(&jump);
            } else {
                cur = cur.add(&tiny);
            }
        }
        let pos_in_burst = (i % q) as i64;
        // Decreasing lower bounds and increasing upper bounds stay undominated in `deque_l` / `deque_u`!
        let lb = ExactRat::from_i64(-pos_in_burst - 10);
        let ub = ExactRat::from_i64(pos_in_burst + 10);
        let excl = ExactRat::from_i64((i as i64) % 17);
        out.push(HellyContribution {
            ts: cur.clone(),
            guard_ok: !rng.gen_bool(1, 20),
            opt_lower: Some(LowerBound::Finite { val: lb, strict: false }),
            opt_upper: Some(UpperBound::Finite { val: ub, strict: false }),
            opt_excl: Some(excl),
        });
    }
    (ExactRat::from_i64(window), out)
}
