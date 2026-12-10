use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::rqc::{LowerBound, UpperBound};
use crv_cuda::backend::{
    AdaptiveDispatcher, CpuSimBackend, ExecutionTarget, GpuBoundsMode, GpuTemporalBackend,
};
use crv_cuda::helly::{
    HellyEventInput, HellyWindowQuery, MarshaledHellyBatch, eval_helly_queries_exact,
    marshal_helly_batch,
};
use crv_cuda::marshal::{MarshalError, marshal_partitioned_trace, marshal_single_trace};
use crv_cuda::types::{
    CsrTraceBatch, CudaFallbackReason, CudaInputError, ExcludedEntryGpu, FLAG_ETA, FLAG_THETA,
    HellyBoundGpu, HellyMonoidGpu, HellyWindowQueryGpu, I128Gpu, IntervalGpu, U128Gpu,
    u128_diff_nonneg,
};
use crv_parallel::{
    PartitionTuple, PartitionedTrace, ScanMode, parallel_partitioned_temporal,
    parallel_since_with_mode, parallel_until_with_mode,
};

struct Lcg(u64);

impl Lcg {
    fn next_u32(&mut self) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 32) as u32
    }

    fn gen_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + ((self.next_u32() as u64) % span) as i64
    }

    fn gen_bool(&mut self, p_num: u32, p_den: u32) -> bool {
        (self.next_u32() % p_den) < p_num
    }

    fn gen_rat(&mut self, max_num: i64) -> ExactRat {
        let num = self.gen_range(-max_num, max_num) as i128;
        let dens = [1i128, 2, 3, 4, 5, 6];
        let den = dens[(self.next_u32() as usize) % dens.len()];
        ExactRat::new(num, den)
    }

    fn gen_nonneg_delta(&mut self) -> ExactRat {
        // Heavily weight zero deltas so multi-event duplicate-timestamp clusters `[M-13]` appear often.
        match self.next_u32() % 6 {
            0 | 1 => ExactRat::zero(),
            2 => ExactRat::new(1, 2),
            3 => ExactRat::new(1, 3),
            4 => ExactRat::from_i64(1),
            _ => ExactRat::new(self.gen_range(0, 4) as i128, [1, 2, 3][self.next_u32() as usize % 3]),
        }
    }

    fn gen_interval(&mut self) -> Interval {
        let kind = self.next_u32() % 8;
        let a = match self.next_u32() % 4 {
            0 => ExactRat::zero(),
            1 => ExactRat::new(1, 2),
            2 => ExactRat::from_i64(1),
            _ => ExactRat::new(self.gen_range(0, 4) as i128, 3),
        };
        match kind {
            // [0, 0] closed singleton point interval.
            0 => Interval::closed(ExactRat::zero(), ExactRat::zero()),
            // [a, a] closed singleton at a >= 0.
            1 => Interval::closed(a.clone_rat(), a),
            // [a, inf) or (a, inf)
            2 | 3 => Interval::unbounded(a, kind == 3),
            // Bounded with positive width and arbitrary endpoint openness.
            _ => {
                let width = match self.next_u32() % 4 {
                    0 => ExactRat::new(1, 6),
                    1 => ExactRat::from_i64(1),
                    2 => ExactRat::new(5, 2),
                    _ => ExactRat::from_i64(4),
                };
                let b = a.add(&width);
                Interval {
                    left: a,
                    right: RightBound::Finite(b),
                    left_open: self.gen_bool(1, 2),
                    right_open: self.gen_bool(1, 2),
                }
            }
        }
    }
}

fn interval_contains_rat(iv: &Interval, d: &ExactRat) -> bool {
    let lo_ok = if iv.left_open {
        iv.left.lt_rat(d)
    } else {
        iv.left.le_rat(d)
    };
    let hi_ok = match &iv.right {
        RightBound::Infinite => true,
        RightBound::Finite(u) => {
            if iv.right_open {
                d.lt_rat(u)
            } else {
                d.le_rat(u)
            }
        }
    };
    lo_ok && hi_ok
}

/// Independent O(n^3) direct witness enumeration reference for `Since`.
fn direct_since_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let n = ts.len();
    let mut out = vec![false; n];
    for i in 0..n {
        for j in 0..=i {
            let dt = ts[i].sub(&ts[j]);
            if eta[j] && interval_contains_rat(iv, &dt) && ((j + 1)..=i).all(|k| theta[k]) {
                out[i] = true;
                break;
            }
        }
    }
    out
}

/// Independent O(n^3) direct witness enumeration reference for `Until`.
fn direct_until_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let n = ts.len();
    let mut out = vec![false; n];
    for i in 0..n {
        for j in i..n {
            let dt = ts[j].sub(&ts[i]);
            if eta[j] && interval_contains_rat(iv, &dt) && (i..j).all(|k| theta[k]) {
                out[i] = true;
                break;
            }
        }
    }
    out
}

fn direct_partitioned_ref(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    iv: &Interval,
    is_until: bool,
) -> Vec<bool> {
    let n = ts.len();
    let mut groups = std::collections::BTreeMap::<&PartitionTuple, Vec<usize>>::new();
    for (i, k) in keys.iter().enumerate() {
        groups.entry(k).or_default().push(i);
    }
    let mut out = vec![false; n];
    for indices in groups.into_values() {
        let sub_ts: Vec<ExactRat> = indices.iter().map(|&i| ts[i].clone_rat()).collect();
        let sub_theta: Vec<bool> = indices.iter().map(|&i| theta[i]).collect();
        let sub_eta: Vec<bool> = indices.iter().map(|&i| eta[i]).collect();
        let sub_v = if is_until {
            direct_until_ref(&sub_ts, &sub_theta, &sub_eta, iv)
        } else {
            direct_since_ref(&sub_ts, &sub_theta, &sub_eta, iv)
        };
        for (idx, val) in indices.into_iter().zip(sub_v) {
            out[idx] = val;
        }
    }
    out
}

#[test]
fn single_and_partitioned_differential_and_stage_parity() {
    let mut rng = Lcg(0xC0DA_2026_0920_0001);
    let block_dims = [3u32, 7u32, 32u32];

    // 240 randomized single traces (empty, single, duplicate-timestamp clusters `[M-13]`, multi-tile).
    for case_idx in 0..240usize {
        let n = match case_idx {
            0 => 0,
            1 => 1,
            2..=15 => (case_idx % 5) + 1,
            _ => rng.gen_range(2, 45) as usize,
        };
        let mut ts = Vec::with_capacity(n);
        let mut cur = rng.gen_rat(4);
        for i in 0..n {
            if i > 0 {
                cur = cur.add(&rng.gen_nonneg_delta());
            }
            ts.push(cur.clone_rat());
        }
        let theta: Vec<bool> = (0..n).map(|_| rng.gen_bool(2, 3)).collect();
        let eta: Vec<bool> = (0..n).map(|_| rng.gen_bool(1, 3)).collect();
        let iv = rng.gen_interval();

        let ref_since = direct_since_ref(&ts, &theta, &eta, &iv);
        let ref_until = direct_until_ref(&ts, &theta, &eta, &iv);

        assert_eq!(
            parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank),
            ref_since,
            "parallel_since MergeRank mismatch at case {case_idx}"
        );
        assert_eq!(
            parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::BinarySearch),
            ref_since,
            "parallel_since BinarySearch mismatch at case {case_idx}"
        );
        assert_eq!(
            parallel_until_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank),
            ref_until,
            "parallel_until MergeRank mismatch at case {case_idx}"
        );
        assert_eq!(
            parallel_until_with_mode(&ts, &theta, &eta, &iv, ScanMode::BinarySearch),
            ref_until,
            "parallel_until BinarySearch mismatch at case {case_idx}"
        );

        let (batch, iv_gpu) = marshal_single_trace(&ts, &theta, &eta, &iv)
            .expect("small randomized rationals must marshal cleanly");

        let mut baseline_since_stages = None;
        let mut baseline_until_stages = None;

        for &bdim in &block_dims {
            for mode in [GpuBoundsMode::BinarySearch, GpuBoundsMode::MergePath] {
                let backend = CpuSimBackend::new(bdim, mode);
                let disp = AdaptiveDispatcher::new(backend, 0);

                let (v_since, st_since) = disp
                    .eval_single_temporal(&ts, &theta, &eta, &iv, false)
                    .unwrap();
                assert_eq!(st_since.target, ExecutionTarget::CpuSim);
                assert_eq!(v_since, ref_since, "Since mismatch case {case_idx} bdim={bdim} mode={mode:?}");

                let (v_until, st_until) = disp
                    .eval_single_temporal(&ts, &theta, &eta, &iv, true)
                    .unwrap();
                assert_eq!(st_until.target, ExecutionTarget::CpuSim);
                assert_eq!(v_until, ref_until, "Until mismatch case {case_idx} bdim={bdim} mode={mode:?}");

                let stg_s = backend.run_since_stages(&batch, iv_gpu);
                let stg_u = backend.run_until_stages(&batch, iv_gpu);
                if let Some(ref base) = baseline_since_stages {
                    assert_eq!(&stg_s, base, "Since StageBuffers diverged at case {case_idx} bdim={bdim} mode={mode:?}");
                } else {
                    baseline_since_stages = Some(stg_s);
                }
                if let Some(ref base) = baseline_until_stages {
                    assert_eq!(&stg_u, base, "Until StageBuffers diverged at case {case_idx} bdim={bdim} mode={mode:?}");
                } else {
                    baseline_until_stages = Some(stg_u);
                }
            }
        }
    }

    // 110 randomized partitioned traces (interleaved keys, per-partition monotonicity, duplicates).
    let tenants = ["alice", "bob", "carol", "dave"];
    for case_idx in 0..110usize {
        let num_tenants = rng.gen_range(1, 4) as usize;
        let n = if case_idx == 0 {
            0
        } else {
            rng.gen_range(1, 55) as usize
        };
        let mut cur_per_tenant: Vec<ExactRat> = (0..num_tenants).map(|_| rng.gen_rat(3)).collect();
        let mut keys = Vec::with_capacity(n);
        let mut ts = Vec::with_capacity(n);
        let mut theta = Vec::with_capacity(n);
        let mut eta = Vec::with_capacity(n);
        for _ in 0..n {
            let tid = (rng.next_u32() as usize) % num_tenants;
            cur_per_tenant[tid] = cur_per_tenant[tid].add(&rng.gen_nonneg_delta());
            keys.push(PartitionTuple(vec![tenants[tid].to_string()]));
            ts.push(cur_per_tenant[tid].clone_rat());
            theta.push(rng.gen_bool(2, 3));
            eta.push(rng.gen_bool(1, 3));
        }
        let iv = rng.gen_interval();
        let ptrace = PartitionedTrace {
            keys: keys.clone(),
            ts: ts.clone(),
            theta: theta.clone(),
            eta: eta.clone(),
        };

        let ref_since = direct_partitioned_ref(&keys, &ts, &theta, &eta, &iv, false);
        let ref_until = direct_partitioned_ref(&keys, &ts, &theta, &eta, &iv, true);

        assert_eq!(
            parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank),
            ref_since
        );
        assert_eq!(
            parallel_partitioned_temporal(&ptrace, &iv, true, ScanMode::MergeRank),
            ref_until
        );

        let (batch, iv_gpu) = marshal_partitioned_trace(&keys, &ts, &theta, &eta, &iv)
            .expect("partitioned trace should marshal cleanly");
        let mut baseline_since_stages = None;
        let mut baseline_until_stages = None;

        for &bdim in &block_dims {
            for mode in [GpuBoundsMode::BinarySearch, GpuBoundsMode::MergePath] {
                let backend = CpuSimBackend::new(bdim, mode);
                let disp = AdaptiveDispatcher::new(backend, 0);

                let (v_s, st_s) = disp.eval_partitioned(&ptrace, &iv, false).unwrap();
                assert_eq!(st_s.target, ExecutionTarget::CpuSim);
                assert_eq!(v_s, ref_since, "Partitioned Since mismatch case {case_idx}");

                let (v_u, st_u) = disp.eval_partitioned(&ptrace, &iv, true).unwrap();
                assert_eq!(st_u.target, ExecutionTarget::CpuSim);
                assert_eq!(v_u, ref_until, "Partitioned Until mismatch case {case_idx}");

                let stg_s = backend.run_since_stages(&batch, iv_gpu);
                let stg_u = backend.run_until_stages(&batch, iv_gpu);
                if let Some(ref base) = baseline_since_stages {
                    assert_eq!(&stg_s, base, "Partitioned Since StageBuffers diverged at case {case_idx}");
                } else {
                    baseline_since_stages = Some(stg_s);
                }
                if let Some(ref base) = baseline_until_stages {
                    assert_eq!(&stg_u, base, "Partitioned Until StageBuffers diverged at case {case_idx}");
                } else {
                    baseline_until_stages = Some(stg_u);
                }
            }
        }
    }
}

#[test]
fn csr_internal_empty_segments_stage_and_verdict_parity() {
    // Segmented batch with seg_offsets = [0, 0, 2, 2, 3, 3]:
    // Seg 0: empty [0..0)
    // Seg 1: len 2 [0..2), ts = [10, 12], orig indices [2, 0] (scrambled permutation!)
    // Seg 2: empty [2..2)
    // Seg 3: len 1 [2..3), ts = [50], orig index [1]
    // Seg 4: empty [3..3)
    let raw_ts = [10i128, 12, 50];
    let ts_lo: Vec<u64> = raw_ts.iter().map(|&v| I128Gpu::from_i128(v).lo).collect();
    let ts_hi: Vec<i64> = raw_ts.iter().map(|&v| I128Gpu::from_i128(v).hi).collect();
    let flags = vec![
        FLAG_THETA | FLAG_ETA, // seg 1 event 0
        FLAG_THETA,            // seg 1 event 1
        FLAG_ETA,              // seg 3 event 0 (theta=false, eta=true)
    ];
    let seg_offsets = vec![0u32, 0, 2, 2, 3, 3];
    let seg_ids = vec![1u32, 1, 3];
    let orig_indices = vec![2u32, 0, 1];
    let batch = CsrTraceBatch::try_new(ts_lo, ts_hi, flags, seg_offsets, seg_ids, orig_indices, 3)
        .expect("CSR batch with internal empty segments should validate");
    assert_eq!(batch.num_segments(), 5);

    let iv = IntervalGpu::try_new(
        U128Gpu::from_u128(0),
        Some(U128Gpu::from_u128(2)),
        false,
        false,
    )
    .unwrap();

    // Expected packed segment verdicts for [0, 2]:
    // Since:
    //   seg1[0] (t=10, eta=true): j=0 works -> true (maps to orig[2])
    //   seg1[1] (t=12, theta=true, eta=false): j=0 has dt=2 <= 2, eta[0]=true, theta[1]=true -> true (maps to orig[0])
    //   seg3[0] (t=50, eta=true): j=0 works -> true (maps to orig[1])
    // Let's also test stricter theta=false at seg1[1] so Since gives [true, false, true]!
    let batch_strict = CsrTraceBatch::try_new(
        vec![I128Gpu::from_i128(10).lo, I128Gpu::from_i128(12).lo, I128Gpu::from_i128(50).lo],
        vec![I128Gpu::from_i128(10).hi, I128Gpu::from_i128(12).hi, I128Gpu::from_i128(50).hi],
        vec![FLAG_ETA, 0, FLAG_ETA], // seg1[0]: eta; seg1[1]: theta=0,eta=0; seg3[0]: eta
        vec![0u32, 0, 2, 2, 3, 3],
        vec![1u32, 1, 3],
        vec![2u32, 0, 1],
        3,
    )
    .unwrap();

    // For batch_strict:
    //   seg1[0] -> Since=true, Until=true  (placed at orig[2])
    //   seg1[1] -> Since=false, Until=false (placed at orig[0])
    //   seg3[0] -> Since=true, Until=true  (placed at orig[1])
    // => orig verdicts: [false, true, true]
    // Plus test Until across [seg1[0]=theta(no eta), seg1[1]=eta]:
    let batch_until = CsrTraceBatch::try_new(
        vec![I128Gpu::from_i128(10).lo, I128Gpu::from_i128(12).lo, I128Gpu::from_i128(50).lo],
        vec![I128Gpu::from_i128(10).hi, I128Gpu::from_i128(12).hi, I128Gpu::from_i128(50).hi],
        vec![FLAG_THETA, FLAG_ETA, 0], // seg1[0]: theta; seg1[1]: eta; seg3[0]: neither
        vec![0u32, 0, 2, 2, 3, 3],
        vec![1u32, 1, 3],
        vec![2u32, 0, 1],
        3,
    )
    .unwrap();
    // For batch_until with I=(0, 2]:
    //   Since: seg1[0]=false, seg1[1]=false (neither eta nor dt in (0,2] with right theta? Wait: Since seg1[1] j=0 eta=false -> false!), seg3[0]=false => [false, false, false]
    //   Until: seg1[0] can witness j=1 (dt=2 in (0,2], theta[0]=true, eta[1]=true) -> true (orig[2]); seg1[1]: j=1 dt=0 not in (0,2] -> false (orig[0]); seg3[0]: false (orig[1]) => [false, false, true]
    let iv_half_open = IntervalGpu::try_new(
        U128Gpu::from_u128(0),
        Some(U128Gpu::from_u128(2)),
        true,
        false,
    )
    .unwrap();

    // Expected `batch` verdicts mapped to `orig_indices = [2, 0, 1]`:
    //   Since: [true, true, true]
    //   Until: seg1[1] (orig[0], eta=false) -> false; seg3[0] (orig[1]) -> true; seg1[0] (orig[2]) -> true => [false, true, true]
    for (test_batch, test_iv, exp_since, exp_until) in [
        (&batch, iv, vec![true, true, true], vec![false, true, true]),
        (&batch_strict, iv, vec![false, true, true], vec![false, true, true]),
        (&batch_until, iv_half_open, vec![false, false, false], vec![false, false, true]),
    ] {
        let mut ref_since_stg = None;
        let mut ref_until_stg = None;
        for &bdim in &[1u32, 2, 3, 7, 32] {
            for mode in [GpuBoundsMode::BinarySearch, GpuBoundsMode::MergePath] {
                let backend = CpuSimBackend::new(bdim, mode);
                let s_stg = backend.run_since_stages(test_batch, test_iv);
                let u_stg = backend.run_until_stages(test_batch, test_iv);
                assert_eq!(s_stg.verdicts, exp_since, "empty-seg Since mismatch bdim={bdim} mode={mode:?}");
                assert_eq!(u_stg.verdicts, exp_until, "empty-seg Until mismatch bdim={bdim} mode={mode:?}");
                if let Some(ref b) = ref_since_stg {
                    assert_eq!(&s_stg, b);
                } else {
                    ref_since_stg = Some(s_stg);
                }
                if let Some(ref b) = ref_until_stg {
                    assert_eq!(&u_stg, b);
                } else {
                    ref_until_stg = Some(u_stg);
                }
            }
        }
    }
}

#[test]
fn extreme_i128_min_max_timestamps_zero_overflow() {
    assert_eq!(
        u128_diff_nonneg(I128Gpu::from_i128(i128::MAX), I128Gpu::from_i128(i128::MIN)).to_u128(),
        u128::MAX
    );
    assert_eq!(
        u128_diff_nonneg(I128Gpu::from_i128(-1), I128Gpu::from_i128(i128::MIN)).to_u128(),
        (i128::MAX as u128)
    );
    assert_eq!(
        u128_diff_nonneg(I128Gpu::from_i128(i128::MAX), I128Gpu::from_i128(-1)).to_u128(),
        (i128::MAX as u128) + 1
    );

    let ts = vec![
        ExactRat::from_i128(i128::MIN),
        ExactRat::from_i128(i128::MIN),
        ExactRat::from_i128(i128::MIN + 1),
        ExactRat::from_i128(i128::MIN + 3),
        ExactRat::from_i128(-1),
        ExactRat::zero(),
        ExactRat::from_i128(i128::MAX - 2),
        ExactRat::from_i128(i128::MAX - 1),
        ExactRat::from_i128(i128::MAX),
    ];
    let theta = vec![true, true, true, true, false, true, true, true, false];
    let eta = vec![true, false, false, true, true, false, true, false, true];
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));

    let ref_since = direct_since_ref(&ts, &theta, &eta, &iv);
    let ref_until = direct_until_ref(&ts, &theta, &eta, &iv);

    assert_eq!(
        parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank),
        ref_since
    );
    assert_eq!(
        parallel_until_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank),
        ref_until
    );

    let (batch, iv_gpu) = marshal_single_trace(&ts, &theta, &eta, &iv)
        .expect("all i128::MIN..=i128::MAX integers have denominator 1 and fit cleanly");
    let mut ref_s = None;
    let mut ref_u = None;

    for &bdim in &[3u32, 7u32, 32u32] {
        for mode in [GpuBoundsMode::BinarySearch, GpuBoundsMode::MergePath] {
            let backend = CpuSimBackend::new(bdim, mode);
            let disp = AdaptiveDispatcher::new(backend, 0);

            let (vs, sts) = disp
                .eval_single_temporal(&ts, &theta, &eta, &iv, false)
                .unwrap();
            assert_eq!(sts.target, ExecutionTarget::CpuSim);
            assert_eq!(vs, ref_since);

            let (vu, stu) = disp
                .eval_single_temporal(&ts, &theta, &eta, &iv, true)
                .unwrap();
            assert_eq!(stu.target, ExecutionTarget::CpuSim);
            assert_eq!(vu, ref_until);

            let stg_s = backend.run_since_stages(&batch, iv_gpu);
            let stg_u = backend.run_until_stages(&batch, iv_gpu);
            if let Some(ref b) = ref_s {
                assert_eq!(&stg_s, b);
            } else {
                ref_s = Some(stg_s);
            }
            if let Some(ref b) = ref_u {
                assert_eq!(&stg_u, b);
            } else {
                ref_u = Some(stg_u);
            }
        }
    }
}

#[test]
fn validation_rejects_malformed_csr_and_inputs_before_fallback() {
    // 1. CsrTraceBatch::try_new validation (`[M-4]`).
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0], vec![0, 0], vec![0, 2], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0], vec![0, 2], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![1, 2], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![0, 3], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![0, 2, 1, 2], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    // Non-monotone seg_offsets whose initial segment exceeds orig_len MUST return Err without panicking.
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0], vec![0], vec![0], vec![0, 2, 1], vec![0], vec![0], 1),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0], vec![0], vec![0], vec![0, 10, 1], vec![0], vec![0], 1),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![0, 1, 2], vec![0, 0], vec![0, 1], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    // Non-bijective orig_indices
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![0, 2], vec![0, 0], vec![0, 0], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![0, 2], vec![0, 0], vec![0, 2], 2),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    assert!(matches!(
        CsrTraceBatch::try_new(vec![0, 1], vec![0, 0], vec![0, 0], vec![0, 2], vec![0, 0], vec![0, 1], 3),
        Err(CudaInputError::InvalidCsrLayout(_))
    ));
    // Non-monotone timestamp within segment 0
    assert_eq!(
        CsrTraceBatch::try_new(vec![10, 9], vec![0, 0], vec![0, 0], vec![0, 2], vec![0, 0], vec![0, 1], 2).unwrap_err(),
        CudaInputError::NonMonotoneTimestamp { segment: 0, index: 1 }
    );

    // 2. AdaptiveDispatcher validation BEFORE BelowGpuThreshold / HardwareUnavailable (`[M-1]`).
    struct DisabledGpuBackend;
    impl GpuTemporalBackend for DisabledGpuBackend {
        fn backend_name(&self) -> &'static str {
            "disabled"
        }
        fn execution_target(&self) -> ExecutionTarget {
            ExecutionTarget::CudaHardware
        }
        fn is_hardware_available(&self) -> bool {
            false
        }
        fn launch_segmented_since(&self, _: &CsrTraceBatch, _: IntervalGpu) -> Result<Vec<bool>, CudaFallbackReason> {
            unreachable!("hardware unavailable")
        }
        fn launch_segmented_until(&self, _: &CsrTraceBatch, _: IntervalGpu) -> Result<Vec<bool>, CudaFallbackReason> {
            unreachable!("hardware unavailable")
        }
        fn launch_helly_queries(&self, _: &MarshaledHellyBatch) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
            unreachable!("hardware unavailable")
        }
    }

    let iv_ok = Interval::closed(ExactRat::zero(), ExactRat::from_i64(2));
    let iv_neg = Interval::closed(ExactRat::from_i64(-1), ExactRat::from_i64(2));
    let iv_deg_open = Interval {
        left: ExactRat::from_i64(1),
        right: RightBound::Finite(ExactRat::from_i64(1)),
        left_open: true,
        right_open: false,
    };

    for disp in [
        AdaptiveDispatcher::new(CpuSimBackend::default(), 10_000),
        AdaptiveDispatcher::new(CpuSimBackend::default(), 0),
    ] {
        assert_eq!(
            disp.eval_single_temporal(&[ExactRat::zero()], &[], &[true], &iv_ok, false).unwrap_err(),
            CudaInputError::MismatchedLengths
        );
        assert_eq!(
            disp.eval_single_temporal(&[ExactRat::zero()], &[true], &[true], &iv_neg, false).unwrap_err(),
            CudaInputError::MalformedInterval
        );
        assert_eq!(
            disp.eval_single_temporal(&[ExactRat::zero()], &[true], &[true], &iv_deg_open, false).unwrap_err(),
            CudaInputError::MalformedInterval
        );
        assert_eq!(
            disp.eval_single_temporal(
                &[ExactRat::from_i64(5), ExactRat::from_i64(4)],
                &[true, true],
                &[true, true],
                &iv_ok,
                false
            )
            .unwrap_err(),
            CudaInputError::NonMonotoneTimestamp { segment: 0, index: 1 }
        );

        let bad_ptrace = PartitionedTrace {
            keys: vec![
                PartitionTuple(vec!["a".to_string()]),
                PartitionTuple(vec!["b".to_string()]),
                PartitionTuple(vec!["a".to_string()]),
            ],
            ts: vec![ExactRat::from_i64(10), ExactRat::from_i64(1), ExactRat::from_i64(9)],
            theta: vec![true, true, true],
            eta: vec![true, true, true],
        };
        assert_eq!(
            disp.eval_partitioned(&bad_ptrace, &iv_ok, false).unwrap_err(),
            CudaInputError::NonMonotoneTimestamp { segment: 0, index: 2 }
        );

        let helly_ev = vec![HellyEventInput {
            guard_ok: true,
            lowers: vec![],
            uppers: vec![],
            excluded: vec![],
        }];
        assert!(matches!(
            disp.eval_helly_windows(&[0, 1], &helly_ev, &[HellyWindowQuery { seg_id: 1, lo_idx: 0, stop_idx: 1, query_guard_ok: true }]),
            Err(CudaInputError::InvalidHellyQuery(_))
        ));
        assert!(matches!(
            disp.eval_helly_windows(&[0, 1], &helly_ev, &[HellyWindowQuery { seg_id: 0, lo_idx: 1, stop_idx: 0, query_guard_ok: true }]),
            Err(CudaInputError::InvalidHellyQuery(_))
        ));
    }

    // 3. Valid inputs trigger documented fallback reasons AND still produce exact parity verdicts.
    let ts_valid = vec![ExactRat::zero(), ExactRat::from_i64(1), ExactRat::from_i64(2)];
    let theta_valid = vec![true, true, true];
    let eta_valid = vec![true, false, false];
    let expected = direct_since_ref(&ts_valid, &theta_valid, &eta_valid, &iv_ok);

    let (v_thresh, st_thresh) = AdaptiveDispatcher::new(CpuSimBackend::default(), 100)
        .eval_single_temporal(&ts_valid, &theta_valid, &eta_valid, &iv_ok, false)
        .unwrap();
    assert_eq!(st_thresh.target, ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold));
    assert_eq!(v_thresh, expected);

    let (v_nohw, st_nohw) = AdaptiveDispatcher::new(DisabledGpuBackend, 0)
        .eval_single_temporal(&ts_valid, &theta_valid, &eta_valid, &iv_ok, false)
        .unwrap();
    assert_eq!(st_nohw.target, ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable));
    assert_eq!(v_nohw, expected);

    // NonSmallRational (BigRat exceeding i128 denominator) triggers CpuFallback(NonSmallRational).
    let huge_den = ExactRat::new(1, i128::MAX).mul(&ExactRat::new(1, 3));
    assert!(matches!(huge_den, ExactRat::Big(_)));
    let (v_big, st_big) = AdaptiveDispatcher::new(CpuSimBackend::default(), 0)
        .eval_single_temporal(
            &[ExactRat::zero(), huge_den.clone_rat()],
            &[true, true],
            &[true, false],
            &iv_ok,
            false,
        )
        .unwrap();
    assert_eq!(st_big.target, ExecutionTarget::CpuFallback(CudaFallbackReason::NonSmallRational));
    assert_eq!(v_big, vec![true, true]);

    // Check marshal_single_trace reports MarshalError::Fallback directly too.
    assert_eq!(
        marshal_single_trace(&[huge_den], &[true], &[true], &iv_ok).unwrap_err(),
        MarshalError::Fallback(CudaFallbackReason::NonSmallRational)
    );
}

fn eval_helly_ref_direct(
    ev: &[HellyEventInput],
    q: HellyWindowQuery,
) -> (bool, bool) {
    let mut guards = q.query_guard_ok;
    let mut max_lo: Option<(ExactRat, bool)> = None;
    let mut min_hi: Option<(ExactRat, bool)> = None;
    let mut excluded: Vec<ExactRat> = Vec::new();
    for item in &ev[q.lo_idx..q.stop_idx] {
        guards &= item.guard_ok;
        for lb in &item.lowers {
            if let LowerBound::Finite { val, strict } = lb {
                max_lo = Some(match max_lo {
                    None => (val.clone_rat(), *strict),
                    Some((cur_v, cur_s)) => {
                        if val.lt_rat(&cur_v) {
                            (cur_v, cur_s)
                        } else if val.eq_rat(&cur_v) {
                            (cur_v, cur_s || *strict)
                        } else {
                            (val.clone_rat(), *strict)
                        }
                    }
                });
            }
        }
        for ub in &item.uppers {
            if let UpperBound::Finite { val, strict } = ub {
                min_hi = Some(match min_hi {
                    None => (val.clone_rat(), *strict),
                    Some((cur_v, cur_s)) => {
                        if cur_v.lt_rat(val) {
                            (cur_v, cur_s)
                        } else if cur_v.eq_rat(val) {
                            (cur_v, cur_s || *strict)
                        } else {
                            (val.clone_rat(), *strict)
                        }
                    }
                });
            }
        }
        excluded.extend(item.excluded.iter().map(|r| r.clone_rat()));
    }
    if !guards {
        return (false, false);
    }
    match (max_lo, min_hi) {
        (Some((l, ls)), Some((u, us))) => {
            if u.lt_rat(&l) {
                (false, false)
            } else if l.eq_rat(&u) {
                if ls || us {
                    (false, false)
                } else {
                    let hit = excluded.iter().any(|e| e.eq_rat(&l));
                    (!hit, true)
                }
            } else {
                (true, false)
            }
        }
        _ => (true, false),
    }
}

fn helly_query_to_smt(events: &[HellyEventInput], q: HellyWindowQuery) -> String {
    let mut conj = Vec::new();
    if !q.query_guard_ok {
        conj.push("false".to_string());
    }
    for ev in &events[q.lo_idx..q.stop_idx] {
        if !ev.guard_ok {
            conj.push("false".to_string());
        }
        for lb in &ev.lowers {
            if let LowerBound::Finite { val, strict } = lb {
                let op = if *strict { ">" } else { ">=" };
                conj.push(format!("({op} z {})", val.to_smtlib_real()));
            }
        }
        for ub in &ev.uppers {
            if let UpperBound::Finite { val, strict } = ub {
                let op = if *strict { "<" } else { "<=" };
                conj.push(format!("({op} z {})", val.to_smtlib_real()));
            }
        }
        for ex in &ev.excluded {
            conj.push(format!("(not (= z {}))", ex.to_smtlib_real()));
        }
    }
    if conj.is_empty() {
        "true".to_string()
    } else {
        format!("(and {})", conj.join(" "))
    }
}

fn run_z3_lra_batch(assertions: &[String]) -> Vec<bool> {
    let mut script = String::from("(set-logic LRA)\n(declare-fun z () Real)\n");
    for a in assertions {
        script.push_str("(push 1)\n(assert ");
        script.push_str(a);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }
    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to start /usr/bin/z3");
    {
        let stdin = child.stdin.as_mut().expect("z3 stdin");
        stdin.write_all(script.as_bytes()).expect("write z3 script");
    }
    let out = child.wait_with_output().expect("wait on z3");
    assert!(out.status.success(), "z3 exited abnormally: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| match l.trim() {
            "sat" => true,
            "unsat" => false,
            other => panic!("unexpected Z3 LRA answer: {other}"),
        })
        .collect()
}

#[test]
fn multi_window_helly_differential_and_z3_oracle() {
    // 1. Targeted `[M-8]` & edge cases: closed singleton vs open `(5, 5]`, `G0=false`, empty window, duplicate exclusions.
    let targeted_events = vec![
        // seg 0: [0, 2)
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }],
            uppers: vec![],
            excluded: vec![ExactRat::from_i64(5), ExactRat::from_i64(5)],
        },
        HellyEventInput {
            guard_ok: true,
            lowers: vec![],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false,
            }],
            excluded: vec![],
        },
        // seg 2 (after empty seg 1): [2, 5)
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(5),
                strict: true, // z > 5
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(5),
                strict: false, // z <= 5 -> (5, 5] empty!
            }],
            excluded: vec![ExactRat::from_i64(5)],
        },
        HellyEventInput {
            guard_ok: false, // G0=false kills window including idx 3!
            lowers: vec![],
            uppers: vec![],
            excluded: vec![],
        },
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::new(7, 3),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::new(7, 3),
                strict: false,
            }],
            excluded: vec![], // singleton 7/3 with NO exclusion -> sat=true, scanned_singleton=true
        },
    ];
    let targeted_seg_offsets = vec![0usize, 2, 2, 5];
    let targeted_queries = vec![
        // [0, 2): T=[5,5] with exclusion 5 at idx 0 -> (false, true)
        HellyWindowQuery { seg_id: 0, lo_idx: 0, stop_idx: 2, query_guard_ok: true },
        // [1, 2): z <= 5 -> (true, false)
        HellyWindowQuery { seg_id: 0, lo_idx: 1, stop_idx: 2, query_guard_ok: true },
        // [0, 0): empty window with guard true vs guard false
        HellyWindowQuery { seg_id: 0, lo_idx: 0, stop_idx: 0, query_guard_ok: true },
        HellyWindowQuery { seg_id: 1, lo_idx: 2, stop_idx: 2, query_guard_ok: false },
        // [2, 3): T=(5,5] -> empty open/closed interval -> (false, false)
        HellyWindowQuery { seg_id: 2, lo_idx: 2, stop_idx: 3, query_guard_ok: true },
        // [3, 5): guard_ok=false at idx 3 -> (false, false) (must NOT report scanned_singleton!)
        HellyWindowQuery { seg_id: 2, lo_idx: 3, stop_idx: 5, query_guard_ok: true },
        // [4, 5): T=[7/3, 7/3] with no exclusion -> (true, true)
        HellyWindowQuery { seg_id: 2, lo_idx: 4, stop_idx: 5, query_guard_ok: true },
        // [4, 5): query_guard_ok=false overrides singleton -> (false, false)
        HellyWindowQuery { seg_id: 2, lo_idx: 4, stop_idx: 5, query_guard_ok: false },
    ];

    let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 0);
    let (targeted_gpu, targeted_st) = disp
        .eval_helly_windows(&targeted_seg_offsets, &targeted_events, &targeted_queries)
        .unwrap();
    assert_eq!(targeted_st.target, ExecutionTarget::CpuSim);
    let targeted_exact =
        eval_helly_queries_exact(&targeted_seg_offsets, &targeted_events, &targeted_queries).unwrap();
    let expected_targeted = vec![
        (false, true),
        (true, false),
        (true, false),
        (false, false),
        (false, false),
        (false, false),
        (true, true),
        (false, false),
    ];
    assert_eq!(targeted_exact, expected_targeted);
    assert_eq!(targeted_gpu, expected_targeted);

    let marshaled = marshal_helly_batch(&targeted_seg_offsets, &targeted_events, &targeted_queries)
        .expect("targeted Helly batch should marshal cleanly");
    assert!(
        marshaled.excluded_sorted().windows(2).all(|w| w[0] <= w[1]),
        "marshaled excluded entries must be lexicographically sorted"
    );
    assert_eq!(marshaled.queries().len(), targeted_queries.len());
    let big_rat = ExactRat::new(1, i128::MAX).mul(&ExactRat::new(1, 3));
    assert!(matches!(big_rat, ExactRat::Big(_)));
    let big_ev = vec![HellyEventInput {
        guard_ok: true,
        lowers: vec![LowerBound::Finite {
            val: big_rat,
            strict: false,
        }],
        uppers: vec![],
        excluded: vec![],
    }];
    assert_eq!(
        marshal_helly_batch(
            &[0, 1],
            &big_ev,
            &[HellyWindowQuery {
                seg_id: 0,
                lo_idx: 0,
                stop_idx: 1,
                query_guard_ok: true,
            }],
        )
        .unwrap_err(),
        MarshalError::Fallback(CudaFallbackReason::NonSmallRational)
    );

    // 2. 120+ randomized multi-segment queries across shared batches, checked against Z3 LRA!
    let mut rng = Lcg(0xBEEF_CAFE_7777_0002);
    let mut smt_assertions = Vec::new();
    let mut expected_sat_flags = Vec::new();

    for batch_idx in 0..16usize {
        let num_segs = rng.gen_range(2, 5) as usize;
        let mut seg_offsets = Vec::with_capacity(num_segs + 1);
        seg_offsets.push(0usize);
        let mut events = Vec::new();

        for s in 0..num_segs {
            // Include occasional internal empty segment.
            let seg_len = if (batch_idx + s) % 5 == 1 {
                0
            } else {
                rng.gen_range(1, 18) as usize
            };
            for _ in 0..seg_len {
                let guard_ok = rng.gen_bool(9, 10);
                let num_l = rng.gen_range(0, 2) as usize;
                let num_u = rng.gen_range(0, 2) as usize;
                let num_ex = rng.gen_range(0, 3) as usize;

                let mut lowers = Vec::with_capacity(num_l);
                for _ in 0..num_l {
                    if rng.gen_bool(1, 5) {
                        lowers.push(LowerBound::NegInf);
                    } else {
                        lowers.push(LowerBound::Finite {
                            val: ExactRat::new(rng.gen_range(-4, 4) as i128, [1, 2, 3][rng.next_u32() as usize % 3]),
                            strict: rng.gen_bool(1, 2),
                        });
                    }
                }
                let mut uppers = Vec::with_capacity(num_u);
                for _ in 0..num_u {
                    if rng.gen_bool(1, 5) {
                        uppers.push(UpperBound::PosInf);
                    } else {
                        uppers.push(UpperBound::Finite {
                            val: ExactRat::new(rng.gen_range(-4, 4) as i128, [1, 2, 3][rng.next_u32() as usize % 3]),
                            strict: rng.gen_bool(1, 2),
                        });
                    }
                }
                let mut excluded = Vec::with_capacity(num_ex);
                for _ in 0..num_ex {
                    // Use small integer/rational pool so singleton hits happen frequently!
                    excluded.push(ExactRat::new(rng.gen_range(-4, 4) as i128, [1, 2, 3][rng.next_u32() as usize % 3]));
                }
                events.push(HellyEventInput {
                    guard_ok,
                    lowers,
                    uppers,
                    excluded,
                });
            }
            seg_offsets.push(events.len());
        }

        let mut queries = Vec::new();
        for _ in 0..10 {
            let seg_id = (rng.next_u32() as usize) % num_segs;
            let s0 = seg_offsets[seg_id];
            let s1 = seg_offsets[seg_id + 1];
            let (lo_idx, stop_idx) = if s0 == s1 {
                (s0, s1)
            } else {
                let a = rng.gen_range(s0 as i64, s1 as i64) as usize;
                let b = rng.gen_range(s0 as i64, s1 as i64) as usize;
                (a.min(b), a.max(b))
            };
            queries.push(HellyWindowQuery {
                seg_id,
                lo_idx,
                stop_idx,
                query_guard_ok: rng.gen_bool(9, 10),
            });
        }

        let exact_res = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
        let (gpu_res, st) = disp.eval_helly_windows(&seg_offsets, &events, &queries).unwrap();
        assert_eq!(st.target, ExecutionTarget::CpuSim);
        assert_eq!(gpu_res, exact_res, "Helly GPU vs crv-core mismatch in batch {batch_idx}");

        for (q_idx, q) in queries.iter().enumerate() {
            let direct = eval_helly_ref_direct(&events, *q);
            assert_eq!(exact_res[q_idx], direct, "Helly direct ref mismatch in batch {batch_idx} q {q_idx}");
            smt_assertions.push(helly_query_to_smt(&events, *q));
            expected_sat_flags.push(exact_res[q_idx].0);
        }
    }

    assert!(smt_assertions.len() >= 120);
    let z3_answers = run_z3_lra_batch(&smt_assertions);
    assert_eq!(z3_answers, expected_sat_flags, "Helly SMT-LIB2 Z3 LRA oracle mismatch");
}

#[test]
fn wave11_helly_batch_encapsulation_and_malformed_rational_input_errors() {
    let m0 = HellyMonoidGpu::new(
        true,
        HellyBoundGpu::finite(I128Gpu::from_i128(1), false),
        HellyBoundGpu::NONE,
    );
    let m1 = HellyMonoidGpu::new(
        true,
        HellyBoundGpu::NONE,
        HellyBoundGpu::finite(I128Gpu::from_i128(5), false),
    );
    let q_ok = HellyWindowQueryGpu::new(0, 0, 2, true);
    let e0 = ExcludedEntryGpu::new(I128Gpu::from_i128(2), 0, 0);
    let e1 = ExcludedEntryGpu::new(I128Gpu::from_i128(3), 0, 1);

    // Valid batch construction succeeds and exposes expected getters.
    let ok_batch = MarshaledHellyBatch::try_new(
        vec![0, 2],
        vec![m0, m1],
        vec![e0, e1],
        vec![q_ok],
    )
    .expect("valid MarshaledHellyBatch must pass validate()");
    assert_eq!(ok_batch.seg_offsets(), &[0, 2]);
    assert_eq!(ok_batch.event_monoids().len(), 2);
    assert_eq!(ok_batch.excluded_sorted(), &[e0, e1]);
    assert_eq!(ok_batch.queries(), &[q_ok]);
    assert_eq!(q_ok.empty_window_sat(), 1);
    assert!(HellyWindowQueryGpu::try_from_raw(0, 0, 1, 2).is_err());

    // C1 rejections: seg_offsets reversed, bad tail, seg_len > u32::MAX / 2, OOB query/excluded, unsorted excluded.
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![], vec![], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0], vec![], vec![], vec![q_ok]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![1, 2], vec![m0], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, 2, 1, 2], vec![m0, m1], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, 3], vec![m0, m1], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, (u32::MAX / 2) + 1], vec![], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(msg)) if msg.contains("u32::MAX / 2")
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 2],
            vec![m0, m1],
            vec![],
            vec![HellyWindowQueryGpu::new(1, 0, 1, true)],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 2],
            vec![m0, m1],
            vec![],
            vec![HellyWindowQueryGpu::new(0, 2, 1, true)],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 2],
            vec![m0, m1],
            vec![],
            vec![HellyWindowQueryGpu::new(0, 0, 3, true)],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 2],
            vec![m0, m1],
            vec![ExcludedEntryGpu::new(I128Gpu::from_i128(1), 1, 0)],
            vec![],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 2],
            vec![m0, m1],
            vec![ExcludedEntryGpu::new(I128Gpu::from_i128(1), 0, 2)],
            vec![],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 0, 2],
            vec![m0, m1],
            vec![ExcludedEntryGpu::new(I128Gpu::from_i128(1), 0, 0)],
            vec![],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 2],
            vec![m0, m1],
            vec![e1, e0],
            vec![],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));

    // m6: malformed rationals 0/0, 1/0, 1/-2 must raise Input errors, never silent CpuFallback.
    let bad_rats = [
        ExactRat::Small { num: 0, den: 0 },
        ExactRat::Small { num: 1, den: 0 },
        ExactRat::Small { num: 1, den: -2 },
    ];
    let iv_ok = Interval::closed(ExactRat::zero(), ExactRat::from_i64(2));
    for bad in &bad_rats {
        for min_thresh in [0usize, 10_000usize] {
            let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), min_thresh);
            assert!(matches!(
                disp.eval_single_temporal(&[bad.clone_rat()], &[true], &[true], &iv_ok, false),
                Err(CudaInputError::MalformedRational(_))
            ));
            let ptrace = PartitionedTrace {
                keys: vec![PartitionTuple(vec!["k".to_string()])],
                ts: vec![bad.clone_rat()],
                theta: vec![true],
                eta: vec![true],
            };
            assert!(matches!(
                disp.eval_partitioned(&ptrace, &iv_ok, false),
                Err(CudaInputError::MalformedRational(_))
            ));

            let bad_helly_events = [
                HellyEventInput {
                    guard_ok: true,
                    lowers: vec![LowerBound::Finite {
                        val: bad.clone_rat(),
                        strict: false,
                    }],
                    uppers: vec![],
                    excluded: vec![],
                },
                HellyEventInput {
                    guard_ok: true,
                    lowers: vec![],
                    uppers: vec![UpperBound::Finite {
                        val: bad.clone_rat(),
                        strict: false,
                    }],
                    excluded: vec![],
                },
                HellyEventInput {
                    guard_ok: true,
                    lowers: vec![],
                    uppers: vec![],
                    excluded: vec![bad.clone_rat()],
                },
            ];
            let queries = [HellyWindowQuery {
                seg_id: 0,
                lo_idx: 0,
                stop_idx: 1,
                query_guard_ok: true,
            }];
            for ev in bad_helly_events {
                assert!(matches!(
                    disp.eval_helly_windows(&[0, 1], &[ev.clone()], &queries),
                    Err(CudaInputError::MalformedRational(_))
                ));
                assert!(matches!(
                    marshal_helly_batch(&[0, 1], &[ev], &queries),
                    Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
                ));
            }
        }

        assert!(matches!(
            marshal_single_trace(&[bad.clone_rat()], &[true], &[true], &iv_ok),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
        let ptrace = PartitionedTrace {
            keys: vec![PartitionTuple(vec!["k".to_string()])],
            ts: vec![bad.clone_rat()],
            theta: vec![true],
            eta: vec![true],
        };
        assert!(matches!(
            marshal_partitioned_trace(&ptrace.keys, &ptrace.ts, &ptrace.theta, &ptrace.eta, &iv_ok),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
        let bad_iv = Interval {
            left: bad.clone_rat(),
            right: RightBound::Infinite,
            left_open: false,
            right_open: true,
        };
        assert!(matches!(
            marshal_single_trace(&[ExactRat::zero()], &[true], &[true], &bad_iv),
            Err(MarshalError::Input(CudaInputError::MalformedInterval))
        ));
    }
}
