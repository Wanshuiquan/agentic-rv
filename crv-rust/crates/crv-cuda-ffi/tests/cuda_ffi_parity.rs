use std::mem::{align_of, offset_of, size_of};

use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::rqc::{LowerBound, UpperBound};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, CsrTraceBatch, CudaFallbackReason, CudaInputError,
    ExcludedEntryGpu, ExecutionTarget, FLAG_ETA, FLAG_THETA, GpuBoundsMode, GpuTemporalBackend,
    HellyBoundGpu, HellyEventInput, HellyMonoidGpu, HellyWindowQuery, HellyWindowQueryGpu, I128Gpu,
    IntervalGpu, MarshalError, MarshaledHellyBatch, U128Gpu, eval_helly_queries_exact,
    marshal_helly_batch, marshal_partitioned_trace, marshal_single_trace,
};
use crv_cuda_ffi::{
    CudaHardwareBackend, clear_cuda_workspace_pool, cuda_device_name, cuda_hardware_available,
    is_nvcc_linked,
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

    fn gen_nonneg_delta(&mut self) -> ExactRat {
        match self.next_u32() % 6 {
            0 | 1 => ExactRat::zero(),
            2 => ExactRat::new(1, 2),
            3 => ExactRat::new(1, 3),
            4 => ExactRat::from_i64(1),
            _ => ExactRat::new(
                self.gen_range(0, 4) as i128,
                [1, 2, 3][self.next_u32() as usize % 3],
            ),
        }
    }

    fn gen_rat(&mut self, max_num: i64) -> ExactRat {
        let num = self.gen_range(-max_num, max_num) as i128;
        let dens = [1i128, 2, 3, 4, 5];
        let den = dens[(self.next_u32() as usize) % dens.len()];
        ExactRat::new(num, den)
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
            0 => Interval::closed(ExactRat::zero(), ExactRat::zero()),
            1 => Interval::closed(a.clone_rat(), a),
            2 | 3 => Interval::unbounded(a, kind == 3),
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

#[test]
fn ffi_abi_and_dispatcher_contracts() {
    assert_eq!(size_of::<I128Gpu>(), 16);
    assert_eq!(align_of::<I128Gpu>(), 8);
    assert_eq!(offset_of!(I128Gpu, lo), 0);
    assert_eq!(offset_of!(I128Gpu, hi), 8);

    assert_eq!(size_of::<U128Gpu>(), 16);
    assert_eq!(align_of::<U128Gpu>(), 8);
    assert_eq!(size_of::<IntervalGpu>(), 40);
    assert_eq!(align_of::<IntervalGpu>(), 8);
    assert_eq!(size_of::<HellyBoundGpu>(), 24);
    assert_eq!(align_of::<HellyBoundGpu>(), 8);
    assert_eq!(size_of::<HellyMonoidGpu>(), 56);
    assert_eq!(align_of::<HellyMonoidGpu>(), 8);
    assert_eq!(size_of::<HellyWindowQueryGpu>(), 16);
    assert_eq!(align_of::<HellyWindowQueryGpu>(), 4);
    assert_eq!(size_of::<ExcludedEntryGpu>(), 24);
    assert_eq!(align_of::<ExcludedEntryGpu>(), 8);

    let b_bsearch = CudaHardwareBackend::default();
    let b_merge = CudaHardwareBackend::new(GpuBoundsMode::MergePath);
    assert_eq!(b_bsearch.backend_name(), "cuda-hw-bsearch");
    assert_eq!(b_merge.backend_name(), "cuda-hw-merge");
    assert_eq!(b_bsearch.execution_target(), ExecutionTarget::CudaHardware);

    // Input validation still fails upfront even with large min_batch_threshold.
    let disp_hi = AdaptiveDispatcher::new(b_bsearch, 999);
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(2));
    assert_eq!(
        disp_hi
            .eval_single_temporal(
                &[ExactRat::from_i64(2), ExactRat::from_i64(1)],
                &[true, true],
                &[true, false],
                &iv,
                false,
            )
            .unwrap_err(),
        CudaInputError::NonMonotoneTimestamp {
            segment: 0,
            index: 1,
        }
    );
    let bad_iv = Interval {
        left: ExactRat::from_i64(3),
        right: RightBound::Finite(ExactRat::from_i64(1)),
        left_open: false,
        right_open: false,
    };
    assert_eq!(
        disp_hi
            .eval_single_temporal(&[ExactRat::zero()], &[true], &[true], &bad_iv, false)
            .unwrap_err(),
        CudaInputError::MalformedInterval
    );

    let disp = AdaptiveDispatcher::new(b_bsearch, 1);
    let ts = vec![
        ExactRat::zero(),
        ExactRat::from_i64(1),
        ExactRat::from_i64(1),
        ExactRat::from_i64(3),
    ];
    let theta = vec![true, true, true, false];
    let eta = vec![true, false, false, true];
    let expected = parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank);
    let (verdicts, stats) = disp.eval_single_temporal(&ts, &theta, &eta, &iv, false).unwrap();
    assert_eq!(verdicts, expected);

    if cuda_hardware_available() {
        assert!(is_nvcc_linked());
        assert!(cuda_device_name().is_some_and(|s| !s.is_empty()));
        assert_eq!(stats.target, ExecutionTarget::CudaHardware);
    } else {
        assert!(!is_nvcc_linked() || cuda_device_name().is_none());
        assert_eq!(
            stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
    }
}

#[test]
fn cuda_hardware_randomized_temporal_and_helly_parity() {
    let require_hw = std::env::var("CRV_REQUIRE_CUDA_HW").as_deref() == Ok("1");
    let hw_ok = cuda_hardware_available();
    if require_hw {
        assert!(
            is_nvcc_linked(),
            "CRV_REQUIRE_CUDA_HW=1 requires nvcc-linked build"
        );
        assert!(
            hw_ok,
            "CRV_REQUIRE_CUDA_HW=1 requires an accessible CUDA GPU"
        );
        let name = cuda_device_name().expect("CUDA device name must be queryable");
        assert!(!name.trim().is_empty());
        eprintln!("[crv-cuda-ffi] Detected live CUDA device: {name}");
    }

    let iv_zero = IntervalGpu::try_new(U128Gpu::ZERO, Some(U128Gpu::ZERO), false, false).unwrap();
    let sample_batch = CsrTraceBatch::try_new(
        vec![0, 5],
        vec![0, 0],
        vec![FLAG_THETA | FLAG_ETA, FLAG_THETA],
        vec![0, 2],
        vec![0, 0],
        vec![0, 1],
        2,
    )
    .unwrap();

    if !hw_ok {
        let b = CudaHardwareBackend::default();
        assert_eq!(
            b.launch_segmented_since(&sample_batch, iv_zero),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            b.launch_segmented_since_timed(&sample_batch, iv_zero),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            b.launch_segmented_until(&sample_batch, iv_zero),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            b.launch_segmented_until_timed(&sample_batch, iv_zero),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        let h_batch = marshal_helly_batch(
            &[0, 1],
            &[HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::from_i64(1),
                    strict: false,
                }],
                uppers: vec![],
                excluded: vec![],
            }],
            &[HellyWindowQuery {
                seg_id: 0,
                lo_idx: 0,
                stop_idx: 1,
                query_guard_ok: true,
            }],
        )
        .unwrap();
        assert_eq!(
            b.launch_helly_queries(&h_batch),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            b.launch_helly_queries_timed(&h_batch),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        let disp_hw_fallback = AdaptiveDispatcher::new(b, 0);
        let (_, st_fb) = disp_hw_fallback
            .eval_single_temporal(&[ExactRat::zero()], &[true], &[true], &Interval::closed(ExactRat::zero(), ExactRat::zero()), false)
            .unwrap();
        assert_eq!(
            st_fb.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(st_fb.phase_timings, None);
        return;
    }

    let mut rng = Lcg(0xfeed_face_cafe_beef);
    let hw_bsearch = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
    let hw_merge = CudaHardwareBackend::new(GpuBoundsMode::MergePath);
    let sim_bsearch = CpuSimBackend::new(32, GpuBoundsMode::BinarySearch);
    let sim_merge = CpuSimBackend::new(7, GpuBoundsMode::MergePath);

    // 1. 150 randomized single-trace temporal parity cases (Since & Until, BinarySearch & MergePath)
    for case in 0..150usize {
        let n = (rng.next_u32() as usize) % 200;
        let mut ts = Vec::with_capacity(n);
        let mut cur = ExactRat::new(rng.gen_range(-20, 20) as i128, 3);
        for _ in 0..n {
            cur = cur.add(&rng.gen_nonneg_delta());
            ts.push(cur.clone_rat());
        }
        let theta: Vec<bool> = (0..n).map(|_| rng.gen_bool(4, 5)).collect();
        let eta: Vec<bool> = (0..n).map(|_| rng.gen_bool(1, 3)).collect();
        let iv = rng.gen_interval();
        let is_until = case % 2 == 1;

        let cpu_ref = if is_until {
            parallel_until_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank)
        } else {
            parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank)
        };

        for (hw, sim, label) in [
            (hw_bsearch, sim_bsearch, "bsearch"),
            (hw_merge, sim_merge, "merge"),
        ] {
            let disp_hw = AdaptiveDispatcher::new(hw, 1);
            let disp_sim = AdaptiveDispatcher::new(sim, 1);
            let (out_hw, st_hw) = disp_hw
                .eval_single_temporal(&ts, &theta, &eta, &iv, is_until)
                .unwrap();
            let (out_sim, st_sim) = disp_sim
                .eval_single_temporal(&ts, &theta, &eta, &iv, is_until)
                .unwrap();
            assert_eq!(
                st_hw.target,
                ExecutionTarget::CudaHardware,
                "single case {case} ({label})"
            );
            assert_eq!(st_sim.phase_timings, None);
            if n > 0 {
                let pt = st_hw.phase_timings.expect("CUDA hardware phase timings present");
                assert!(pt.h2d_ms.is_finite() && pt.h2d_ms >= 0.0);
                assert!(pt.kernel_ms.is_finite() && pt.kernel_ms >= 0.0);
                assert!(pt.d2h_ms.is_finite() && pt.d2h_ms >= 0.0);
            } else {
                assert_eq!(st_hw.phase_timings, None);
            }
            assert_eq!(out_hw, out_sim, "single hw vs sim case {case} ({label})");
            assert_eq!(out_hw, cpu_ref, "single hw vs cpu case {case} ({label})");
        }
    }

    // 2. 200 randomized partitioned multi-segment temporal parity cases (up to 32 partitions + duplicate ties)
    for case in 0..200usize {
        let n = (rng.next_u32() as usize) % 300;
        let num_keys = 1 + ((rng.next_u32() as usize) % 16);
        let mut keys = Vec::with_capacity(n);
        let mut ts = Vec::with_capacity(n);
        let mut cur_by_key = vec![ExactRat::new(rng.gen_range(-10, 10) as i128, 2); num_keys];
        for _ in 0..n {
            let k = (rng.next_u32() as usize) % num_keys;
            cur_by_key[k] = cur_by_key[k].add(&rng.gen_nonneg_delta());
            keys.push(PartitionTuple(vec![format!("p_{k:02}")]));
            ts.push(cur_by_key[k].clone_rat());
        }
        let theta: Vec<bool> = (0..n).map(|_| rng.gen_bool(4, 5)).collect();
        let eta: Vec<bool> = (0..n).map(|_| rng.gen_bool(1, 3)).collect();
        let ptrace = PartitionedTrace {
            keys,
            ts,
            theta,
            eta,
        };
        let iv = rng.gen_interval();
        let is_until = case % 2 == 1;
        let cpu_ref = parallel_partitioned_temporal(&ptrace, &iv, is_until, ScanMode::MergeRank);

        for (hw, sim, label) in [
            (hw_bsearch, sim_bsearch, "part-bsearch"),
            (hw_merge, sim_merge, "part-merge"),
        ] {
            let disp_hw = AdaptiveDispatcher::new(hw, 1);
            let disp_sim = AdaptiveDispatcher::new(sim, 1);
            let (out_hw, st_hw) = disp_hw.eval_partitioned(&ptrace, &iv, is_until).unwrap();
            let (out_sim, st_sim) = disp_sim.eval_partitioned(&ptrace, &iv, is_until).unwrap();
            assert_eq!(
                st_hw.target,
                ExecutionTarget::CudaHardware,
                "part case {case} ({label})"
            );
            assert_eq!(st_sim.phase_timings, None);
            if n > 0 {
                let pt = st_hw.phase_timings.expect("CUDA partitioned phase timings present");
                assert!(pt.h2d_ms.is_finite() && pt.h2d_ms >= 0.0);
                assert!(pt.kernel_ms.is_finite() && pt.kernel_ms >= 0.0);
                assert!(pt.d2h_ms.is_finite() && pt.d2h_ms >= 0.0);
            }
            assert_eq!(out_hw, out_sim, "part hw vs sim case {case} ({label})");
            assert_eq!(out_hw, cpu_ref, "part hw vs cpu case {case} ({label})");
        }
    }

    // 3. Internal empty segments `[0, 0, 2, 2, 3, 3]` + extreme i128::MIN/i128::MAX boundary batch
    let g_min = I128Gpu::from_i128(i128::MIN);
    let g_min1 = I128Gpu::from_i128(i128::MIN + 1);
    let g_max = I128Gpu::from_i128(i128::MAX);
    let ext_ts_lo = vec![g_min.lo, g_min1.lo, g_max.lo];
    let ext_ts_hi = vec![g_min.hi, g_min1.hi, g_max.hi];
    let ext_batch = CsrTraceBatch::try_new(
        ext_ts_lo,
        ext_ts_hi,
        vec![FLAG_THETA | FLAG_ETA, FLAG_THETA, FLAG_THETA | FLAG_ETA],
        vec![0, 0, 2, 2, 3, 3],
        vec![1, 1, 3],
        vec![2, 0, 1],
        3,
    )
    .unwrap();
    let full_span_iv = IntervalGpu::try_new(U128Gpu::ZERO, None, false, false).unwrap();
    let one_iv = IntervalGpu::try_new(U128Gpu::ZERO, Some(U128Gpu::from_u128(5)), false, false).unwrap();
    for iv_g in [full_span_iv, one_iv] {
        for is_until in [false, true] {
            let hw_b = if is_until {
                hw_bsearch.launch_segmented_until(&ext_batch, iv_g).unwrap()
            } else {
                hw_bsearch.launch_segmented_since(&ext_batch, iv_g).unwrap()
            };
            let hw_m = if is_until {
                hw_merge.launch_segmented_until(&ext_batch, iv_g).unwrap()
            } else {
                hw_merge.launch_segmented_since(&ext_batch, iv_g).unwrap()
            };
            let sim_b = if is_until {
                sim_bsearch.launch_segmented_until(&ext_batch, iv_g).unwrap()
            } else {
                sim_bsearch.launch_segmented_since(&ext_batch, iv_g).unwrap()
            };
            assert_eq!(hw_b, sim_b, "empty-seg/i128 bsearch until={is_until}");
            assert_eq!(hw_m, sim_b, "empty-seg/i128 merge until={is_until}");
        }
    }

    // Also sanity-check marshal_single_trace parity at scale n=10_000.
    let large_n = 10_000usize;
    let mut ts_large = Vec::with_capacity(large_n);
    let mut acc = ExactRat::zero();
    for i in 0..large_n {
        if i % 3 != 0 {
            acc = acc.add(&ExactRat::from_i64(1));
        }
        ts_large.push(acc.clone_rat());
    }
    let th_large = vec![true; large_n];
    let et_large: Vec<bool> = (0..large_n).map(|i| i % 7 == 0).collect();
    let iv_large = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let (batch_large, iv_large_gpu) =
        marshal_single_trace(&ts_large, &th_large, &et_large, &iv_large).unwrap();
    let out_large_hw = hw_bsearch
        .launch_segmented_since(&batch_large, iv_large_gpu)
        .unwrap();
    let out_large_merge_hw = hw_merge
        .launch_segmented_since(&batch_large, iv_large_gpu)
        .unwrap();
    let out_large_cpu = parallel_since_with_mode(
        &ts_large,
        &th_large,
        &et_large,
        &iv_large,
        ScanMode::MergeRank,
    );
    assert_eq!(out_large_hw, out_large_cpu);
    assert_eq!(out_large_merge_hw, out_large_cpu);

    // 4. 160+ randomized multi-window Helly queries (including empty segments & closed singletons)
    for case in 0..165usize {
        let num_segs = 1 + ((rng.next_u32() as usize) % 6);
        let mut seg_offsets = Vec::with_capacity(num_segs + 1);
        seg_offsets.push(0usize);
        let mut events = Vec::new();
        for s in 0..num_segs {
            let seg_len = if s == 0 && case % 5 == 0 {
                0
            } else {
                (rng.next_u32() as usize) % 12
            };
            for _ in 0..seg_len {
                let mut lowers = Vec::new();
                let mut uppers = Vec::new();
                let mut excluded = Vec::new();
                let singleton_val = if case % 2 == 0 {
                    ExactRat::from_i64(rng.gen_range(-2, 2))
                } else {
                    rng.gen_rat(4)
                };
                if rng.gen_bool(1, 2) {
                    lowers.push(LowerBound::Finite {
                        val: singleton_val.clone_rat(),
                        strict: rng.gen_bool(1, 5),
                    });
                }
                if rng.gen_bool(1, 2) {
                    uppers.push(UpperBound::Finite {
                        val: if rng.gen_bool(2, 3) {
                            singleton_val.clone_rat()
                        } else {
                            rng.gen_rat(4)
                        },
                        strict: rng.gen_bool(1, 5),
                    });
                }
                let excl_cnt = (rng.next_u32() as usize) % 3;
                for _ in 0..excl_cnt {
                    excluded.push(if rng.gen_bool(1, 2) {
                        singleton_val.clone_rat()
                    } else {
                        rng.gen_rat(4)
                    });
                }
                events.push(HellyEventInput {
                    guard_ok: rng.gen_bool(9, 10),
                    lowers,
                    uppers,
                    excluded,
                });
            }
            seg_offsets.push(events.len());
        }

        let mut queries = Vec::new();
        for q_idx in 0..4usize {
            let seg_id = (rng.next_u32() as usize) % num_segs;
            let s0 = seg_offsets[seg_id];
            let s1 = seg_offsets[seg_id + 1];
            let (lo_idx, stop_idx) = if s0 == s1 || (q_idx == 0 && case % 3 == 0) {
                (s0, s0)
            } else {
                let a = s0 + ((rng.next_u32() as usize) % (s1 - s0 + 1));
                let b = s0 + ((rng.next_u32() as usize) % (s1 - s0 + 1));
                (a.min(b), a.max(b))
            };
            queries.push(HellyWindowQuery {
                seg_id,
                lo_idx,
                stop_idx,
                query_guard_ok: rng.gen_bool(4, 5),
            });
        }

        let exact = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
        let disp_hw = AdaptiveDispatcher::new(hw_bsearch, 1);
        let disp_sim = AdaptiveDispatcher::new(sim_bsearch, 1);
        let (hw_out, hw_st) = disp_hw
            .eval_helly_windows(&seg_offsets, &events, &queries)
            .unwrap();
        let (sim_out, sim_st) = disp_sim
            .eval_helly_windows(&seg_offsets, &events, &queries)
            .unwrap();
        assert_eq!(hw_st.target, ExecutionTarget::CudaHardware);
        assert_eq!(sim_st.phase_timings, None);
        if !queries.is_empty() {
            let pt = hw_st.phase_timings.expect("CUDA Helly phase timings present");
            assert!(pt.h2d_ms.is_finite() && pt.h2d_ms >= 0.0);
            assert!(pt.kernel_ms.is_finite() && pt.kernel_ms >= 0.0);
            assert!(pt.d2h_ms.is_finite() && pt.d2h_ms >= 0.0);
        }
        assert_eq!(hw_out, sim_out, "helly hw vs sim case {case}");
        assert_eq!(hw_out, exact, "helly hw vs exact case {case}");
    }
}

#[test]
fn ffi_wave11_helly_validation_and_malformed_rationals() {
    let m0 = HellyMonoidGpu::new(true, HellyBoundGpu::NONE, HellyBoundGpu::NONE);
    let e0 = ExcludedEntryGpu::new(I128Gpu::from_i128(1), 0, 0);
    let e1 = ExcludedEntryGpu::new(I128Gpu::from_i128(2), 0, 0);

    // MarshaledHellyBatch::try_new enforces C1 layout invariants before any FFI call can accept it.
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, 2, 1], vec![m0], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, 2], vec![m0], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, (u32::MAX / 2) + 1], vec![], vec![], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(
            vec![0, 1],
            vec![m0],
            vec![],
            vec![HellyWindowQueryGpu::new(0, 0, 2, true)],
        ),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));
    assert!(matches!(
        MarshaledHellyBatch::try_new(vec![0, 1], vec![m0], vec![e1, e0], vec![]),
        Err(CudaInputError::InvalidHellyQuery(_))
    ));

    // m6: malformed rationals 0/0, 1/0, 1/-2 are rejected as input errors (never silent CpuFallback).
    let disp = AdaptiveDispatcher::new(CudaHardwareBackend::default(), 0);
    let iv_ok = Interval::closed(ExactRat::zero(), ExactRat::from_i64(2));
    for bad in [
        ExactRat::Small { num: 0, den: 0 },
        ExactRat::Small { num: 1, den: 0 },
        ExactRat::Small { num: 1, den: -2 },
    ] {
        assert!(matches!(
            disp.eval_single_temporal(&[bad.clone_rat()], &[true], &[true], &iv_ok, false),
            Err(CudaInputError::MalformedRational(_))
        ));
        let ptrace = PartitionedTrace {
            keys: vec![PartitionTuple(vec!["p".to_string()])],
            ts: vec![bad.clone_rat()],
            theta: vec![true],
            eta: vec![true],
        };
        assert!(matches!(
            disp.eval_partitioned(&ptrace, &iv_ok, false),
            Err(CudaInputError::MalformedRational(_))
        ));
        assert!(matches!(
            marshal_partitioned_trace(&ptrace.keys, &ptrace.ts, &ptrace.theta, &ptrace.eta, &iv_ok),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
        let ev = HellyEventInput {
            guard_ok: true,
            lowers: vec![],
            uppers: vec![],
            excluded: vec![bad],
        };
        assert!(matches!(
            disp.eval_helly_windows(
                &[0, 1],
                &[ev],
                &[HellyWindowQuery {
                    seg_id: 0,
                    lo_idx: 0,
                    stop_idx: 1,
                    query_guard_ok: true,
                }],
            ),
            Err(CudaInputError::MalformedRational(_))
        ));
    }
}

fn nra_pow2(mut exp: u32) -> ExactRat {
    let mut base = ExactRat::from_i64(2);
    let mut acc = ExactRat::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(&base);
        }
    }
    acc
}

fn nra_poly_mul(
    a: &crv_core::nra_rqc::UniPolyRat,
    b: &crv_core::nra_rqc::UniPolyRat,
) -> crv_core::nra_rqc::UniPolyRat {
    let at = a.trim();
    let bt = b.trim();
    if at.coeffs.is_empty() || bt.coeffs.is_empty() {
        return crv_core::nra_rqc::UniPolyRat::zero();
    }
    let mut out = vec![ExactRat::zero(); at.coeffs.len() + bt.coeffs.len() - 1];
    for (i, ca) in at.coeffs.iter().enumerate() {
        for (j, cb) in bt.coeffs.iter().enumerate() {
            out[i + j] = out[i + j].add(&ca.mul(cb));
        }
    }
    crv_core::nra_rqc::UniPolyRat::from_coeffs(out)
}

#[test]
fn cuda_ffi_nra_filter_hardware_and_fallback_parity() {
    use crv_core::nra_interval_filter::{DEFAULT_NRA_FILTER_GRID_CELLS, NraFilterVerdict};
    use crv_core::nra_rqc::{BoolNRA, UniPolyRat, nra_decide_1};
    use crv_core::rqc::CmpOp;
    use crv_cuda::nra_filter::{
        GpuNraFilterBackend, decide_nra_batch_with_filter, marshal_nra_filter_batch,
    };

    let require_hw = std::env::var("CRV_REQUIRE_CUDA_HW").as_deref() == Ok("1");
    let hw_ok = cuda_hardware_available();
    if require_hw {
        assert!(
            is_nvcc_linked(),
            "CRV_REQUIRE_CUDA_HW=1 requires nvcc-linked build"
        );
        assert!(
            hw_ok,
            "CRV_REQUIRE_CUDA_HW=1 requires an accessible CUDA GPU"
        );
    }

    let poly_i = |coeffs: &[i64]| {
        UniPolyRat::from_coeffs(coeffs.iter().copied().map(ExactRat::from_i64).collect())
    };
    let atom_i = |coeffs: &[i64], op: CmpOp| BoolNRA::Atom {
        poly: poly_i(coeffs),
        op,
    };

    // Build 1,120 marshalable mixed 1D NRA formulas covering:
    //  - non-convex multi-interval windows: (x^2 - 1)(x^2 - 4) < 0
    //  - positive-definite unsatisfiable windows: x^2 + 1 < 0, (x^2 + 1)(x^2 + 2) <= 0
    //  - even-multiplicity tangency / clustered double roots: (x^2 - 2)^2 <= 0, (x - 1)^2 (x - 1.00001)^2 <= 0
    //  - in-kernel Horner overflow (~2^1000 + 2^600 x^2 <= 0)
    //  - 600+ pseudo-random degree <= 4 Boolean combinations
    let sq_m2 = poly_i(&[-2, 0, 1]);
    let tangency_poly = nra_poly_mul(&sq_m2, &sq_m2);
    let r1 = poly_i(&[-1, 1]);
    let r2 = UniPolyRat::from_coeffs(vec![
        ExactRat::new(-100_001, 100_000),
        ExactRat::from_i64(1),
    ]);
    let cluster_poly = nra_poly_mul(&nra_poly_mul(&r1, &r1), &nra_poly_mul(&r2, &r2));
    let horner_ov_poly =
        UniPolyRat::from_coeffs(vec![nra_pow2(1000), ExactRat::zero(), nra_pow2(600)]);
    let pd_prod = nra_poly_mul(&poly_i(&[1, 0, 1]), &poly_i(&[2, 0, 1]));

    let mut rng = Lcg(0x2026_0920_cafe_1d3a);
    let mut formulas = Vec::with_capacity(1_120);
    for idx in 0..1_120usize {
        let phi = match idx % 10 {
            0 => atom_i(&[4, 0, -5, 0, 1], CmpOp::Lt),
            1 => atom_i(&[1, 0, 1], CmpOp::Lt),
            2 => BoolNRA::Atom {
                poly: pd_prod.clone(),
                op: CmpOp::Le,
            },
            3 => BoolNRA::Atom {
                poly: tangency_poly.clone(),
                op: if idx % 20 == 3 { CmpOp::Le } else { CmpOp::Lt },
            },
            4 => BoolNRA::Atom {
                poly: cluster_poly.clone(),
                op: CmpOp::Le,
            },
            5 => BoolNRA::Atom {
                poly: horner_ov_poly.clone(),
                op: CmpOp::Le,
            },
            _ => {
                let deg = (rng.next_u32() as usize) % 4;
                let a = UniPolyRat::from_coeffs(
                    (0..=deg).map(|_| rng.gen_rat(6)).collect(),
                );
                let b = UniPolyRat::from_coeffs(
                    (0..=2).map(|_| rng.gen_rat(5)).collect(),
                );
                let cmp1 = match rng.next_u32() % 6 {
                    0 => CmpOp::Eq,
                    1 => CmpOp::Ne,
                    2 => CmpOp::Lt,
                    3 => CmpOp::Le,
                    4 => CmpOp::Gt,
                    _ => CmpOp::Ge,
                };
                let cmp2 = if rng.gen_bool(1, 2) {
                    CmpOp::Lt
                } else {
                    CmpOp::Ge
                };
                match rng.next_u32() % 3 {
                    0 => BoolNRA::Atom { poly: a, op: cmp1 },
                    1 => BoolNRA::Conj(
                        Box::new(BoolNRA::Atom { poly: a, op: cmp1 }),
                        Box::new(BoolNRA::Atom { poly: b, op: cmp2 }),
                    ),
                    _ => BoolNRA::Disj(
                        Box::new(BoolNRA::Atom { poly: a, op: cmp1 }),
                        Box::new(BoolNRA::Neg(Box::new(BoolNRA::Atom { poly: b, op: cmp2 }))),
                    ),
                }
            }
        };
        formulas.push(phi);
    }

    let exact_ref: Vec<bool> = formulas
        .iter()
        .map(|phi| nra_decide_1(phi).unwrap())
        .collect();
    let backend = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
    let grid_cells = DEFAULT_NRA_FILTER_GRID_CELLS as u32;
    let batch = marshal_nra_filter_batch(&formulas, grid_cells).unwrap();

    // Super-huge 2^1100 rational triggers marshal-level ScaledValueOverflow fallback cleanly on both CPU/GPU hosts.
    let too_large = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![nra_pow2(1100), ExactRat::zero(), ExactRat::one()]),
        op: CmpOp::Lt,
    };

    if !hw_ok {
        assert_eq!(
            backend.launch_nra_filter_batch(&batch),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            backend.launch_nra_filter_batch_timed(&batch),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        let (out, stats) = decide_nra_batch_with_filter(&backend, &formulas, grid_cells, 1).unwrap();
        assert_eq!(out, exact_ref);
        assert_eq!(
            stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(stats.phase_timings, None);
        assert_eq!(stats.unknown_fallback_count, formulas.len());
        return;
    }

    let (raw_verdicts, timed_only) = backend.launch_nra_filter_batch_timed(&batch).unwrap();
    assert_eq!(raw_verdicts.len(), formulas.len());
    let timed_only = timed_only.expect("CUDA hardware phase timings must be populated on timed NRA launch");
    assert!(timed_only.h2d_ms.is_finite() && timed_only.h2d_ms >= 0.0);
    assert!(timed_only.kernel_ms.is_finite() && timed_only.kernel_ms >= 0.0);
    assert!(timed_only.d2h_ms.is_finite() && timed_only.d2h_ms >= 0.0);
    assert_eq!(raw_verdicts[0], NraFilterVerdict::DefiniteTrue);
    assert_eq!(raw_verdicts[1], NraFilterVerdict::DefiniteFalse);
    assert_eq!(raw_verdicts[2], NraFilterVerdict::DefiniteFalse);
    assert_eq!(raw_verdicts[3], NraFilterVerdict::Unknown);
    assert_eq!(raw_verdicts[4], NraFilterVerdict::Unknown);
    assert_eq!(raw_verdicts[5], NraFilterVerdict::Unknown);

    let (hw_out, stats) = decide_nra_batch_with_filter(&backend, &formulas, grid_cells, 1).unwrap();
    assert_eq!(hw_out, exact_ref, "CUDA hardware filter-then-fallback mismatch vs nra_decide_1");
    assert_eq!(stats.target, ExecutionTarget::CudaHardware);
    assert_eq!(stats.total_formulas, formulas.len());
    assert_eq!(
        stats.definite_true_count + stats.definite_false_count + stats.unknown_fallback_count,
        stats.total_formulas
    );
    assert!(stats.definite_true_count > 0, "expected non-trivial GPU definite_true pruning");
    assert!(stats.definite_false_count > 0, "expected non-trivial GPU definite_false pruning");
    assert!(stats.unknown_fallback_count > 0, "expected tangency/overflow unknown fallback");
    let pt = stats
        .phase_timings
        .expect("decide_nra_batch_with_filter must preserve CUDA hardware phase timings");
    assert!(pt.h2d_ms.is_finite() && pt.h2d_ms >= 0.0);
    assert!(pt.kernel_ms.is_finite() && pt.kernel_ms >= 0.0);
    assert!(pt.d2h_ms.is_finite() && pt.d2h_ms >= 0.0);

    let (ov_out, ov_stats) =
        decide_nra_batch_with_filter(&backend, &[too_large], grid_cells, 1).unwrap();
    assert_eq!(ov_out, [false]);
    assert_eq!(
        ov_stats.target,
        ExecutionTarget::CpuFallback(CudaFallbackReason::ScaledValueOverflow)
    );
    assert_eq!(ov_stats.phase_timings, None);

    eprintln!(
        "[crv-cuda-ffi] NRA filter T4 parity: total={}, true={}, false={}, fallback={}, gpu_kernel_ms={:.3}",
        stats.total_formulas,
        stats.definite_true_count,
        stats.definite_false_count,
        stats.unknown_fallback_count,
        pt.kernel_ms
    );
}

#[test]
fn b1_b3_b4_large_k_helly_short_long_empty_and_concurrent_pool() {
    let hw_ok = cuda_hardware_available();
    let hw_bsearch = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
    let hw_merge = CudaHardwareBackend::new(GpuBoundsMode::MergePath);
    let sim_merge = CpuSimBackend::new(256, GpuBoundsMode::MergePath);

    // 1. B1: Helly edge cases: num_events == 0 && num_queries > 0, plus mixed short (<=256),
    //    long (>256), singleton (1), empty (0), and K > 65535 segments.
    let zero_ev_batch = MarshaledHellyBatch::try_new(
        vec![0, 0, 0],
        vec![],
        vec![],
        vec![
            HellyWindowQueryGpu::new(0, 0, 0, true),
            HellyWindowQueryGpu::new(1, 0, 0, false),
        ],
    )
    .unwrap();
    if hw_ok {
        let (out, pt) = hw_bsearch.launch_helly_queries_timed(&zero_ev_batch).unwrap();
        assert_eq!(out, vec![(true, false), (false, false)]);
        assert!(pt.is_some());
    } else {
        assert_eq!(
            hw_bsearch.launch_helly_queries_timed(&zero_ev_batch),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
    }

    let k_large = 66_000usize;
    let mut seg_offsets = Vec::with_capacity(k_large + 1);
    seg_offsets.push(0usize);
    let mut events = Vec::new();
    let mut queries = Vec::new();
    let mut rng = Lcg(0x9e37_79b9_7f4a_7c15);
    for s in 0..k_large {
        let len = match s {
            0 => 0,
            1 => 1,
            2 => 256,
            3 => 257,
            100 => 513,
            65_600 => 600,
            65_999 => 32,
            _ => 0,
        };
        let s0 = events.len();
        for i in 0..len {
            let v = ExactRat::from_i64(rng.gen_range(-3, 3));
            events.push(HellyEventInput {
                guard_ok: i % 47 != 0,
                lowers: if i % 2 == 0 {
                    vec![LowerBound::Finite {
                        val: v.clone_rat(),
                        strict: false,
                    }]
                } else {
                    vec![]
                },
                uppers: if i % 3 == 0 {
                    vec![UpperBound::Finite {
                        val: v.add(&ExactRat::from_i64(2)),
                        strict: i % 9 == 0,
                    }]
                } else {
                    vec![]
                },
                excluded: if i % 11 == 0 { vec![v] } else { vec![] },
            });
        }
        let s1 = events.len();
        seg_offsets.push(s1);
        if len > 0 || s == 0 {
            let lo = if len > 4 { s0 + 1 } else { s0 };
            let stop = if len > 8 { s1 - 1 } else { s1 };
            queries.push(HellyWindowQuery {
                seg_id: s,
                lo_idx: lo,
                stop_idx: stop,
                query_guard_ok: s != 65_999,
            });
        }
    }
    let exact_helly = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
    let disp_helly = AdaptiveDispatcher::new(hw_bsearch, 1);
    let (got_helly, st_helly) = disp_helly
        .eval_helly_windows(&seg_offsets, &events, &queries)
        .unwrap();
    assert_eq!(got_helly, exact_helly);
    if hw_ok {
        assert_eq!(st_helly.target, ExecutionTarget::CudaHardware);
    } else {
        assert_eq!(
            st_helly.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
    }

    // 2. B3: Fused MergePath across K > 65535 segments (Since & Until).
    let mut ts_lo = Vec::new();
    let mut ts_hi = Vec::new();
    let mut flags = Vec::new();
    let mut mp_seg_off = Vec::with_capacity(k_large + 1);
    let mut mp_seg_ids = Vec::new();
    let mut mp_orig = Vec::new();
    mp_seg_off.push(0u32);
    let mut orig_acc = 0u32;
    for s in 0..k_large {
        let len = match s {
            1 => 1,
            2 => 257,
            65_700 => 300,
            65_998 => 129,
            _ => 0,
        };
        for i in 0..len {
            let g = I128Gpu::from_i128((i / 2) as i128 * 10);
            ts_lo.push(g.lo);
            ts_hi.push(g.hi);
            flags.push(if i % 3 == 0 {
                FLAG_THETA | FLAG_ETA
            } else {
                FLAG_THETA
            });
            mp_seg_ids.push(s as u32);
            mp_orig.push(orig_acc);
            orig_acc += 1;
        }
        mp_seg_off.push(orig_acc);
    }
    let mp_batch = CsrTraceBatch::try_new(
        ts_lo,
        ts_hi,
        flags,
        mp_seg_off,
        mp_seg_ids,
        mp_orig,
        orig_acc as usize,
    )
    .unwrap();
    let iv_mp = IntervalGpu::try_new(U128Gpu::ZERO, Some(U128Gpu::from_u128(30)), false, false).unwrap();
    if hw_ok {
        assert_eq!(
            hw_merge.launch_segmented_since(&mp_batch, iv_mp).unwrap(),
            sim_merge.launch_segmented_since(&mp_batch, iv_mp).unwrap()
        );
        assert_eq!(
            hw_merge.launch_segmented_until(&mp_batch, iv_mp).unwrap(),
            sim_merge.launch_segmented_until(&mp_batch, iv_mp).unwrap()
        );
    } else {
        assert_eq!(
            hw_merge.launch_segmented_since(&mp_batch, iv_mp),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            hw_merge.launch_segmented_until(&mp_batch, iv_mp),
            Err(CudaFallbackReason::HardwareUnavailable)
        );
    }

    // 3. B4: Concurrent multi-threaded dispatch + workspace pool clear.
    let iv_cpu = Interval::closed(ExactRat::zero(), ExactRat::from_i64(2));
    let ts_small = vec![ExactRat::zero(), ExactRat::from_i64(1), ExactRat::from_i64(2)];
    let th_small = vec![true, true, true];
    let et_small = vec![true, false, true];
    let cpu_expected =
        parallel_since_with_mode(&ts_small, &th_small, &et_small, &iv_cpu, ScanMode::MergeRank);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                let disp = AdaptiveDispatcher::new(hw_bsearch, 1);
                let (out, _) = disp
                    .eval_single_temporal(&ts_small, &th_small, &et_small, &iv_cpu, false)
                    .unwrap();
                assert_eq!(out, cpu_expected);
            });
        }
    });
    clear_cuda_workspace_pool();
}
