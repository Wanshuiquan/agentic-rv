//! Backend abstraction (`GpuTemporalBackend`), tiled multi-block host kernel simulator
//! (`CpuSimBackend`) implementing binary-search & shift-free MergePath + 3-pass segmented scan +
//! multi-window Helly evaluation, and validated fallback dispatcher (`AdaptiveDispatcher`).

use crv_core::interval::Interval;
use crv_core::num::ExactRat;
use crv_parallel::{
    PartitionedTrace, ScanMode, parallel_partitioned_temporal, parallel_since_with_mode,
    parallel_until_with_mode,
};

use crate::helly::{
    HellyEventInput, HellyWindowQuery, MarshaledHellyBatch, eval_helly_queries_exact_unchecked,
    marshal_helly_batch, validate_helly_inputs,
};
use crate::marshal::{
    MarshalError, marshal_partitioned_trace_from_flat, marshal_single_trace_validated,
    validate_partitioned_trace_inputs, validate_partitioned_trace_inputs_flat,
    validate_single_trace_inputs,
};
use crate::types::{
    CsrTraceBatch, CudaFallbackReason, CudaInputError, ExcludedEntryGpu, HellyBoundGpu,
    HellyMonoidGpu, I128Gpu, IntervalGpu, u128_diff_nonneg,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GpuBoundsMode {
    BinarySearch,
    MergePath,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecutionTarget {
    CpuSim,
    CudaHardware,
    CpuFallback(CudaFallbackReason),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CudaPhaseTimings {
    pub h2d_ms: f64,
    pub kernel_ms: f64,
    pub d2h_ms: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DispatchStats {
    pub target: ExecutionTarget,
    pub trace_len: usize,
    pub num_segments: Option<usize>,
    pub phase_timings: Option<CudaPhaseTimings>,
}

/// Intermediate per-stage arrays for cross-verifying `.cu` kernels against `CpuSimBackend`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StageBuffers {
    pub lo_bounds: Vec<u32>,
    pub stop_bounds: Vec<u32>,
    pub scan_bad: Vec<u32>,
    pub scan_good: Vec<u32>,
    pub verdicts: Vec<bool>,
}

/// Abstract GPU kernel executor implemented by `CpuSimBackend` (and future out-of-crate CUDA drivers).
pub trait GpuTemporalBackend {
    fn backend_name(&self) -> &'static str;
    fn execution_target(&self) -> ExecutionTarget;
    fn is_hardware_available(&self) -> bool;

    fn launch_segmented_since(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason>;

    fn launch_segmented_until(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason>;

    fn launch_helly_queries(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<Vec<(bool, bool)>, CudaFallbackReason>;

    fn launch_segmented_since_timed(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        self.launch_segmented_since(batch, interval)
            .map(|v| (v, None))
    }

    fn launch_segmented_until_timed(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        self.launch_segmented_until(batch, interval)
            .map(|v| (v, None))
    }

    fn launch_helly_queries_timed(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        self.launch_helly_queries(batch).map(|v| (v, None))
    }
}

/// Tiled multi-block host simulator matching `cuda/crv_kernels.cu` across arbitrary block sizes.
#[derive(Debug, Clone, Copy)]
pub struct CpuSimBackend {
    pub block_dim: u32,
    pub bounds_mode: GpuBoundsMode,
}

impl Default for CpuSimBackend {
    fn default() -> Self {
        Self {
            block_dim: 256,
            bounds_mode: GpuBoundsMode::BinarySearch,
        }
    }
}

#[inline]
fn since_lo_before(a_ts: I128Gpu, b_ts: I128Gpu, iv: IntervalGpu) -> bool {
    a_ts <= b_ts && !iv.upper_ok(u128_diff_nonneg(b_ts, a_ts))
}

#[inline]
fn since_stop_before(a_ts: I128Gpu, b_ts: I128Gpu, iv: IntervalGpu) -> bool {
    a_ts <= b_ts && iv.lower_ok(u128_diff_nonneg(b_ts, a_ts))
}

#[inline]
fn until_lo_before(a_ts: I128Gpu, b_ts: I128Gpu, iv: IntervalGpu) -> bool {
    a_ts < b_ts || !iv.lower_ok(u128_diff_nonneg(a_ts, b_ts))
}

#[inline]
fn until_stop_before(a_ts: I128Gpu, b_ts: I128Gpu, iv: IntervalGpu) -> bool {
    a_ts < b_ts || iv.upper_ok(u128_diff_nonneg(a_ts, b_ts))
}

#[derive(Clone, Copy)]
enum MergeBoundKind {
    SinceLo,
    SinceStop,
    UntilLo,
    UntilStop,
}

impl MergeBoundKind {
    #[inline]
    fn pred(self, a_ts: I128Gpu, b_ts: I128Gpu, iv: IntervalGpu) -> bool {
        match self {
            MergeBoundKind::SinceLo => since_lo_before(a_ts, b_ts, iv),
            MergeBoundKind::SinceStop => since_stop_before(a_ts, b_ts, iv),
            MergeBoundKind::UntilLo => until_lo_before(a_ts, b_ts, iv),
            MergeBoundKind::UntilStop => until_stop_before(a_ts, b_ts, iv),
        }
    }
}

/// Segmented Odeh-Green-Birk diagonal MergePath without shifting `T ± bound`.
fn compute_segment_ranks_merge_path(
    batch: &CsrTraceBatch,
    seg_start: usize,
    seg_end: usize,
    iv: IntervalGpu,
    kind: MergeBoundKind,
    block_dim: usize,
) -> Vec<usize> {
    let m = seg_end - seg_start;
    let mut ranks = vec![0usize; m];
    if m == 0 {
        return ranks;
    }

    let tile = block_dim.max(1);
    let total_diag = 2 * m;
    let num_tiles = total_diag.div_ceil(tile);

    let diag_cut = |d: usize| -> (usize, usize) {
        let a_min = d.saturating_sub(m);
        let a_max = d.min(m);
        let mut low = a_min;
        let mut high = a_max;
        while low <= high {
            let a = low + (high - low) / 2;
            let b = d - a;
            if a < m && b > 0 && kind.pred(batch.timestamp_at(seg_start + a), batch.timestamp_at(seg_start + b - 1), iv) {
                low = a + 1;
            } else if a > 0 && b < m && !kind.pred(batch.timestamp_at(seg_start + a - 1), batch.timestamp_at(seg_start + b), iv) {
                high = a - 1;
            } else {
                return (a, b);
            }
        }
        (low, d - low)
    };

    for t in 0..num_tiles {
        let d0 = t * tile;
        let d1 = ((t + 1) * tile).min(total_diag);
        let (a0, b0) = diag_cut(d0);
        let (a1, b1) = diag_cut(d1);
        let mut a = a0;
        let mut b = b0;
        while a < a1 && b < b1 {
            if kind.pred(
                batch.timestamp_at(seg_start + a),
                batch.timestamp_at(seg_start + b),
                iv,
            ) {
                a += 1;
            } else {
                ranks[b] = a;
                b += 1;
            }
        }
        while b < b1 {
            ranks[b] = a;
            b += 1;
        }
    }
    ranks
}

#[inline]
fn bsearch_first<F: Fn(usize) -> bool>(mut l: usize, mut r: usize, pred: F) -> usize {
    while l < r {
        let mid = l + (r - l) / 2;
        if pred(mid) {
            r = mid;
        } else {
            l = mid + 1;
        }
    }
    l
}

fn scatter_stage_buffers(
    batch: &CsrTraceBatch,
    lo_bounds: Vec<u32>,
    stop_bounds: Vec<u32>,
    scan_bad: Vec<u32>,
    scan_good: Vec<u32>,
    seg_verdicts: &[bool],
) -> StageBuffers {
    let mut verdicts = vec![false; batch.orig_len()];
    for (i, &v) in seg_verdicts.iter().enumerate() {
        verdicts[batch.orig_indices()[i] as usize] = v;
    }
    StageBuffers {
        lo_bounds,
        stop_bounds,
        scan_bad,
        scan_good,
        verdicts,
    }
}

impl CpuSimBackend {
    pub fn new(block_dim: u32, bounds_mode: GpuBoundsMode) -> Self {
        Self {
            block_dim: block_dim.max(1),
            bounds_mode,
        }
    }

    fn compute_temporal_bounds(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
        is_until: bool,
    ) -> (Vec<u32>, Vec<u32>) {
        let n = batch.len();
        let mut lo_bounds = vec![0u32; n];
        let mut stop_bounds = vec![0u32; n];
        let bdim = self.block_dim as usize;

        for seg_id in 0..batch.num_segments() {
            let seg_start = batch.seg_offsets()[seg_id] as usize;
            let seg_end = batch.seg_offsets()[seg_id + 1] as usize;
            let len = seg_end - seg_start;
            if len == 0 {
                continue;
            }

            match self.bounds_mode {
                GpuBoundsMode::BinarySearch => {
                    for local_i in 0..len {
                        let ti = batch.timestamp_at(seg_start + local_i);
                        let (init_l, init_r) = if is_until {
                            (local_i, len)
                        } else {
                            (0, local_i + 1)
                        };
                        let delta_at = |mid: usize| {
                            let tj = batch.timestamp_at(seg_start + mid);
                            if is_until {
                                u128_diff_nonneg(tj, ti)
                            } else {
                                u128_diff_nonneg(ti, tj)
                            }
                        };
                        let (lo, stop) = if is_until {
                            (
                                bsearch_first(init_l, init_r, |m| interval.lower_ok(delta_at(m))),
                                bsearch_first(init_l, init_r, |m| !interval.upper_ok(delta_at(m))),
                            )
                        } else {
                            (
                                bsearch_first(init_l, init_r, |m| interval.upper_ok(delta_at(m))),
                                bsearch_first(init_l, init_r, |m| !interval.lower_ok(delta_at(m))),
                            )
                        };
                        lo_bounds[seg_start + local_i] = (seg_start + lo) as u32;
                        stop_bounds[seg_start + local_i] = (seg_start + stop) as u32;
                    }
                }
                GpuBoundsMode::MergePath => {
                    let (lo_ranks, stop_ranks) = if is_until {
                        let lo = compute_segment_ranks_merge_path(
                            batch,
                            seg_start,
                            seg_end,
                            interval,
                            MergeBoundKind::UntilLo,
                            bdim,
                        );
                        let stop = if interval.has_right == 0 {
                            vec![len; len]
                        } else {
                            compute_segment_ranks_merge_path(
                                batch,
                                seg_start,
                                seg_end,
                                interval,
                                MergeBoundKind::UntilStop,
                                bdim,
                            )
                        };
                        (lo, stop)
                    } else {
                        let lo = if interval.has_right == 0 {
                            vec![0usize; len]
                        } else {
                            compute_segment_ranks_merge_path(
                                batch,
                                seg_start,
                                seg_end,
                                interval,
                                MergeBoundKind::SinceLo,
                                bdim,
                            )
                        };
                        let stop = compute_segment_ranks_merge_path(
                            batch,
                            seg_start,
                            seg_end,
                            interval,
                            MergeBoundKind::SinceStop,
                            bdim,
                        );
                        (lo, stop)
                    };
                    for local_i in 0..len {
                        let (lo_r, stop_r) = if is_until {
                            (lo_ranks[local_i].max(local_i), stop_ranks[local_i].max(local_i))
                        } else {
                            (
                                lo_ranks[local_i].min(local_i + 1),
                                stop_ranks[local_i].min(local_i + 1),
                            )
                        };
                        lo_bounds[seg_start + local_i] = (seg_start + lo_r) as u32;
                        stop_bounds[seg_start + local_i] = (seg_start + stop_r) as u32;
                    }
                }
            }
        }
        (lo_bounds, stop_bounds)
    }

    /// 3-pass tiled segmented inclusive prefix-max scan for `Since` (Kernel 2A model).
    fn tiled_segmented_prefix_max(&self, batch: &CsrTraceBatch) -> (Vec<u32>, Vec<u32>) {
        let n = batch.len();
        let mut scan_bad = vec![0u32; n];
        let mut scan_good = vec![0u32; n];
        if n == 0 {
            return (scan_bad, scan_good);
        }

        let bdim = self.block_dim.max(1) as usize;
        let num_blocks = n.div_ceil(bdim);
        let seg_ids = batch.seg_ids();

        // Pass 1: intra-block segmented prefix-max.
        let mut spine: Vec<(u32, u32, u32, u32)> = Vec::with_capacity(num_blocks);
        for blk in 0..num_blocks {
            let start = blk * bdim;
            let end = (start + bdim).min(n);
            let first_seg = seg_ids[start];
            let last_seg = seg_ids[end - 1];
            let mut acc_bad = 0u32;
            let mut acc_good = 0u32;
            for t in start..end {
                if t == start || seg_ids[t] != seg_ids[t - 1] {
                    acc_bad = 0;
                    acc_good = 0;
                }
                if !batch.theta_at(t) {
                    acc_bad = acc_bad.max((t + 1) as u32);
                }
                if batch.eta_at(t) {
                    acc_good = acc_good.max((t + 1) as u32);
                }
                scan_bad[t] = acc_bad;
                scan_good[t] = acc_good;
            }
            spine.push((first_seg, last_seg, acc_bad, acc_good));
        }

        // Pass 2: block-spine prefix carry propagation.
        let mut carries = vec![(0u32, 0u32); num_blocks];
        let mut run_seg = u32::MAX;
        let mut run_bad = 0u32;
        let mut run_good = 0u32;
        for blk in 0..num_blocks {
            let (first_seg, last_seg, last_bad, last_good) = spine[blk];
            if blk > 0 && first_seg == run_seg {
                carries[blk] = (run_bad, run_good);
            }
            if first_seg == last_seg {
                if blk > 0 && first_seg == run_seg {
                    run_bad = run_bad.max(last_bad);
                    run_good = run_good.max(last_good);
                } else {
                    run_seg = last_seg;
                    run_bad = last_bad;
                    run_good = last_good;
                }
            } else {
                run_seg = last_seg;
                run_bad = last_bad;
                run_good = last_good;
            }
        }

        // Pass 3: add block carries into elements matching block's entry segment.
        for blk in 0..num_blocks {
            let (carry_bad, carry_good) = carries[blk];
            if carry_bad == 0 && carry_good == 0 {
                continue;
            }
            let start = blk * bdim;
            let end = (start + bdim).min(n);
            let first_seg = spine[blk].0;
            for t in start..end {
                if seg_ids[t] != first_seg {
                    break;
                }
                scan_bad[t] = scan_bad[t].max(carry_bad);
                scan_good[t] = scan_good[t].max(carry_good);
            }
        }

        (scan_bad, scan_good)
    }

    /// 3-pass tiled segmented inclusive suffix-min scan for forward `Until` (Kernel 2B model).
    fn tiled_segmented_suffix_min(&self, batch: &CsrTraceBatch) -> (Vec<u32>, Vec<u32>) {
        let n = batch.len();
        let mut scan_bad = vec![0u32; n];
        let mut scan_good = vec![0u32; n];
        if n == 0 {
            return (scan_bad, scan_good);
        }

        let bdim = self.block_dim.max(1) as usize;
        let num_blocks = n.div_ceil(bdim);
        let seg_ids = batch.seg_ids();
        let seg_offsets = batch.seg_offsets();

        // Pass 1: intra-block backward segmented suffix-min.
        let mut spine: Vec<(u32, u32, u32, u32)> = vec![(0, 0, u32::MAX, u32::MAX); num_blocks];
        for blk in 0..num_blocks {
            let start = blk * bdim;
            let end = (start + bdim).min(n);
            let first_seg = seg_ids[start];
            let last_seg = seg_ids[end - 1];
            let mut acc_bad = u32::MAX;
            let mut acc_good = u32::MAX;
            for t in (start..end).rev() {
                if t + 1 == end || seg_ids[t] != seg_ids[t + 1] {
                    let s_end = seg_offsets[seg_ids[t] as usize + 1];
                    acc_bad = s_end;
                    acc_good = s_end;
                }
                if !batch.theta_at(t) {
                    acc_bad = acc_bad.min(t as u32);
                }
                if batch.eta_at(t) {
                    acc_good = acc_good.min(t as u32);
                }
                scan_bad[t] = acc_bad;
                scan_good[t] = acc_good;
            }
            spine[blk] = (first_seg, last_seg, acc_bad, acc_good);
        }

        // Pass 2: backward block-spine suffix carry propagation.
        let mut carries = vec![(u32::MAX, u32::MAX); num_blocks];
        let mut run_seg = u32::MAX;
        let mut run_bad = u32::MAX;
        let mut run_good = u32::MAX;
        for blk in (0..num_blocks).rev() {
            let (first_seg, last_seg, first_bad, first_good) = spine[blk];
            if blk + 1 < num_blocks && last_seg == run_seg {
                carries[blk] = (run_bad, run_good);
            }
            if first_seg == last_seg {
                if blk + 1 < num_blocks && last_seg == run_seg {
                    run_bad = run_bad.min(first_bad);
                    run_good = run_good.min(first_good);
                } else {
                    run_seg = first_seg;
                    run_bad = first_bad;
                    run_good = first_good;
                }
            } else {
                run_seg = first_seg;
                run_bad = first_bad;
                run_good = first_good;
            }
        }

        // Pass 3: propagate suffix carry leftward within trailing segment of each block.
        for blk in 0..num_blocks {
            let (carry_bad, carry_good) = carries[blk];
            if carry_bad == u32::MAX && carry_good == u32::MAX {
                continue;
            }
            let start = blk * bdim;
            let end = (start + bdim).min(n);
            let last_seg = spine[blk].1;
            for t in (start..end).rev() {
                if seg_ids[t] != last_seg {
                    break;
                }
                scan_bad[t] = scan_bad[t].min(carry_bad);
                scan_good[t] = scan_good[t].min(carry_good);
            }
        }

        (scan_bad, scan_good)
    }

    pub fn run_since_stages(&self, batch: &CsrTraceBatch, interval: IntervalGpu) -> StageBuffers {
        let n = batch.len();
        let (lo_bounds, stop_bounds) = self.compute_temporal_bounds(batch, interval, false);
        let (scan_bad, scan_good) = self.tiled_segmented_prefix_max(batch);
        let mut seg_verdicts = vec![false; n];
        let seg_offsets = batch.seg_offsets();
        let seg_ids = batch.seg_ids();
        for t in 0..n {
            let s_start = seg_offsets[seg_ids[t] as usize];
            let lo = lo_bounds[t];
            let stop = stop_bounds[t];
            if s_start <= lo && lo < stop && stop <= (t as u32) + 1 {
                let a = scan_good[(stop - 1) as usize];
                seg_verdicts[t] = lo < a && scan_bad[t] <= a;
            }
        }
        scatter_stage_buffers(
            batch,
            lo_bounds,
            stop_bounds,
            scan_bad,
            scan_good,
            &seg_verdicts,
        )
    }

    pub fn run_until_stages(&self, batch: &CsrTraceBatch, interval: IntervalGpu) -> StageBuffers {
        let n = batch.len();
        let (lo_bounds, stop_bounds) = self.compute_temporal_bounds(batch, interval, true);
        let (scan_bad, scan_good) = self.tiled_segmented_suffix_min(batch);
        let mut seg_verdicts = vec![false; n];
        let seg_offsets = batch.seg_offsets();
        let seg_ids = batch.seg_ids();
        for t in 0..n {
            let s_end = seg_offsets[seg_ids[t] as usize + 1];
            let lo = lo_bounds[t];
            let stop = stop_bounds[t];
            if (t as u32) <= lo && lo < stop && stop <= s_end {
                let g = scan_good[lo as usize];
                seg_verdicts[t] = g < stop && g <= scan_bad[t];
            }
        }
        scatter_stage_buffers(
            batch,
            lo_bounds,
            stop_bounds,
            scan_bad,
            scan_good,
            &seg_verdicts,
        )
    }
}

fn build_segment_trees(
    seg_offsets: &[u32],
    monoids: &[HellyMonoidGpu],
) -> (Vec<usize>, Vec<HellyMonoidGpu>) {
    let num_segs = seg_offsets.len().saturating_sub(1);
    let mut tree_offsets = Vec::with_capacity(num_segs + 1);
    tree_offsets.push(0);
    let mut total_nodes = 0usize;
    for s in 0..num_segs {
        let len = (seg_offsets[s + 1] - seg_offsets[s]) as usize;
        total_nodes += 2 * len;
        tree_offsets.push(total_nodes);
    }
    let mut nodes = vec![HellyMonoidGpu::identity(); total_nodes];
    for s in 0..num_segs {
        let seg_start = seg_offsets[s] as usize;
        let len = (seg_offsets[s + 1] - seg_offsets[s]) as usize;
        if len == 0 {
            continue;
        }
        let base = tree_offsets[s];
        for i in 0..len {
            nodes[base + len + i] = monoids[seg_start + i];
        }
        for i in (1..len).rev() {
            nodes[base + i] = nodes[base + 2 * i].combine(nodes[base + 2 * i + 1]);
        }
    }
    (tree_offsets, nodes)
}

fn query_segment_tree(
    tree_slice: &[HellyMonoidGpu],
    seg_len: usize,
    mut l: usize,
    mut r: usize,
) -> HellyMonoidGpu {
    if l >= r || seg_len == 0 {
        return HellyMonoidGpu::identity();
    }
    l += seg_len;
    r += seg_len;
    let mut acc_l = HellyMonoidGpu::identity();
    let mut acc_r = HellyMonoidGpu::identity();
    while l < r {
        if (l & 1) != 0 {
            acc_l = acc_l.combine(tree_slice[l]);
            l += 1;
        }
        if (r & 1) != 0 {
            r -= 1;
            acc_r = tree_slice[r].combine(acc_r);
        }
        l >>= 1;
        r >>= 1;
    }
    acc_l.combine(acc_r)
}

#[inline]
fn eval_monoid_with_sorted_excl(
    agg: HellyMonoidGpu,
    seg_id: u32,
    lo_idx: u32,
    stop_idx: u32,
    excluded_sorted: &[ExcludedEntryGpu],
) -> (bool, bool) {
    if !agg.is_guard_ok() {
        return (false, false);
    }
    let lo = agg.lo();
    let hi = agg.hi();
    if !lo.is_present() || !hi.is_present() {
        return (true, false);
    }
    match lo.val().cmp(&hi.val()) {
        std::cmp::Ordering::Less => (true, false),
        std::cmp::Ordering::Greater => (false, false),
        std::cmp::Ordering::Equal => {
            if lo.is_strict() || hi.is_strict() {
                (false, false)
            } else {
                let target = ExcludedEntryGpu::new(lo.val(), seg_id, lo_idx);
                let pos = excluded_sorted.partition_point(|e| e < &target);
                let hit = excluded_sorted.get(pos).is_some_and(|e| {
                    e.seg_id() == seg_id && e.val() == lo.val() && e.event_idx() < stop_idx
                });
                (!hit, true)
            }
        }
    }
}

impl GpuTemporalBackend for CpuSimBackend {
    fn backend_name(&self) -> &'static str {
        "cpu-sim-cuda-model"
    }

    fn execution_target(&self) -> ExecutionTarget {
        ExecutionTarget::CpuSim
    }

    fn is_hardware_available(&self) -> bool {
        true
    }

    fn launch_segmented_since(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        Ok(self.run_since_stages(batch, interval).verdicts)
    }

    fn launch_segmented_until(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        Ok(self.run_until_stages(batch, interval).verdicts)
    }

    fn launch_helly_queries(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
        let seg_offsets = batch.seg_offsets();
        let queries = batch.queries();
        let (tree_offsets, nodes) = build_segment_trees(seg_offsets, batch.event_monoids());
        let mut out = Vec::with_capacity(queries.len());
        for q in queries {
            let seg = q.seg_id() as usize;
            let seg_start = seg_offsets[seg] as usize;
            let seg_len = (seg_offsets[seg + 1] - seg_offsets[seg]) as usize;
            let base = tree_offsets[seg];
            let tree_slice = &nodes[base..tree_offsets[seg + 1]];
            let local_l = (q.lo_idx() as usize) - seg_start;
            let local_r = (q.stop_idx() as usize) - seg_start;
            let range_agg = query_segment_tree(tree_slice, seg_len, local_l, local_r);
            let combined = range_agg.combine(HellyMonoidGpu::new(
                q.is_query_guard_ok(),
                HellyBoundGpu::NONE,
                HellyBoundGpu::NONE,
            ));
            out.push(eval_monoid_with_sorted_excl(
                combined,
                q.seg_id(),
                q.lo_idx(),
                q.stop_idx(),
                batch.excluded_sorted(),
            ));
        }
        Ok(out)
    }
}

trait ProfileBreakdownBuilder {
    fn from_phases(
        marshal_ns: u128,
        ffi_ns: u128,
        unpack_ns: u128,
        total_ns: u128,
        stats: DispatchStats,
    ) -> Self;
}

fn build_profile_breakdown<P: ProfileBreakdownBuilder>(
    t0: std::time::Instant,
    t1: std::time::Instant,
    t2: std::time::Instant,
    t3: std::time::Instant,
    stats: DispatchStats,
) -> P {
    let marshal_ns = t1.saturating_duration_since(t0).as_nanos();
    let ffi_ns = t2.saturating_duration_since(t1).as_nanos();
    let unpack_ns = t3.saturating_duration_since(t2).as_nanos();
    let total_ns = marshal_ns
        .saturating_add(ffi_ns)
        .saturating_add(unpack_ns);
    P::from_phases(marshal_ns, ffi_ns, unpack_ns, total_ns, stats)
}

/// Validated adaptive dispatcher returning `Err(CudaInputError)` on malformed inputs
/// and falling back deterministically to `crv-parallel` only on representable/resource limits.
/// Calibrated per-operator minimum batch/event thresholds for GPU offloading.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DispatcherThresholds {
    pub csr_min_events: usize,
    pub helly_min_events: usize,
    pub nra_min_batch: usize,
}

impl DispatcherThresholds {
    pub const DEFAULT_CSR_MIN_EVENTS: usize = 5_000;
    pub const DEFAULT_HELLY_MIN_EVENTS: usize = 10_000;
    pub const DEFAULT_NRA_MIN_BATCH: usize = 512;

    pub const fn calibrated() -> Self {
        Self {
            csr_min_events: Self::DEFAULT_CSR_MIN_EVENTS,
            helly_min_events: Self::DEFAULT_HELLY_MIN_EVENTS,
            nra_min_batch: Self::DEFAULT_NRA_MIN_BATCH,
        }
    }

    pub const fn uniform(min_batch: usize) -> Self {
        Self {
            csr_min_events: min_batch,
            helly_min_events: min_batch,
            nra_min_batch: min_batch,
        }
    }
}

impl Default for DispatcherThresholds {
    fn default() -> Self {
        Self::calibrated()
    }
}

#[derive(Debug, Clone)]
pub struct AdaptiveDispatcher<B: GpuTemporalBackend> {
    pub backend: B,
    pub min_batch_threshold: usize,
    pub thresholds: DispatcherThresholds,
}

impl<B: GpuTemporalBackend> AdaptiveDispatcher<B> {
    pub fn new(backend: B, min_batch_threshold: usize) -> Self {
        Self {
            backend,
            min_batch_threshold,
            thresholds: DispatcherThresholds::uniform(min_batch_threshold),
        }
    }

    pub fn with_calibrated_defaults(backend: B) -> Self {
        let thresholds = DispatcherThresholds::calibrated();
        Self {
            backend,
            min_batch_threshold: thresholds.csr_min_events,
            thresholds,
        }
    }

    pub fn with_thresholds(backend: B, thresholds: DispatcherThresholds) -> Self {
        Self {
            backend,
            min_batch_threshold: thresholds.csr_min_events,
            thresholds,
        }
    }

    fn run_cpu_single_scan(
        ts: &[ExactRat],
        theta: &[bool],
        eta: &[bool],
        interval: &Interval,
        is_until: bool,
    ) -> Vec<bool> {
        if is_until {
            parallel_until_with_mode(ts, theta, eta, interval, ScanMode::MergeRank)
        } else {
            parallel_since_with_mode(ts, theta, eta, interval, ScanMode::MergeRank)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn dispatch_profiled<Out: Default, Batch, P: ProfileBreakdownBuilder>(
        &self,
        t0: std::time::Instant,
        trace_len: usize,
        batch_len: usize,
        work_len: usize,
        min_threshold: usize,
        empty_num_segments: usize,
        fallback_num_segments: Option<usize>,
        marshal_fn: impl FnOnce() -> Result<(Batch, usize), MarshalError>,
        launch_fn: impl FnOnce(&Batch) -> Result<(Out, Option<CudaPhaseTimings>), CudaFallbackReason>,
        out_len_fn: impl FnOnce(&Out) -> usize,
        out_len_err: &'static str,
        fallback_fn: impl FnOnce() -> Out,
    ) -> Result<(Out, P), CudaInputError> {
        let finish_fallback = |t1: std::time::Instant, reason: CudaFallbackReason| {
            let out = fallback_fn();
            let t2 = std::time::Instant::now();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(reason),
                trace_len,
                num_segments: fallback_num_segments,
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            Ok((out, build_profile_breakdown(t0, t1, t2, t3, stats)))
        };

        if !self.backend.is_hardware_available() {
            return finish_fallback(
                std::time::Instant::now(),
                CudaFallbackReason::HardwareUnavailable,
            );
        }
        if batch_len == 0 {
            let t1 = std::time::Instant::now();
            let stats = DispatchStats {
                target: self.backend.execution_target(),
                trace_len,
                num_segments: Some(empty_num_segments),
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                Out::default(),
                build_profile_breakdown(t0, t1, t1, t3, stats),
            ));
        }
        if work_len < min_threshold {
            return finish_fallback(
                std::time::Instant::now(),
                CudaFallbackReason::BelowGpuThreshold,
            );
        }

        match marshal_fn() {
            Ok((batch, num_segments)) => {
                let t1 = std::time::Instant::now();
                match launch_fn(&batch) {
                    Ok((out, timings)) => {
                        let t2 = std::time::Instant::now();
                        if out_len_fn(&out) != batch_len {
                            return Err(CudaInputError::InvalidBackendOutput(out_len_err));
                        }
                        let target = self.backend.execution_target();
                        let phase_timings =
                            timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                        let stats = DispatchStats {
                            target,
                            trace_len,
                            num_segments: Some(num_segments),
                            phase_timings,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((out, build_profile_breakdown(t0, t1, t2, t3, stats)))
                    }
                    Err(reason) => finish_fallback(t1, reason),
                }
            }
            Err(MarshalError::Input(err)) => Err(err),
            Err(MarshalError::Fallback(reason)) => {
                finish_fallback(std::time::Instant::now(), reason)
            }
        }
    }

    pub fn eval_single_temporal(
        &self,
        ts: &[ExactRat],
        theta: &[bool],
        eta: &[bool],
        interval: &Interval,
        is_until: bool,
    ) -> Result<(Vec<bool>, DispatchStats), CudaInputError> {
        self.eval_single_temporal_profiled(ts, theta, eta, interval, is_until)
            .map(|(verdicts, b)| (verdicts, b.stats))
    }

    /// Profiles a single end-to-end unpartitioned temporal evaluation using monotonic
    /// `Instant` checkpoints `t0 -> t1 -> t2 -> t3` so `marshal_ns + ffi_ns + unpack_ns == total_ns`
    /// within the same invocation (both hardware/sim launch and fallback branches).
    pub fn eval_single_temporal_profiled(
        &self,
        ts: &[ExactRat],
        theta: &[bool],
        eta: &[bool],
        interval: &Interval,
        is_until: bool,
    ) -> Result<(Vec<bool>, SingleTraceProfileBreakdown), CudaInputError> {
        let t0 = std::time::Instant::now();
        validate_single_trace_inputs(ts, theta, eta, interval)?;
        let n = ts.len();
        self.dispatch_profiled(
            t0,
            n,
            n,
            n,
            self.thresholds.csr_min_events,
            0,
            None,
            || {
                let (batch, iv_gpu) = marshal_single_trace_validated(ts, theta, eta, interval)?;
                let segs = batch.num_segments();
                Ok(((batch, iv_gpu), segs))
            },
            |(batch, iv_gpu)| {
                if is_until {
                    self.backend.launch_segmented_until_timed(batch, *iv_gpu)
                } else {
                    self.backend.launch_segmented_since_timed(batch, *iv_gpu)
                }
            },
            Vec::len,
            "backend verdict length != orig_len",
            || Self::run_cpu_single_scan(ts, theta, eta, interval, is_until),
        )
    }

    pub fn eval_partitioned(
        &self,
        trace: &PartitionedTrace,
        interval: &Interval,
        is_until: bool,
    ) -> Result<(Vec<bool>, DispatchStats), CudaInputError> {
        self.eval_partitioned_profiled(trace, interval, is_until)
            .map(|(verdicts, b)| (verdicts, b.stats))
    }

    /// Profiles a single end-to-end key-partitioned CSR temporal evaluation using monotonic
    /// `Instant` checkpoints `t0 -> t1 -> t2 -> t3` so `marshal_ns + ffi_ns + unpack_ns == total_ns`
    /// within the same invocation (both hardware/sim launch and fallback branches).
    pub fn eval_partitioned_profiled(
        &self,
        trace: &PartitionedTrace,
        interval: &Interval,
        is_until: bool,
    ) -> Result<(Vec<bool>, PartitionedProfileBreakdown), CudaInputError> {
        let t0 = std::time::Instant::now();
        let n = trace.ts.len();
        // `validate_partitioned_trace_inputs_flat` asserts `n <= u32::MAX`, so check
        // `u32::try_from(n)` first while still preserving `[M-1]` input validation.
        let (flat, num_segments) = if u32::try_from(n).is_err() {
            let segments = validate_partitioned_trace_inputs(
                &trace.keys,
                &trace.ts,
                &trace.theta,
                &trace.eta,
                interval,
            )?;
            (None, segments.len())
        } else {
            let flat = validate_partitioned_trace_inputs_flat(
                &trace.keys,
                &trace.ts,
                &trace.theta,
                &trace.eta,
                interval,
            )?;
            let segs = flat.num_segments();
            (Some(flat), segs)
        };
        self.dispatch_profiled(
            t0,
            n,
            n,
            n,
            self.thresholds.csr_min_events,
            0,
            Some(num_segments),
            move || {
                let Some(flat) = flat else {
                    return Err(MarshalError::Fallback(CudaFallbackReason::IndexExceedsU32));
                };
                let (batch, iv_gpu) = marshal_partitioned_trace_from_flat(
                    flat,
                    &trace.ts,
                    &trace.theta,
                    &trace.eta,
                    interval,
                )?;
                let segs = batch.num_segments();
                Ok(((batch, iv_gpu), segs))
            },
            |(batch, iv_gpu)| {
                if is_until {
                    self.backend.launch_segmented_until_timed(batch, *iv_gpu)
                } else {
                    self.backend.launch_segmented_since_timed(batch, *iv_gpu)
                }
            },
            Vec::len,
            "backend verdict length != orig_len",
            || parallel_partitioned_temporal(trace, interval, is_until, ScanMode::MergeRank),
        )
    }

    fn eval_helly_windows_inner(
        &self,
        seg_offsets: &[usize],
        events: &[HellyEventInput],
        queries: &[HellyWindowQuery],
    ) -> Result<(Vec<(bool, bool)>, HellyProfileBreakdown), CudaInputError> {
        let t0 = std::time::Instant::now();
        validate_helly_inputs(seg_offsets, events, queries)?;
        let q_len = queries.len();
        let empty_segs = seg_offsets.len().saturating_sub(1);
        self.dispatch_profiled(
            t0,
            events.len(),
            q_len,
            events.len().max(q_len),
            self.thresholds.helly_min_events,
            empty_segs,
            None,
            || {
                let batch = marshal_helly_batch(seg_offsets, events, queries)?;
                let segs = batch.seg_offsets().len().saturating_sub(1);
                Ok((batch, segs))
            },
            |batch| self.backend.launch_helly_queries_timed(batch),
            Vec::len,
            "helly query output length mismatch",
            || eval_helly_queries_exact_unchecked(events, queries),
        )
    }

    pub fn eval_helly_windows(
        &self,
        seg_offsets: &[usize],
        events: &[HellyEventInput],
        queries: &[HellyWindowQuery],
    ) -> Result<(Vec<(bool, bool)>, DispatchStats), CudaInputError> {
        self.eval_helly_windows_inner(seg_offsets, events, queries)
            .map(|(out, b)| (out, b.stats))
    }

    /// Profiles a single end-to-end Helly window evaluation using monotonic `Instant`
    /// checkpoints `t0 -> t1 -> t2 -> t3` so `marshal_ns + ffi_ns + unpack_ns == total_ns`
    /// within the same invocation.
    pub fn eval_helly_windows_profiled(
        &self,
        seg_offsets: &[usize],
        events: &[HellyEventInput],
        queries: &[HellyWindowQuery],
    ) -> Result<(Vec<bool>, HellyProfileBreakdown), String> {
        self.eval_helly_windows_inner(seg_offsets, events, queries)
            .map(|(out, b)| (out.into_iter().map(|(sat, _)| sat).collect(), b))
            .map_err(|e| format!("{e:?}"))
    }
}

#[cfg(test)]
mod tests {
    use std::mem::{align_of, offset_of, size_of};

    use crv_core::interval::RightBound;
    use crv_core::num::ExactRat;
    use crv_core::rqc::{LowerBound, UpperBound};
    use num_bigint::BigInt;
    use num_rational::BigRational;

    use super::*;
    use crate::types::{HellyWindowQueryGpu, U128Gpu};

    #[test]
    fn abi_layout_offsets_match_c_header() {
        assert_eq!(size_of::<I128Gpu>(), 16);
        assert_eq!(align_of::<I128Gpu>(), 8);
        assert_eq!(offset_of!(I128Gpu, lo), 0);
        assert_eq!(offset_of!(I128Gpu, hi), 8);

        assert_eq!(size_of::<U128Gpu>(), 16);
        assert_eq!(align_of::<U128Gpu>(), 8);
        assert_eq!(offset_of!(U128Gpu, lo), 0);
        assert_eq!(offset_of!(U128Gpu, hi), 8);

        assert_eq!(size_of::<IntervalGpu>(), 40);
        assert_eq!(align_of::<IntervalGpu>(), 8);
        assert_eq!(offset_of!(IntervalGpu, left), 0);
        assert_eq!(offset_of!(IntervalGpu, right), 16);
        assert_eq!(offset_of!(IntervalGpu, has_right), 32);
        assert_eq!(offset_of!(IntervalGpu, left_open), 33);
        assert_eq!(offset_of!(IntervalGpu, right_open), 34);
        assert_eq!(offset_of!(IntervalGpu, _pad), 35);

        assert_eq!(size_of::<HellyBoundGpu>(), 24);
        assert_eq!(align_of::<HellyBoundGpu>(), 8);

        assert_eq!(size_of::<HellyMonoidGpu>(), 56);
        assert_eq!(align_of::<HellyMonoidGpu>(), 8);

        assert_eq!(size_of::<HellyWindowQueryGpu>(), 16);
        assert_eq!(align_of::<HellyWindowQueryGpu>(), 4);

        assert_eq!(size_of::<ExcludedEntryGpu>(), 24);
        assert_eq!(align_of::<ExcludedEntryGpu>(), 8);
    }

    #[test]
    fn canonical_monoid_algebra_and_extreme_diff() {
        let min = I128Gpu::from_i128(i128::MIN);
        let max = I128Gpu::from_i128(i128::MAX);
        assert!(min < max);
        assert_eq!(u128_diff_nonneg(max, min).to_u128(), u128::MAX);
        assert_eq!(u128_diff_nonneg(min, min).to_u128(), 0);
        assert_eq!(u128_diff_nonneg(max, max).to_u128(), 0);

        // Non-canonical flags are rejected cleanly.
        assert!(HellyBoundGpu::try_from_raw(I128Gpu::ZERO, 2, 0).is_err());
        assert!(HellyMonoidGpu::try_from_raw(2, HellyBoundGpu::NONE, HellyBoundGpu::NONE).is_err());

        let a = HellyMonoidGpu::new(
            true,
            HellyBoundGpu::finite(I128Gpu::from_i128(5), false),
            HellyBoundGpu::NONE,
        );
        let b = HellyMonoidGpu::new(
            true,
            HellyBoundGpu::finite(I128Gpu::from_i128(5), true),
            HellyBoundGpu::finite(I128Gpu::from_i128(9), false),
        );
        let c = HellyMonoidGpu::new(
            false,
            HellyBoundGpu::NONE,
            HellyBoundGpu::finite(I128Gpu::from_i128(5), true),
        );
        let id = HellyMonoidGpu::identity();

        assert_eq!(a.combine(id), a);
        assert_eq!(id.combine(a), a);
        assert_eq!(a.combine(b), b.combine(a));
        assert_eq!(a.combine(b).combine(c), a.combine(b.combine(c)));
    }

    #[test]
    fn dispatcher_input_validation_and_separate_overflow_telemetry() {
        let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));

        // Out-of-order input MUST fail with InputError even if below threshold=999.
        let disp_hi = AdaptiveDispatcher::new(CpuSimBackend::default(), 999);
        assert_eq!(
            disp_hi
                .eval_single_temporal(
                    &[ExactRat::from_i64(1), ExactRat::zero()],
                    &[true, true],
                    &[true, false],
                    &iv,
                    false
                )
                .unwrap_err(),
            CudaInputError::NonMonotoneTimestamp {
                segment: 0,
                index: 1
            }
        );

        // Empty trace returns empty cleanly and reports CpuSim + 0 segments.
        let (empty_v, empty_st) = disp.eval_single_temporal(&[], &[], &[], &iv, false).unwrap();
        assert!(empty_v.is_empty());
        assert_eq!(empty_st.target, ExecutionTarget::CpuSim);
        assert_eq!(empty_st.num_segments, Some(0));
        assert_eq!(empty_st.phase_timings, None);

        // Common denominator overflow vs scaled value overflow distinction ([M-3]).
        let lcm_ov_ts = vec![
            ExactRat::new(1, 1i128 << 65),
            ExactRat::new(1, (1i128 << 64) + 1),
        ];
        let (_v1, st1) = disp
            .eval_single_temporal(&lcm_ov_ts, &[true, true], &[true, false], &iv, false)
            .unwrap();
        assert_eq!(
            st1.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::CommonDenominatorOverflow)
        );
        assert_eq!(st1.num_segments, None);
        assert_eq!(st1.phase_timings, None);

        let val_ov_iv = Interval::closed(ExactRat::zero(), ExactRat::new(1, 2));
        let (_v2, st2) = disp
            .eval_single_temporal(&[ExactRat::from_i128(i128::MAX)], &[true], &[true], &val_ov_iv, false)
            .unwrap();
        assert_eq!(
            st2.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::ScaledValueOverflow)
        );

        // Multi-window Helly smoke test with closed singleton & exclusion.
        let helly_events = vec![
            HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: ExactRat::from_i64(5),
                    strict: false,
                }],
                uppers: vec![],
                excluded: vec![ExactRat::from_i64(5)],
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
        ];
        let queries = vec![
            HellyWindowQuery {
                seg_id: 0,
                lo_idx: 0,
                stop_idx: 2,
                query_guard_ok: true,
            },
            HellyWindowQuery {
                seg_id: 0,
                lo_idx: 1,
                stop_idx: 2,
                query_guard_ok: true,
            },
        ];
        let (h_res, h_st) = disp
            .eval_helly_windows(&[0, 2], &helly_events, &queries)
            .unwrap();
        assert_eq!(h_st.target, ExecutionTarget::CpuSim);
        assert_eq!(h_st.phase_timings, None);
        assert_eq!(h_res, vec![(false, true), (true, false)]);

        let _ = RightBound::Infinite;
        let _ = BigRatCheck::ok();
    }

    struct UnavailableCudaTestBackend;

    impl GpuTemporalBackend for UnavailableCudaTestBackend {
        fn backend_name(&self) -> &'static str {
            "unavailable-cuda-hw"
        }

        fn execution_target(&self) -> ExecutionTarget {
            ExecutionTarget::CudaHardware
        }

        fn is_hardware_available(&self) -> bool {
            false
        }

        fn launch_segmented_since(
            &self,
            _: &CsrTraceBatch,
            _: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            unreachable!("hardware unavailable should not launch")
        }

        fn launch_segmented_until(
            &self,
            _: &CsrTraceBatch,
            _: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            unreachable!("hardware unavailable should not launch")
        }

        fn launch_helly_queries(
            &self,
            _: &MarshaledHellyBatch,
        ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
            unreachable!("hardware unavailable should not launch")
        }
    }

    #[test]
    fn empty_single_temporal_unavailable_cuda_falls_back_and_validates_inputs() {
        let disp = AdaptiveDispatcher::new(UnavailableCudaTestBackend, 1);
        let iv_ok = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));
        let (verdicts, stats) = disp
            .eval_single_temporal(&[], &[], &[], &iv_ok, false)
            .expect("empty single trace with unavailable CUDA falls back cleanly");
        assert!(verdicts.is_empty());
        assert_eq!(
            stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(stats.trace_len, 0);
        assert_eq!(stats.phase_timings, None);

        let iv_bad = Interval::closed(ExactRat::from_i64(-1), ExactRat::zero());
        assert_eq!(
            disp.eval_single_temporal(&[], &[], &[], &iv_bad, false)
                .unwrap_err(),
            CudaInputError::MalformedInterval
        );
    }

    #[test]
    fn empty_partitioned_unavailable_cuda_falls_back_and_validates_inputs() {
        let disp = AdaptiveDispatcher::new(UnavailableCudaTestBackend, 1);
        let iv_ok = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));
        let empty_trace = PartitionedTrace {
            keys: Vec::new(),
            ts: Vec::new(),
            theta: Vec::new(),
            eta: Vec::new(),
        };
        let (verdicts, stats) = disp
            .eval_partitioned(&empty_trace, &iv_ok, true)
            .expect("empty partitioned trace with unavailable CUDA falls back cleanly");
        assert!(verdicts.is_empty());
        assert_eq!(
            stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(stats.trace_len, 0);
        assert_eq!(stats.phase_timings, None);

        let iv_bad = Interval::closed(ExactRat::from_i64(2), ExactRat::from_i64(1));
        assert_eq!(
            disp.eval_partitioned(&empty_trace, &iv_bad, false)
                .unwrap_err(),
            CudaInputError::MalformedInterval
        );
    }

    #[test]
    fn empty_helly_windows_unavailable_cuda_falls_back_and_validates_inputs() {
        let disp = AdaptiveDispatcher::new(UnavailableCudaTestBackend, 1);
        let (verdicts, stats) = disp
            .eval_helly_windows(&[0], &[], &[])
            .expect("empty Helly query slice with unavailable CUDA falls back cleanly");
        assert!(verdicts.is_empty());
        assert_eq!(
            stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(stats.trace_len, 0);
        assert_eq!(stats.phase_timings, None);

        assert!(matches!(
            disp.eval_helly_windows(&[], &[], &[]),
            Err(CudaInputError::InvalidHellyQuery(_))
        ));
    }

    struct BigRatCheck;
    impl BigRatCheck {
        fn ok() -> BigRational {
            BigRational::new(BigInt::from(1), BigInt::from(1))
        }
    }
}

/// Full single-invocation monotonic timing breakdown for `AdaptiveDispatcher::eval_helly_windows_profiled`.
#[derive(Debug, Clone)]
pub struct HellyProfileBreakdown {
    pub marshal_ns: u128,
    pub ffi_ns: u128,
    pub unpack_ns: u128,
    pub total_ns: u128,
    pub stats: DispatchStats,
}

#[cfg(test)]
mod profiled_helly_tests {
    use super::*;

    struct ThresholdMockBackend;
    impl GpuTemporalBackend for ThresholdMockBackend {
        fn backend_name(&self) -> &'static str {
            "threshold-mock"
        }
        fn execution_target(&self) -> ExecutionTarget {
            ExecutionTarget::CudaHardware
        }
        fn is_hardware_available(&self) -> bool {
            true
        }
        fn launch_segmented_since(
            &self,
            _: &CsrTraceBatch,
            _: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            unreachable!()
        }
        fn launch_segmented_until(
            &self,
            _: &CsrTraceBatch,
            _: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            unreachable!()
        }
        fn launch_helly_queries(
            &self,
            _: &MarshaledHellyBatch,
        ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
            Err(CudaFallbackReason::DeviceRuntimeFailure)
        }
    }

    #[test]
    fn eval_helly_windows_profiled_is_exact_sum_and_matches_eval_helly_windows() {
        let evs = vec![HellyEventInput {
            guard_ok: true,
            lowers: vec![crv_core::rqc::LowerBound::Finite {
                val: ExactRat::from_i64(1),
                strict: false,
            }],
            uppers: vec![crv_core::rqc::UpperBound::Finite {
                val: ExactRat::from_i64(4),
                strict: false,
            }],
            excluded: vec![],
        }];
        let qs = vec![HellyWindowQuery {
            seg_id: 0,
            lo_idx: 0,
            stop_idx: 1,
            query_guard_ok: true,
        }];
        let sim_disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
        let (unprof, unprof_stats) = sim_disp.eval_helly_windows(&[0, 1], &evs, &qs).unwrap();
        let (prof_v, prof) = sim_disp
            .eval_helly_windows_profiled(&[0, 1], &evs, &qs)
            .unwrap();
        assert_eq!(prof_v, unprof.iter().map(|(s, _)| *s).collect::<Vec<_>>());
        assert_eq!(prof.stats.target, unprof_stats.target);
        assert_eq!(prof.stats.phase_timings, None);
        assert_eq!(
            prof.marshal_ns + prof.ffi_ns + prof.unpack_ns,
            prof.total_ns
        );

        // Fallback via BelowGpuThreshold
        let thr_disp = AdaptiveDispatcher::new(ThresholdMockBackend, 8);
        let (fb_v, fb_prof) = thr_disp
            .eval_helly_windows_profiled(&[0, 1], &evs, &qs)
            .unwrap();
        assert_eq!(fb_v, prof_v);
        assert_eq!(
            fb_prof.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold)
        );
        assert_eq!(fb_prof.stats.phase_timings, None);
        assert_eq!(
            fb_prof.marshal_ns + fb_prof.ffi_ns + fb_prof.unpack_ns,
            fb_prof.total_ns
        );

        // Fallback via launch error
        let err_disp = AdaptiveDispatcher::new(ThresholdMockBackend, 1);
        let (err_v, err_prof) = err_disp
            .eval_helly_windows_profiled(&[0, 1], &evs, &qs)
            .unwrap();
        assert_eq!(err_v, prof_v);
        assert_eq!(
            err_prof.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::DeviceRuntimeFailure)
        );
        assert_eq!(err_prof.stats.phase_timings, None);
        assert_eq!(
            err_prof.marshal_ns + err_prof.ffi_ns + err_prof.unpack_ns,
            err_prof.total_ns
        );
    }
}

/// Full single-invocation monotonic timing breakdown for `AdaptiveDispatcher::eval_partitioned_profiled`.
#[derive(Debug, Clone)]
pub struct PartitionedProfileBreakdown {
    pub marshal_ns: u128,
    pub ffi_ns: u128,
    pub unpack_ns: u128,
    pub total_ns: u128,
    pub stats: DispatchStats,
}

/// Full single-invocation monotonic timing breakdown for `AdaptiveDispatcher::eval_single_temporal_profiled`.
#[derive(Debug, Clone)]
pub struct SingleTraceProfileBreakdown {
    pub marshal_ns: u128,
    pub ffi_ns: u128,
    pub unpack_ns: u128,
    pub total_ns: u128,
    pub stats: DispatchStats,
}

macro_rules! impl_profile_breakdown {
    ($($ty:ident),+ $(,)?) => {
        $(
            impl ProfileBreakdownBuilder for $ty {
                fn from_phases(
                    marshal_ns: u128,
                    ffi_ns: u128,
                    unpack_ns: u128,
                    total_ns: u128,
                    stats: DispatchStats,
                ) -> Self {
                    Self {
                        marshal_ns,
                        ffi_ns,
                        unpack_ns,
                        total_ns,
                        stats,
                    }
                }
            }
        )+
    };
}

impl_profile_breakdown!(
    HellyProfileBreakdown,
    PartitionedProfileBreakdown,
    SingleTraceProfileBreakdown,
);

#[cfg(test)]
mod profiled_single_and_partitioned_tests {
    use super::*;

    struct FallbackMockBackend;
    impl GpuTemporalBackend for FallbackMockBackend {
        fn backend_name(&self) -> &'static str {
            "fallback-mock"
        }
        fn execution_target(&self) -> ExecutionTarget {
            ExecutionTarget::CudaHardware
        }
        fn is_hardware_available(&self) -> bool {
            true
        }
        fn launch_segmented_since(
            &self,
            _: &CsrTraceBatch,
            _: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            Err(CudaFallbackReason::DeviceRuntimeFailure)
        }
        fn launch_segmented_until(
            &self,
            _: &CsrTraceBatch,
            _: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            Err(CudaFallbackReason::DeviceRuntimeFailure)
        }
        fn launch_helly_queries(
            &self,
            _: &MarshaledHellyBatch,
        ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
            unreachable!()
        }
    }

    struct TimedHwMockBackend;
    impl GpuTemporalBackend for TimedHwMockBackend {
        fn backend_name(&self) -> &'static str {
            "timed-hw-mock"
        }
        fn execution_target(&self) -> ExecutionTarget {
            ExecutionTarget::CudaHardware
        }
        fn is_hardware_available(&self) -> bool {
            true
        }
        fn launch_segmented_since(
            &self,
            batch: &CsrTraceBatch,
            interval: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            CpuSimBackend::default().launch_segmented_since(batch, interval)
        }
        fn launch_segmented_until(
            &self,
            batch: &CsrTraceBatch,
            interval: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            CpuSimBackend::default().launch_segmented_until(batch, interval)
        }
        fn launch_helly_queries(
            &self,
            batch: &MarshaledHellyBatch,
        ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
            CpuSimBackend::default().launch_helly_queries(batch)
        }
        fn launch_segmented_since_timed(
            &self,
            batch: &CsrTraceBatch,
            interval: IntervalGpu,
        ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
            let v = self.launch_segmented_since(batch, interval)?;
            Ok((
                v,
                Some(CudaPhaseTimings {
                    h2d_ms: 0.1,
                    kernel_ms: 0.2,
                    d2h_ms: 0.05,
                }),
            ))
        }
    }

    #[test]
    fn single_and_partitioned_profiled_match_unprofiled_and_sum_exactly() {
        let ts = vec![
            ExactRat::from_i64(1),
            ExactRat::from_i64(2),
            ExactRat::from_i64(4),
            ExactRat::from_i64(7),
        ];
        let theta = vec![true, true, false, true];
        let eta = vec![true, false, true, false];
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(3));
        let ptrace = PartitionedTrace {
            keys: vec![
                crv_parallel::PartitionTuple(vec!["k0".to_string()]),
                crv_parallel::PartitionTuple(vec!["k1".to_string()]),
                crv_parallel::PartitionTuple(vec!["k0".to_string()]),
                crv_parallel::PartitionTuple(vec!["k1".to_string()]),
            ],
            ts: ts.clone(),
            theta: theta.clone(),
            eta: eta.clone(),
        };

        let sim_disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
        let (u_s, u_ss) = sim_disp
            .eval_single_temporal(&ts, &theta, &eta, &iv, false)
            .unwrap();
        let (p_s, p_sb) = sim_disp
            .eval_single_temporal_profiled(&ts, &theta, &eta, &iv, false)
            .unwrap();
        assert_eq!(u_s, p_s);
        assert_eq!(p_sb.stats, u_ss);
        assert_eq!(p_sb.marshal_ns + p_sb.ffi_ns + p_sb.unpack_ns, p_sb.total_ns);

        let (u_p, u_ps) = sim_disp.eval_partitioned(&ptrace, &iv, false).unwrap();
        let (p_p, p_pb) = sim_disp
            .eval_partitioned_profiled(&ptrace, &iv, false)
            .unwrap();
        assert_eq!(u_p, p_p);
        assert_eq!(p_pb.stats, u_ps);
        assert_eq!(p_pb.marshal_ns + p_pb.ffi_ns + p_pb.unpack_ns, p_pb.total_ns);

        // Threshold + DeviceRuntimeFailure fallbacks preserve phase sum & stats parity
        for thresh in [100usize, 1usize] {
            let fb_disp = AdaptiveDispatcher::new(FallbackMockBackend, thresh);
            let (us, uss) = fb_disp
                .eval_single_temporal(&ts, &theta, &eta, &iv, false)
                .unwrap();
            let (ps, psb) = fb_disp
                .eval_single_temporal_profiled(&ts, &theta, &eta, &iv, false)
                .unwrap();
            assert_eq!(us, ps);
            assert_eq!(psb.stats, uss);
            assert_eq!(psb.marshal_ns + psb.ffi_ns + psb.unpack_ns, psb.total_ns);

            let (up, ups) = fb_disp.eval_partitioned(&ptrace, &iv, false).unwrap();
            let (pp, ppb) = fb_disp
                .eval_partitioned_profiled(&ptrace, &iv, false)
                .unwrap();
            assert_eq!(up, pp);
            assert_eq!(ppb.stats, ups);
            assert_eq!(ppb.marshal_ns + ppb.ffi_ns + ppb.unpack_ns, ppb.total_ns);
        }

        // Hardware phase timings preserved on CudaHardware target
        let hw_disp = AdaptiveDispatcher::new(TimedHwMockBackend, 1);
        let (_, hs) = hw_disp
            .eval_single_temporal_profiled(&ts, &theta, &eta, &iv, false)
            .unwrap();
        assert!(hs.stats.phase_timings.is_some());
        assert_eq!(hs.marshal_ns + hs.ffi_ns + hs.unpack_ns, hs.total_ns);
        let (_, hp) = hw_disp
            .eval_partitioned_profiled(&ptrace, &iv, false)
            .unwrap();
        assert!(hp.stats.phase_timings.is_some());
        assert_eq!(hp.marshal_ns + hp.ffi_ns + hp.unpack_ns, hp.total_ns);

        // Empty input n == 0
        let empty_p = PartitionedTrace {
            keys: Vec::new(),
            ts: Vec::new(),
            theta: Vec::new(),
            eta: Vec::new(),
        };
        let (es, esb) = hw_disp
            .eval_single_temporal_profiled(&[], &[], &[], &iv, false)
            .unwrap();
        assert!(es.is_empty());
        assert_eq!(esb.stats.num_segments, Some(0));
        assert_eq!(esb.stats.phase_timings, None);
        let (ep, epb) = hw_disp
            .eval_partitioned_profiled(&empty_p, &iv, false)
            .unwrap();
        assert!(ep.is_empty());
        assert_eq!(epb.stats.num_segments, Some(0));
        assert_eq!(epb.stats.phase_timings, None);
    }
}

/// Phase timing breakdown (nanoseconds) for a single
/// [`AdaptiveDispatcher::eval_nra_filter_batch_profiled`] call satisfying
/// `marshal_ns + ffi_ns + fallback_ns == total_ns`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct NraFilterProfileBreakdown {
    pub marshal_ns: u128,
    pub ffi_ns: u128,
    pub fallback_ns: u128,
    pub total_ns: u128,
    pub stats: crate::nra_filter::NraFilterStats,
}

const NRA_OVERLAP_MIN_FORMULAS: usize = 16_384;
const NRA_OVERLAP_CHUNK_SIZE: usize = 8_192;

fn bool_nra_slice_is_wf(formulas: &[crv_core::nra_rqc::BoolNRA]) -> bool {
    if formulas.len() >= 1024 {
        use rayon::prelude::*;
        formulas.par_iter().all(crv_core::nra_rqc::BoolNRA::is_wf)
    } else {
        formulas.iter().all(crv_core::nra_rqc::BoolNRA::is_wf)
    }
}

fn resolve_nra_exact_parallel_validated(
    formulas: &[crv_core::nra_rqc::BoolNRA],
) -> Result<Vec<bool>, CudaInputError> {
    use crv_core::nra_interval_filter::{NraFilterVerdict, resolve_nra_batch_with_fallback};
    use rayon::prelude::*;

    const MIN_EXACT_CHUNK: usize = 32;
    if formulas.is_empty() {
        return Ok(Vec::new());
    }
    if formulas.len() <= MIN_EXACT_CHUNK {
        let verdicts = vec![NraFilterVerdict::Unknown; formulas.len()];
        return resolve_nra_batch_with_fallback(formulas, &verdicts)
            .map_err(|_| CudaInputError::MalformedInterval);
    }

    let workers = rayon::current_num_threads().max(1);
    let chunk_size = formulas
        .len()
        .div_ceil(workers.saturating_mul(4))
        .max(MIN_EXACT_CHUNK);
    let chunk_results: Vec<Result<Vec<bool>, CudaInputError>> = formulas
        .par_chunks(chunk_size)
        .map(|phis| {
            let verdicts = vec![NraFilterVerdict::Unknown; phis.len()];
            resolve_nra_batch_with_fallback(phis, &verdicts)
                .map_err(|_| CudaInputError::MalformedInterval)
        })
        .collect();

    let mut out = Vec::with_capacity(formulas.len());
    for chunk in chunk_results {
        out.extend(chunk?);
    }
    Ok(out)
}

/// Resolves a batch of 1D `BoolNRA` formulas in parallel via Rayon chunks and exact Sturm fallback.
pub fn resolve_nra_exact_parallel(
    formulas: &[crv_core::nra_rqc::BoolNRA],
) -> Result<Vec<bool>, CudaInputError> {
    if !bool_nra_slice_is_wf(formulas) {
        return Err(CudaInputError::MalformedRational(
            "NRA coefficient is not a well-formed rational",
        ));
    }
    resolve_nra_exact_parallel_validated(formulas)
}

fn resolve_chunk_verdicts(
    formulas: &[crv_core::nra_rqc::BoolNRA],
    verdicts: Vec<crv_core::nra_interval_filter::NraFilterVerdict>,
) -> Result<(Vec<bool>, usize, usize), CudaInputError> {
    use crv_core::nra_interval_filter::NraFilterVerdict;

    let definite_true_count = verdicts
        .iter()
        .filter(|&&v| v == NraFilterVerdict::DefiniteTrue)
        .count();
    let definite_false_count = verdicts
        .iter()
        .filter(|&&v| v == NraFilterVerdict::DefiniteFalse)
        .count();
    let unknown_fallback_count = formulas.len() - definite_true_count - definite_false_count;
    let out = if unknown_fallback_count == formulas.len() {
        resolve_nra_exact_parallel_validated(formulas)?
    } else if unknown_fallback_count == 0 {
        verdicts
            .into_iter()
            .map(|verdict| match verdict {
                NraFilterVerdict::DefiniteFalse => false,
                NraFilterVerdict::DefiniteTrue => true,
                NraFilterVerdict::Unknown => unreachable!(),
            })
            .collect()
    } else {
        let unknown_formulas: Vec<_> = formulas
            .iter()
            .zip(&verdicts)
            .filter(|&(_, v)| *v == NraFilterVerdict::Unknown)
            .map(|(phi, _)| phi.clone())
            .collect();
        let mut exact = resolve_nra_exact_parallel_validated(&unknown_formulas)?.into_iter();
        verdicts
            .into_iter()
            .map(|verdict| match verdict {
                NraFilterVerdict::DefiniteFalse => false,
                NraFilterVerdict::DefiniteTrue => true,
                NraFilterVerdict::Unknown => {
                    exact.next().expect("one exact result per unknown")
                }
            })
            .collect()
    };
    Ok((out, definite_true_count, definite_false_count))
}

fn accumulate_phase_timings(
    acc: Option<CudaPhaseTimings>,
    next: Option<CudaPhaseTimings>,
) -> Option<CudaPhaseTimings> {
    match (acc, next) {
        (Some(a), Some(b)) => Some(CudaPhaseTimings {
            h2d_ms: a.h2d_ms + b.h2d_ms,
            kernel_ms: a.kernel_ms + b.kernel_ms,
            d2h_ms: a.d2h_ms + b.d2h_ms,
        }),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

enum ChunkGpuOutcome {
    Ok(
        Vec<crv_core::nra_interval_filter::NraFilterVerdict>,
        Option<CudaPhaseTimings>,
    ),
    Input(CudaInputError),
    Fallback(CudaFallbackReason),
}

fn build_nra_profile_breakdown(
    marshal_ns: u128,
    ffi_ns: u128,
    fallback_ns: u128,
    stats: crate::nra_filter::NraFilterStats,
) -> NraFilterProfileBreakdown {
    let total_ns = marshal_ns
        .saturating_add(ffi_ns)
        .saturating_add(fallback_ns);
    NraFilterProfileBreakdown {
        marshal_ns,
        ffi_ns,
        fallback_ns,
        total_ns,
        stats,
    }
}

impl<B: GpuTemporalBackend + crate::nra_filter::GpuNraFilterBackend> AdaptiveDispatcher<B> {
    /// Evaluates a batch of 1D `BoolNRA` formulas through the outward interval filter
    /// and resolves any `Unknown` formulas (or GPU fallback cases) via exact
    /// [`crv_core::nra_interval_filter::resolve_nra_batch_with_fallback`].
    pub fn eval_nra_filter_batch(
        &self,
        formulas: &[crv_core::nra_rqc::BoolNRA],
        grid_cells: u32,
    ) -> Result<(Vec<bool>, crate::nra_filter::NraFilterStats), CudaInputError> {
        self.eval_nra_filter_batch_profiled(formulas, grid_cells)
            .map(|(verdicts, breakdown)| (verdicts, breakdown.stats))
    }

    /// Profiles a single end-to-end batch NRA filter + exact fallback invocation using
    /// monotonic `Instant` checkpoints `t0 -> t1 -> t2 -> t3` so
    /// `marshal_ns + ffi_ns + fallback_ns == total_ns`.
    pub fn eval_nra_filter_batch_profiled(
        &self,
        formulas: &[crv_core::nra_rqc::BoolNRA],
        grid_cells: u32,
    ) -> Result<(Vec<bool>, NraFilterProfileBreakdown), CudaInputError> {
        let t0 = std::time::Instant::now();
        if grid_cells == 0 {
            return Err(CudaInputError::InvalidCsrLayout(
                "NRA grid must have at least one cell",
            ));
        }
        if !bool_nra_slice_is_wf(formulas) {
            return Err(CudaInputError::MalformedRational(
                "NRA coefficient is not a well-formed rational",
            ));
        }
        let total_formulas = formulas.len();
        let make_stats = |target,
                          definite_true_count,
                          definite_false_count,
                          phase_timings| crate::nra_filter::NraFilterStats {
            target,
            total_formulas,
            definite_true_count,
            definite_false_count,
            unknown_fallback_count: total_formulas - definite_true_count - definite_false_count,
            grid_cells,
            phase_timings,
        };
        let finish_fallback = |t1: std::time::Instant,
                               t2: std::time::Instant,
                               reason: CudaFallbackReason|
         -> Result<(Vec<bool>, NraFilterProfileBreakdown), CudaInputError> {
            let out = resolve_nra_exact_parallel_validated(formulas)?;
            let t3 = std::time::Instant::now();
            let stats = make_stats(ExecutionTarget::CpuFallback(reason), 0, 0, None);
            Ok((
                out,
                build_nra_profile_breakdown(
                    t1.saturating_duration_since(t0).as_nanos(),
                    t2.saturating_duration_since(t1).as_nanos(),
                    t3.saturating_duration_since(t2).as_nanos(),
                    stats,
                ),
            ))
        };

        if !self.backend.is_nra_filter_hardware_available() {
            let t1 = std::time::Instant::now();
            return finish_fallback(t1, t1, CudaFallbackReason::HardwareUnavailable);
        }
        if formulas.is_empty() {
            let t1 = std::time::Instant::now();
            let stats = make_stats(self.backend.filter_execution_target(), 0, 0, None);
            let t3 = std::time::Instant::now();
            return Ok((
                Vec::new(),
                build_nra_profile_breakdown(
                    t1.saturating_duration_since(t0).as_nanos(),
                    0,
                    t3.saturating_duration_since(t1).as_nanos(),
                    stats,
                ),
            ));
        }
        if total_formulas < self.thresholds.nra_min_batch {
            let t1 = std::time::Instant::now();
            return finish_fallback(t1, t1, CudaFallbackReason::BelowGpuThreshold);
        }

        if self.backend.filter_execution_target() == ExecutionTarget::CudaHardware
            && total_formulas >= NRA_OVERLAP_MIN_FORMULAS
        {
            return self.eval_nra_filter_batch_chunked_overlap(t0, formulas, grid_cells);
        }

        let batch = match crate::nra_filter::marshal_nra_filter_batch(formulas, grid_cells) {
            Ok(batch) => batch,
            Err(MarshalError::Input(err)) => return Err(err),
            Err(MarshalError::Fallback(reason)) => {
                let t1 = std::time::Instant::now();
                return finish_fallback(t1, t1, reason);
            }
        };
        let t1 = std::time::Instant::now();
        let (verdicts, timings) = match self.backend.launch_nra_filter_batch_timed(&batch) {
            Ok(result) => result,
            Err(reason) => {
                let t2 = std::time::Instant::now();
                return finish_fallback(t1, t2, reason);
            }
        };
        let t2 = std::time::Instant::now();
        if verdicts.len() != total_formulas {
            return Err(CudaInputError::InvalidBackendOutput("NRA verdict count"));
        }

        let (out, definite_true_count, definite_false_count) =
            resolve_chunk_verdicts(formulas, verdicts)?;
        let t3 = std::time::Instant::now();
        let target = self.backend.filter_execution_target();
        let phase_timings = timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
        let stats = make_stats(
            target,
            definite_true_count,
            definite_false_count,
            phase_timings,
        );
        Ok((
            out,
            build_nra_profile_breakdown(
                t1.saturating_duration_since(t0).as_nanos(),
                t2.saturating_duration_since(t1).as_nanos(),
                t3.saturating_duration_since(t2).as_nanos(),
                stats,
            ),
        ))
    }

    fn eval_nra_filter_batch_chunked_overlap(
        &self,
        t0: std::time::Instant,
        formulas: &[crv_core::nra_rqc::BoolNRA],
        grid_cells: u32,
    ) -> Result<(Vec<bool>, NraFilterProfileBreakdown), CudaInputError> {
        let total_formulas = formulas.len();
        let make_stats = |target,
                          definite_true_count,
                          definite_false_count,
                          phase_timings| crate::nra_filter::NraFilterStats {
            target,
            total_formulas,
            definite_true_count,
            definite_false_count,
            unknown_fallback_count: total_formulas - definite_true_count - definite_false_count,
            grid_cells,
            phase_timings,
        };

        let mut marshal_ns: u128 = 0;
        let mut ffi_ns: u128 = 0;
        let mut acc_timings: Option<CudaPhaseTimings> = None;
        let mut definite_true_count: usize = 0;
        let mut definite_false_count: usize = 0;
        let mut out: Vec<bool> = Vec::with_capacity(total_formulas);

        let chunks: Vec<&[crv_core::nra_rqc::BoolNRA]> =
            formulas.chunks(NRA_OVERLAP_CHUNK_SIZE).collect();

        let launch_chunk = |chunk: &[crv_core::nra_rqc::BoolNRA],
                            marshal_start: std::time::Instant,
                            marshal_acc: &mut u128,
                            ffi_acc: &mut u128|
         -> ChunkGpuOutcome {
            let batch = match crate::nra_filter::marshal_nra_filter_batch(chunk, grid_cells) {
                Ok(b) => b,
                Err(MarshalError::Input(e)) => {
                    *marshal_acc = marshal_acc.saturating_add(
                        std::time::Instant::now()
                            .saturating_duration_since(marshal_start)
                            .as_nanos(),
                    );
                    return ChunkGpuOutcome::Input(e);
                }
                Err(MarshalError::Fallback(r)) => {
                    *marshal_acc = marshal_acc.saturating_add(
                        std::time::Instant::now()
                            .saturating_duration_since(marshal_start)
                            .as_nanos(),
                    );
                    return ChunkGpuOutcome::Fallback(r);
                }
            };
            let tf0 = std::time::Instant::now();
            *marshal_acc =
                marshal_acc.saturating_add(tf0.saturating_duration_since(marshal_start).as_nanos());
            let res = self.backend.launch_nra_filter_batch_timed(&batch);
            let tf1 = std::time::Instant::now();
            *ffi_acc = ffi_acc.saturating_add(tf1.saturating_duration_since(tf0).as_nanos());
            match res {
                Ok((verdicts, timings)) => {
                    if verdicts.len() != chunk.len() {
                        ChunkGpuOutcome::Input(CudaInputError::InvalidBackendOutput(
                            "NRA verdict count",
                        ))
                    } else {
                        ChunkGpuOutcome::Ok(verdicts, timings)
                    }
                }
                Err(reason) => ChunkGpuOutcome::Fallback(reason),
            }
        };

        let finish_wall_breakdown = |marshal_ns: u128,
                                     ffi_ns: u128,
                                     stats: crate::nra_filter::NraFilterStats| {
            let wall_ns = std::time::Instant::now()
                .saturating_duration_since(t0)
                .as_nanos();
            let total_ns = wall_ns.max(marshal_ns.saturating_add(ffi_ns));
            let fallback_ns = total_ns - marshal_ns - ffi_ns;
            NraFilterProfileBreakdown {
                marshal_ns,
                ffi_ns,
                fallback_ns,
                total_ns,
                stats,
            }
        };

        let mut prev_verdicts = match launch_chunk(chunks[0], t0, &mut marshal_ns, &mut ffi_ns) {
            ChunkGpuOutcome::Ok(v, timings) => {
                acc_timings = accumulate_phase_timings(acc_timings, timings);
                v
            }
            ChunkGpuOutcome::Input(e) => return Err(e),
            ChunkGpuOutcome::Fallback(reason) => {
                let exact = resolve_nra_exact_parallel_validated(formulas)?;
                let stats = make_stats(ExecutionTarget::CpuFallback(reason), 0, 0, None);
                return Ok((exact, finish_wall_breakdown(marshal_ns, ffi_ns, stats)));
            }
        };

        for next_idx in 1..chunks.len() {
            let prev_chunk = chunks[next_idx - 1];
            let next_chunk = chunks[next_idx];
            let prev_v = std::mem::take(&mut prev_verdicts);

            let (cpu_res, gpu_outcome) = std::thread::scope(|scope| {
                let cpu_handle = scope.spawn(|| resolve_chunk_verdicts(prev_chunk, prev_v));
                let tm0 = std::time::Instant::now();
                let gpu_out = launch_chunk(next_chunk, tm0, &mut marshal_ns, &mut ffi_ns);
                let cpu_res = cpu_handle
                    .join()
                    .expect("NRA overlap CPU fallback worker panicked");
                (cpu_res, gpu_out)
            });

            let (prev_bools, dt, df) = cpu_res?;
            out.extend(prev_bools);
            definite_true_count += dt;
            definite_false_count += df;

            match gpu_outcome {
                ChunkGpuOutcome::Ok(v, timings) => {
                    acc_timings = accumulate_phase_timings(acc_timings, timings);
                    prev_verdicts = v;
                }
                ChunkGpuOutcome::Input(e) => return Err(e),
                ChunkGpuOutcome::Fallback(reason) => {
                    let rem_start = next_idx * NRA_OVERLAP_CHUNK_SIZE;
                    let rem_exact = resolve_nra_exact_parallel_validated(&formulas[rem_start..])?;
                    out.extend(rem_exact);
                    let stats = make_stats(ExecutionTarget::CpuFallback(reason), 0, 0, None);
                    return Ok((out, finish_wall_breakdown(marshal_ns, ffi_ns, stats)));
                }
            }
        }

        let (last_bools, dt, df) = resolve_chunk_verdicts(chunks[chunks.len() - 1], prev_verdicts)?;
        out.extend(last_bools);
        definite_true_count += dt;
        definite_false_count += df;

        let stats = make_stats(
            ExecutionTarget::CudaHardware,
            definite_true_count,
            definite_false_count,
            acc_timings,
        );
        Ok((out, finish_wall_breakdown(marshal_ns, ffi_ns, stats)))
    }
}

#[cfg(test)]
mod nra_filter_dispatcher_tests {
    use super::*;
    use crv_core::nra_interval_filter::NraFilterVerdict;
    use crv_core::nra_rqc::{BoolNRA, UniPolyRat, nra_decide_1};
    use crv_core::rqc::CmpOp;
    use num_bigint::BigInt;
    use num_rational::BigRational;

    struct ConfigurableNraTestBackend {
        target: ExecutionTarget,
        hw_available: bool,
        launch_error: Option<CudaFallbackReason>,
        timings: Option<CudaPhaseTimings>,
        delegate: CpuSimBackend,
    }

    impl GpuTemporalBackend for ConfigurableNraTestBackend {
        fn backend_name(&self) -> &'static str {
            "configurable-nra-test"
        }
        fn execution_target(&self) -> ExecutionTarget {
            self.target
        }
        fn is_hardware_available(&self) -> bool {
            self.hw_available
        }
        fn launch_segmented_since(
            &self,
            batch: &CsrTraceBatch,
            interval: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            self.delegate.launch_segmented_since(batch, interval)
        }
        fn launch_segmented_until(
            &self,
            batch: &CsrTraceBatch,
            interval: IntervalGpu,
        ) -> Result<Vec<bool>, CudaFallbackReason> {
            self.delegate.launch_segmented_until(batch, interval)
        }
        fn launch_helly_queries(
            &self,
            batch: &MarshaledHellyBatch,
        ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
            self.delegate.launch_helly_queries(batch)
        }
    }

    impl crate::nra_filter::GpuNraFilterBackend for ConfigurableNraTestBackend {
        fn filter_backend_name(&self) -> &'static str {
            "configurable-nra-test"
        }
        fn filter_execution_target(&self) -> ExecutionTarget {
            self.target
        }
        fn is_nra_filter_hardware_available(&self) -> bool {
            self.hw_available
        }
        fn launch_nra_filter_batch(
            &self,
            batch: &crate::nra_filter::MarshaledNraFilterBatch,
        ) -> Result<Vec<NraFilterVerdict>, CudaFallbackReason> {
            if let Some(reason) = self.launch_error {
                return Err(reason);
            }
            self.delegate.launch_nra_filter_batch(batch)
        }
        fn launch_nra_filter_batch_timed(
            &self,
            batch: &crate::nra_filter::MarshaledNraFilterBatch,
        ) -> Result<(Vec<NraFilterVerdict>, Option<CudaPhaseTimings>), CudaFallbackReason> {
            if let Some(reason) = self.launch_error {
                return Err(reason);
            }
            let verdicts = self.delegate.launch_nra_filter_batch(batch)?;
            Ok((verdicts, self.timings))
        }
    }

    fn atom(coeffs: &[i64], op: CmpOp) -> BoolNRA {
        BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(coeffs.iter().map(|&c| ExactRat::from_i64(c)).collect()),
            op,
        }
    }

    #[test]
    fn dispatcher_nra_filter_batch_profiled_matches_exact_and_routes_fallbacks() {
        let formulas = vec![
            // x^2 + 1 >= 0 (always true)
            atom(&[1, 0, 1], CmpOp::Ge),
            // x^2 + 1 < 0 (always false)
            atom(&[1, 0, 1], CmpOp::Lt),
            // (x^2 - 2 = 0) & (x > 0) (irrational root, exercises Unknown -> exact fallback)
            BoolNRA::Conj(
                Box::new(atom(&[-2, 0, 1], CmpOp::Eq)),
                Box::new(atom(&[0, 1], CmpOp::Gt)),
            ),
            // (x^2 - 1)^2 <= 0 (double root, Unknown -> exact fallback)
            atom(&[1, 0, -2, 0, 1], CmpOp::Le),
        ];
        let expected: Vec<bool> = formulas
            .iter()
            .map(|f| nra_decide_1(f).unwrap())
            .collect();

        // 1. CpuSimBackend happy path + additivity
        let sim = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
        let (out, stats) = sim.eval_nra_filter_batch(&formulas, 64).unwrap();
        assert_eq!(out, expected);
        assert_eq!(stats.target, ExecutionTarget::CpuSim);
        assert_eq!(stats.total_formulas, formulas.len());
        assert_eq!(stats.grid_cells, 64);
        assert!(stats.definite_true_count >= 1);
        assert!(stats.definite_false_count >= 1);
        assert_eq!(
            stats.definite_true_count + stats.definite_false_count + stats.unknown_fallback_count,
            formulas.len()
        );
        assert_eq!(stats.phase_timings, None);

        let (out_p, breakdown) = sim.eval_nra_filter_batch_profiled(&formulas, 64).unwrap();
        assert_eq!(out_p, expected);
        assert_eq!(
            breakdown.marshal_ns + breakdown.ffi_ns + breakdown.fallback_ns,
            breakdown.total_ns
        );

        // 2. Empty input on available backend vs unavailable backend
        let (empty_ok, empty_b) = sim.eval_nra_filter_batch_profiled(&[], 32).unwrap();
        assert!(empty_ok.is_empty());
        assert_eq!(empty_b.stats.target, ExecutionTarget::CpuSim);
        assert_eq!(empty_b.stats.total_formulas, 0);
        assert_eq!(empty_b.ffi_ns, 0);
        assert_eq!(
            empty_b.marshal_ns + empty_b.ffi_ns + empty_b.fallback_ns,
            empty_b.total_ns
        );

        let unavail = AdaptiveDispatcher::new(
            ConfigurableNraTestBackend {
                target: ExecutionTarget::CudaHardware,
                hw_available: false,
                launch_error: None,
                timings: None,
                delegate: CpuSimBackend::default(),
            },
            1,
        );
        let (empty_unavail, empty_unavail_b) =
            unavail.eval_nra_filter_batch_profiled(&[], 32).unwrap();
        assert!(empty_unavail.is_empty());
        assert_eq!(
            empty_unavail_b.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(
            empty_unavail_b.marshal_ns + empty_unavail_b.ffi_ns + empty_unavail_b.fallback_ns,
            empty_unavail_b.total_ns
        );

        // 3. HardwareUnavailable, BelowGpuThreshold, DeviceRuntimeFailure, and ScaledValueOverflow fallbacks
        let (u_out, u_b) = unavail.eval_nra_filter_batch_profiled(&formulas, 32).unwrap();
        assert_eq!(u_out, expected);
        assert_eq!(
            u_b.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
        );
        assert_eq!(u_b.stats.unknown_fallback_count, formulas.len());
        assert_eq!(u_b.ffi_ns, 0);
        assert_eq!(u_b.marshal_ns + u_b.ffi_ns + u_b.fallback_ns, u_b.total_ns);

        let thresh = AdaptiveDispatcher::new(CpuSimBackend::default(), formulas.len() + 1);
        let (t_out, t_b) = thresh.eval_nra_filter_batch_profiled(&formulas, 32).unwrap();
        assert_eq!(t_out, expected);
        assert_eq!(
            t_b.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold)
        );
        assert_eq!(
            t_b.marshal_ns + t_b.ffi_ns + t_b.fallback_ns,
            t_b.total_ns
        );

        let dev_err = AdaptiveDispatcher::new(
            ConfigurableNraTestBackend {
                target: ExecutionTarget::CudaHardware,
                hw_available: true,
                launch_error: Some(CudaFallbackReason::DeviceRuntimeFailure),
                timings: None,
                delegate: CpuSimBackend::default(),
            },
            1,
        );
        let (d_out, d_b) = dev_err
            .eval_nra_filter_batch_profiled(&formulas, 32)
            .unwrap();
        assert_eq!(d_out, expected);
        assert_eq!(
            d_b.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::DeviceRuntimeFailure)
        );
        assert_eq!(d_b.stats.phase_timings, None);
        assert_eq!(d_b.marshal_ns + d_b.ffi_ns + d_b.fallback_ns, d_b.total_ns);

        let big_pow = BigInt::from(1) << 1100usize;
        let huge_q = ExactRat::from_big_rational(BigRational::new(big_pow, BigInt::from(1)));
        let overflow_formula = BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(vec![huge_q, ExactRat::one()]),
            op: CmpOp::Eq,
        };
        let (ov_out, ov_b) = sim
            .eval_nra_filter_batch_profiled(&[overflow_formula], 16)
            .unwrap();
        assert_eq!(ov_out, vec![true]);
        assert_eq!(
            ov_b.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::ScaledValueOverflow)
        );
        assert_eq!(
            ov_b.marshal_ns + ov_b.ffi_ns + ov_b.fallback_ns,
            ov_b.total_ns
        );

        // 4. CudaHardware timing preservation vs invalid input errors
        let hw_timings = CudaPhaseTimings {
            h2d_ms: 0.125,
            kernel_ms: 0.25,
            d2h_ms: 0.0625,
        };
        let hw = AdaptiveDispatcher::new(
            ConfigurableNraTestBackend {
                target: ExecutionTarget::CudaHardware,
                hw_available: true,
                launch_error: None,
                timings: Some(hw_timings),
                delegate: CpuSimBackend::default(),
            },
            1,
        );
        let (hw_out, hw_b) = hw.eval_nra_filter_batch_profiled(&formulas, 64).unwrap();
        assert_eq!(hw_out, expected);
        assert_eq!(hw_b.stats.target, ExecutionTarget::CudaHardware);
        assert_eq!(hw_b.stats.phase_timings, Some(hw_timings));
        assert_eq!(
            hw_b.marshal_ns + hw_b.ffi_ns + hw_b.fallback_ns,
            hw_b.total_ns
        );

        assert!(matches!(
            sim.eval_nra_filter_batch_profiled(&formulas, 0),
            Err(CudaInputError::InvalidCsrLayout(_))
        ));
        let malformed = BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(vec![ExactRat::Small { num: 1, den: 0 }]),
            op: CmpOp::Eq,
        };
        assert!(matches!(
            sim.eval_nra_filter_batch_profiled(&[malformed], 16),
            Err(CudaInputError::MalformedRational(_))
        ));
    }

    #[test]
    fn calibrated_defaults_apply_operator_specific_thresholds() {
        assert_eq!(DispatcherThresholds::DEFAULT_CSR_MIN_EVENTS, 5_000);
        assert_eq!(DispatcherThresholds::DEFAULT_HELLY_MIN_EVENTS, 10_000);
        assert_eq!(DispatcherThresholds::DEFAULT_NRA_MIN_BATCH, 512);

        let disp = AdaptiveDispatcher::with_calibrated_defaults(CpuSimBackend::default());
        assert_eq!(disp.min_batch_threshold, 5_000);
        assert_eq!(
            disp.thresholds,
            DispatcherThresholds {
                csr_min_events: 5_000,
                helly_min_events: 10_000,
                nra_min_batch: 512,
            }
        );

        let uniform = AdaptiveDispatcher::new(CpuSimBackend::default(), 777);
        assert_eq!(uniform.min_batch_threshold, 777);
        assert_eq!(
            uniform.thresholds,
            DispatcherThresholds {
                csr_min_events: 777,
                helly_min_events: 777,
                nra_min_batch: 777,
            }
        );

        // CSR temporal: 4,999 events falls back; 5,000 events runs on CpuSim.
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
        let make_ts = |n: usize| (0..n).map(|i| ExactRat::from_i64(i as i64)).collect::<Vec<_>>();
        let (_, csr_below) = disp
            .eval_single_temporal(
                &make_ts(4_999),
                &vec![true; 4_999],
                &vec![false; 4_999],
                &iv,
                false,
            )
            .unwrap();
        assert_eq!(
            csr_below.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold)
        );
        let (_, csr_at) = disp
            .eval_single_temporal(
                &make_ts(5_000),
                &vec![true; 5_000],
                &vec![false; 5_000],
                &iv,
                false,
            )
            .unwrap();
        assert_eq!(csr_at.target, ExecutionTarget::CpuSim);

        // Helly: 5,000 events & 5,000 queries falls back (< 10,000); 10,000 events runs on CpuSim.
        let helly_ev_template = HellyEventInput {
            guard_ok: true,
            lowers: vec![crv_core::rqc::LowerBound::Finite {
                val: ExactRat::from_i64(1),
                strict: false,
            }],
            uppers: vec![crv_core::rqc::UpperBound::Finite {
                val: ExactRat::from_i64(4),
                strict: false,
            }],
            excluded: vec![],
        };
        let evs_5k = vec![helly_ev_template.clone(); 5_000];
        let qs_5k: Vec<HellyWindowQuery> = (0..5_000)
            .map(|i| HellyWindowQuery {
                seg_id: 0,
                lo_idx: i,
                stop_idx: i + 1,
                query_guard_ok: true,
            })
            .collect();
        let (_, helly_below) = disp
            .eval_helly_windows(&[0, 5_000], &evs_5k, &qs_5k)
            .unwrap();
        assert_eq!(
            helly_below.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold)
        );
        let evs_10k = vec![helly_ev_template; 10_000];
        let (_, helly_at) = disp
            .eval_helly_windows(
                &[0, 10_000],
                &evs_10k,
                &[HellyWindowQuery {
                    seg_id: 0,
                    lo_idx: 0,
                    stop_idx: 10_000,
                    query_guard_ok: true,
                }],
            )
            .unwrap();
        assert_eq!(helly_at.target, ExecutionTarget::CpuSim);

        // NRA filter: 511 falls back; 512 runs on CpuSim.
        let nra_511 = vec![atom(&[1, 0, 1], CmpOp::Ge); 511];
        let (_, nra_below) = disp.eval_nra_filter_batch(&nra_511, 16).unwrap();
        assert_eq!(
            nra_below.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold)
        );
        let nra_512 = vec![atom(&[1, 0, 1], CmpOp::Ge); 512];
        let (_, nra_at) = disp.eval_nra_filter_batch(&nra_512, 16).unwrap();
        assert_eq!(nra_at.target, ExecutionTarget::CpuSim);
    }

    #[test]
    fn chunked_nra_overlap_pipeline_matches_exact_accumulates_timings_and_preserves_fallbacks() {
        let base = [
            atom(&[1, 0, 1], CmpOp::Ge), // DefiniteTrue
            atom(&[1, 0, 1], CmpOp::Lt), // DefiniteFalse
            BoolNRA::Conj(
                Box::new(atom(&[-2, 0, 1], CmpOp::Eq)),
                Box::new(atom(&[0, 1], CmpOp::Gt)),
            ), // Unknown -> exact true
            atom(&[1, 0, -2, 0, 1], CmpOp::Le), // Unknown -> exact true
        ];
        // 16,500 formulas exercises 3 chunks (8,192 + 8,192 + 116) on ExecutionTarget::CudaHardware.
        let total = 16_500usize;
        let formulas: Vec<BoolNRA> = (0..total).map(|i| base[i % base.len()].clone()).collect();
        let expected_base: Vec<bool> = base.iter().map(|f| nra_decide_1(f).unwrap()).collect();
        let expected: Vec<bool> = (0..total)
            .map(|i| expected_base[i % expected_base.len()])
            .collect();

        // Also check public parallel resolver directly (both empty, valid parallel, and malformed).
        assert_eq!(resolve_nra_exact_parallel(&[]).unwrap(), Vec::<bool>::new());
        assert_eq!(resolve_nra_exact_parallel(&base).unwrap(), expected_base);
        let par_50: Vec<BoolNRA> = (0..50).map(|i| base[i % base.len()].clone()).collect();
        let par_expected: Vec<bool> = (0..50)
            .map(|i| expected_base[i % expected_base.len()])
            .collect();
        assert_eq!(resolve_nra_exact_parallel(&par_50).unwrap(), par_expected);

        let chunk_timings = CudaPhaseTimings {
            h2d_ms: 0.125,
            kernel_ms: 0.25,
            d2h_ms: 0.0625,
        };
        let hw_disp = AdaptiveDispatcher::with_calibrated_defaults(ConfigurableNraTestBackend {
            target: ExecutionTarget::CudaHardware,
            hw_available: true,
            launch_error: None,
            timings: Some(chunk_timings),
            delegate: CpuSimBackend::default(),
        });

        let (out, bd) = hw_disp
            .eval_nra_filter_batch_profiled(&formulas, 32)
            .unwrap();
        assert_eq!(out, expected);
        assert_eq!(bd.stats.target, ExecutionTarget::CudaHardware);
        assert_eq!(bd.stats.total_formulas, total);
        assert!(bd.stats.definite_true_count >= total / 4);
        assert!(bd.stats.definite_false_count >= total / 4);
        assert!(bd.stats.unknown_fallback_count >= total / 2);
        assert_eq!(
            bd.stats.definite_true_count
                + bd.stats.definite_false_count
                + bd.stats.unknown_fallback_count,
            total
        );
        assert_eq!(
            bd.stats.phase_timings,
            Some(CudaPhaseTimings {
                h2d_ms: 0.125 * 3.0,
                kernel_ms: 0.25 * 3.0,
                d2h_ms: 0.0625 * 3.0,
            })
        );
        assert_eq!(bd.marshal_ns + bd.ffi_ns + bd.fallback_ns, bd.total_ns);

        // Overflow inside chunk 1 (index 10_000) triggers CpuFallback(ScaledValueOverflow)
        // while preserving exact verdicts and timing additivity.
        let mut overflow_formulas = formulas.clone();
        let big_pow = BigInt::from(1) << 1100usize;
        let huge_q = ExactRat::from_big_rational(BigRational::new(big_pow, BigInt::from(1)));
        overflow_formulas[10_000] = BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(vec![huge_q, ExactRat::one()]),
            op: CmpOp::Eq,
        };
        let mut expected_overflow = expected.clone();
        expected_overflow[10_000] = true;
        let (ov_out, ov_bd) = hw_disp
            .eval_nra_filter_batch_profiled(&overflow_formulas, 32)
            .unwrap();
        assert_eq!(ov_out, expected_overflow);
        assert_eq!(
            ov_bd.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::ScaledValueOverflow)
        );
        assert_eq!(ov_bd.stats.unknown_fallback_count, total);
        assert_eq!(ov_bd.stats.phase_timings, None);
        assert_eq!(
            ov_bd.marshal_ns + ov_bd.ffi_ns + ov_bd.fallback_ns,
            ov_bd.total_ns
        );

        // Backend runtime failure on chunk 0 triggers CpuFallback(DeviceRuntimeFailure).
        let err_disp = AdaptiveDispatcher::with_calibrated_defaults(ConfigurableNraTestBackend {
            target: ExecutionTarget::CudaHardware,
            hw_available: true,
            launch_error: Some(CudaFallbackReason::DeviceRuntimeFailure),
            timings: Some(chunk_timings),
            delegate: CpuSimBackend::default(),
        });
        let (err_out, err_bd) = err_disp
            .eval_nra_filter_batch_profiled(&formulas, 32)
            .unwrap();
        assert_eq!(err_out, expected);
        assert_eq!(
            err_bd.stats.target,
            ExecutionTarget::CpuFallback(CudaFallbackReason::DeviceRuntimeFailure)
        );
        assert_eq!(err_bd.stats.unknown_fallback_count, total);
        assert_eq!(err_bd.stats.phase_timings, None);
        assert_eq!(
            err_bd.marshal_ns + err_bd.ffi_ns + err_bd.fallback_ns,
            err_bd.total_ns
        );

        // `[M-1]` malformed rational in chunk 2 fails upfront before any fallback or GPU launch.
        let mut malformed_formulas = overflow_formulas;
        malformed_formulas[16_499] = BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(vec![ExactRat::Small { num: 1, den: 0 }]),
            op: CmpOp::Eq,
        };
        assert!(matches!(
            err_disp.eval_nra_filter_batch_profiled(&malformed_formulas, 32),
            Err(CudaInputError::MalformedRational(_))
        ));
        assert!(matches!(
            resolve_nra_exact_parallel(&malformed_formulas[16_490..]),
            Err(CudaInputError::MalformedRational(_))
        ));
    }
}
