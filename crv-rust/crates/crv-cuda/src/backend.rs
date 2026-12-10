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
    HellyEventInput, HellyWindowQuery, MarshaledHellyBatch, eval_helly_queries_exact,
    marshal_helly_batch,
};
use crate::marshal::{
    MarshalError, marshal_partitioned_trace, marshal_single_trace,
    validate_partitioned_trace_inputs, validate_single_trace_inputs,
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

impl CpuSimBackend {
    pub fn new(block_dim: u32, bounds_mode: GpuBoundsMode) -> Self {
        Self {
            block_dim: block_dim.max(1),
            bounds_mode,
        }
    }

    fn compute_since_bounds(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> (Vec<u32>, Vec<u32>) {
        let n = batch.len();
        let mut lo_bounds = vec![0u32; n];
        let mut stop_bounds = vec![0u32; n];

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
                        let mut l = 0usize;
                        let mut r = local_i + 1;
                        while l < r {
                            let mid = l + (r - l) / 2;
                            let delta = u128_diff_nonneg(ti, batch.timestamp_at(seg_start + mid));
                            if interval.upper_ok(delta) {
                                r = mid;
                            } else {
                                l = mid + 1;
                            }
                        }
                        lo_bounds[seg_start + local_i] = (seg_start + l) as u32;

                        let mut l2 = 0usize;
                        let mut r2 = local_i + 1;
                        while l2 < r2 {
                            let mid = l2 + (r2 - l2) / 2;
                            let delta = u128_diff_nonneg(ti, batch.timestamp_at(seg_start + mid));
                            if !interval.lower_ok(delta) {
                                r2 = mid;
                            } else {
                                l2 = mid + 1;
                            }
                        }
                        stop_bounds[seg_start + local_i] = (seg_start + l2) as u32;
                    }
                }
                GpuBoundsMode::MergePath => {
                    let lo_ranks = if interval.has_right == 0 {
                        vec![0usize; len]
                    } else {
                        compute_segment_ranks_merge_path(
                            batch,
                            seg_start,
                            seg_end,
                            interval,
                            MergeBoundKind::SinceLo,
                            self.block_dim as usize,
                        )
                    };
                    let stop_ranks = compute_segment_ranks_merge_path(
                        batch,
                        seg_start,
                        seg_end,
                        interval,
                        MergeBoundKind::SinceStop,
                        self.block_dim as usize,
                    );
                    for local_i in 0..len {
                        lo_bounds[seg_start + local_i] =
                            (seg_start + lo_ranks[local_i].min(local_i + 1)) as u32;
                        stop_bounds[seg_start + local_i] =
                            (seg_start + stop_ranks[local_i].min(local_i + 1)) as u32;
                    }
                }
            }
        }
        (lo_bounds, stop_bounds)
    }

    fn compute_until_bounds(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> (Vec<u32>, Vec<u32>) {
        let n = batch.len();
        let mut lo_bounds = vec![0u32; n];
        let mut stop_bounds = vec![0u32; n];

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
                        let mut l = local_i;
                        let mut r = len;
                        while l < r {
                            let mid = l + (r - l) / 2;
                            let delta = u128_diff_nonneg(batch.timestamp_at(seg_start + mid), ti);
                            if interval.lower_ok(delta) {
                                r = mid;
                            } else {
                                l = mid + 1;
                            }
                        }
                        lo_bounds[seg_start + local_i] = (seg_start + l) as u32;

                        let mut l2 = local_i;
                        let mut r2 = len;
                        while l2 < r2 {
                            let mid = l2 + (r2 - l2) / 2;
                            let delta = u128_diff_nonneg(batch.timestamp_at(seg_start + mid), ti);
                            if !interval.upper_ok(delta) {
                                r2 = mid;
                            } else {
                                l2 = mid + 1;
                            }
                        }
                        stop_bounds[seg_start + local_i] = (seg_start + l2) as u32;
                    }
                }
                GpuBoundsMode::MergePath => {
                    let lo_ranks = compute_segment_ranks_merge_path(
                        batch,
                        seg_start,
                        seg_end,
                        interval,
                        MergeBoundKind::UntilLo,
                        self.block_dim as usize,
                    );
                    let stop_ranks = if interval.has_right == 0 {
                        vec![len; len]
                    } else {
                        compute_segment_ranks_merge_path(
                            batch,
                            seg_start,
                            seg_end,
                            interval,
                            MergeBoundKind::UntilStop,
                            self.block_dim as usize,
                        )
                    };
                    for local_i in 0..len {
                        lo_bounds[seg_start + local_i] =
                            (seg_start + lo_ranks[local_i].max(local_i)) as u32;
                        stop_bounds[seg_start + local_i] =
                            (seg_start + stop_ranks[local_i].max(local_i)) as u32;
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
        let (lo_bounds, stop_bounds) = self.compute_since_bounds(batch, interval);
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
            } else {
                seg_verdicts[t] = false;
            }
        }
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

    pub fn run_until_stages(&self, batch: &CsrTraceBatch, interval: IntervalGpu) -> StageBuffers {
        let n = batch.len();
        let (lo_bounds, stop_bounds) = self.compute_until_bounds(batch, interval);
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
            } else {
                seg_verdicts[t] = false;
            }
        }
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
        batch
            .validate()
            .map_err(|_| CudaFallbackReason::DeviceRuntimeFailure)?;
        Ok(self.run_since_stages(batch, interval).verdicts)
    }

    fn launch_segmented_until(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        batch
            .validate()
            .map_err(|_| CudaFallbackReason::DeviceRuntimeFailure)?;
        Ok(self.run_until_stages(batch, interval).verdicts)
    }

    fn launch_helly_queries(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
        batch
            .validate()
            .map_err(|_| CudaFallbackReason::DeviceRuntimeFailure)?;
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

/// Validated adaptive dispatcher returning `Err(CudaInputError)` on malformed inputs
/// and falling back deterministically to `crv-parallel` only on representable/resource limits.
#[derive(Debug, Clone)]
pub struct AdaptiveDispatcher<B: GpuTemporalBackend> {
    pub backend: B,
    pub min_batch_threshold: usize,
}

impl<B: GpuTemporalBackend> AdaptiveDispatcher<B> {
    pub fn new(backend: B, min_batch_threshold: usize) -> Self {
        Self {
            backend,
            min_batch_threshold,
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
        validate_single_trace_inputs(ts, theta, eta, interval)?;
        if !self.backend.is_hardware_available() {
            return Ok(self.cpu_fallback_single(
                ts,
                theta,
                eta,
                interval,
                is_until,
                CudaFallbackReason::HardwareUnavailable,
            ));
        }
        let n = ts.len();
        if n == 0 {
            return Ok((
                Vec::new(),
                DispatchStats {
                    target: self.backend.execution_target(),
                    trace_len: 0,
                    num_segments: Some(0),
                    phase_timings: None,
                },
            ));
        }
        if n < self.min_batch_threshold {
            return Ok(self.cpu_fallback_single(
                ts,
                theta,
                eta,
                interval,
                is_until,
                CudaFallbackReason::BelowGpuThreshold,
            ));
        }

        match marshal_single_trace(ts, theta, eta, interval) {
            Ok((batch, iv_gpu)) => {
                let res = if is_until {
                    self.backend.launch_segmented_until_timed(&batch, iv_gpu)
                } else {
                    self.backend.launch_segmented_since_timed(&batch, iv_gpu)
                };
                match res {
                    Ok((verdicts, timings)) => {
                        if verdicts.len() != n {
                            return Err(CudaInputError::InvalidBackendOutput(
                                "backend verdict length != orig_len",
                            ));
                        }
                        let target = self.backend.execution_target();
                        let phase_timings =
                            timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                        Ok((
                            verdicts,
                            DispatchStats {
                                target,
                                trace_len: n,
                                num_segments: Some(batch.num_segments()),
                                phase_timings,
                            },
                        ))
                    }
                    Err(reason) => Ok(self.cpu_fallback_single(
                        ts,
                        theta,
                        eta,
                        interval,
                        is_until,
                        reason,
                    )),
                }
            }
            Err(MarshalError::Input(err)) => Err(err),
            Err(MarshalError::Fallback(reason)) => Ok(self.cpu_fallback_single(
                ts,
                theta,
                eta,
                interval,
                is_until,
                reason,
            )),
        }
    }

    pub fn eval_partitioned(
        &self,
        trace: &PartitionedTrace,
        interval: &Interval,
        is_until: bool,
    ) -> Result<(Vec<bool>, DispatchStats), CudaInputError> {
        let segments = validate_partitioned_trace_inputs(
            &trace.keys,
            &trace.ts,
            &trace.theta,
            &trace.eta,
            interval,
        )?;
        if !self.backend.is_hardware_available() {
            return Ok(self.cpu_fallback_partitioned(
                trace,
                interval,
                is_until,
                Some(segments.len()),
                CudaFallbackReason::HardwareUnavailable,
            ));
        }
        let n = trace.ts.len();
        if n == 0 {
            return Ok((
                Vec::new(),
                DispatchStats {
                    target: self.backend.execution_target(),
                    trace_len: 0,
                    num_segments: Some(0),
                    phase_timings: None,
                },
            ));
        }
        if n < self.min_batch_threshold {
            return Ok(self.cpu_fallback_partitioned(
                trace,
                interval,
                is_until,
                Some(segments.len()),
                CudaFallbackReason::BelowGpuThreshold,
            ));
        }

        match marshal_partitioned_trace(
            &trace.keys,
            &trace.ts,
            &trace.theta,
            &trace.eta,
            interval,
        ) {
            Ok((batch, iv_gpu)) => {
                let num_segments = batch.num_segments();
                let res = if is_until {
                    self.backend.launch_segmented_until_timed(&batch, iv_gpu)
                } else {
                    self.backend.launch_segmented_since_timed(&batch, iv_gpu)
                };
                match res {
                    Ok((verdicts, timings)) => {
                        if verdicts.len() != n {
                            return Err(CudaInputError::InvalidBackendOutput(
                                "backend verdict length != orig_len",
                            ));
                        }
                        let target = self.backend.execution_target();
                        let phase_timings =
                            timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                        Ok((
                            verdicts,
                            DispatchStats {
                                target,
                                trace_len: n,
                                num_segments: Some(num_segments),
                                phase_timings,
                            },
                        ))
                    }
                    Err(reason) => Ok(self.cpu_fallback_partitioned(
                        trace,
                        interval,
                        is_until,
                        Some(num_segments),
                        reason,
                    )),
                }
            }
            Err(MarshalError::Input(err)) => Err(err),
            Err(MarshalError::Fallback(reason)) => Ok(self.cpu_fallback_partitioned(
                trace,
                interval,
                is_until,
                Some(segments.len()),
                reason,
            )),
        }
    }

    pub fn eval_helly_windows(
        &self,
        seg_offsets: &[usize],
        events: &[HellyEventInput],
        queries: &[HellyWindowQuery],
    ) -> Result<(Vec<(bool, bool)>, DispatchStats), CudaInputError> {
        let q_len = queries.len();
        if !self.backend.is_hardware_available() {
            let exact = eval_helly_queries_exact(seg_offsets, events, queries)?;
            return Ok((
                exact,
                DispatchStats {
                    target: ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable),
                    trace_len: events.len(),
                    num_segments: None,
                    phase_timings: None,
                },
            ));
        }
        if q_len == 0 {
            crate::helly::validate_helly_inputs(seg_offsets, events, queries)?;
            return Ok((
                Vec::new(),
                DispatchStats {
                    target: self.backend.execution_target(),
                    trace_len: events.len(),
                    num_segments: Some(seg_offsets.len().saturating_sub(1)),
                    phase_timings: None,
                },
            ));
        }
        if q_len < self.min_batch_threshold {
            let exact = eval_helly_queries_exact(seg_offsets, events, queries)?;
            return Ok((
                exact,
                DispatchStats {
                    target: ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold),
                    trace_len: events.len(),
                    num_segments: None,
                    phase_timings: None,
                },
            ));
        }

        match marshal_helly_batch(seg_offsets, events, queries) {
            Ok(batch) => match self.backend.launch_helly_queries_timed(&batch) {
                Ok((out, timings)) => {
                    if out.len() != q_len {
                        return Err(CudaInputError::InvalidBackendOutput(
                            "helly query output length mismatch",
                        ));
                    }
                    let target = self.backend.execution_target();
                    let phase_timings =
                        timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                    Ok((
                        out,
                        DispatchStats {
                            target,
                            trace_len: events.len(),
                            num_segments: Some(batch.seg_offsets().len().saturating_sub(1)),
                            phase_timings,
                        },
                    ))
                }
                Err(reason) => {
                    let exact = eval_helly_queries_exact(seg_offsets, events, queries)?;
                    Ok((
                        exact,
                        DispatchStats {
                            target: ExecutionTarget::CpuFallback(reason),
                            trace_len: events.len(),
                            num_segments: None,
                            phase_timings: None,
                        },
                    ))
                }
            },
            Err(MarshalError::Input(err)) => Err(err),
            Err(MarshalError::Fallback(reason)) => {
                let exact = eval_helly_queries_exact(seg_offsets, events, queries)?;
                Ok((
                    exact,
                    DispatchStats {
                        target: ExecutionTarget::CpuFallback(reason),
                        trace_len: events.len(),
                        num_segments: None,
                        phase_timings: None,
                    },
                ))
            }
        }
    }

    fn cpu_fallback_single(
        &self,
        ts: &[ExactRat],
        theta: &[bool],
        eta: &[bool],
        interval: &Interval,
        is_until: bool,
        reason: CudaFallbackReason,
    ) -> (Vec<bool>, DispatchStats) {
        let verdicts = if is_until {
            parallel_until_with_mode(ts, theta, eta, interval, ScanMode::MergeRank)
        } else {
            parallel_since_with_mode(ts, theta, eta, interval, ScanMode::MergeRank)
        };
        (
            verdicts,
            DispatchStats {
                target: ExecutionTarget::CpuFallback(reason),
                trace_len: ts.len(),
                num_segments: None,
                phase_timings: None,
            },
        )
    }

    fn cpu_fallback_partitioned(
        &self,
        trace: &PartitionedTrace,
        interval: &Interval,
        is_until: bool,
        num_segments: Option<usize>,
        reason: CudaFallbackReason,
    ) -> (Vec<bool>, DispatchStats) {
        let verdicts = parallel_partitioned_temporal(trace, interval, is_until, ScanMode::MergeRank);
        (
            verdicts,
            DispatchStats {
                target: ExecutionTarget::CpuFallback(reason),
                trace_len: trace.ts.len(),
                num_segments,
                phase_timings: None,
            },
        )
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

fn build_helly_profile_breakdown(
    t0: std::time::Instant,
    t1: std::time::Instant,
    t2: std::time::Instant,
    t3: std::time::Instant,
    stats: DispatchStats,
) -> HellyProfileBreakdown {
    let marshal_ns = t1.saturating_duration_since(t0).as_nanos();
    let ffi_ns = t2.saturating_duration_since(t1).as_nanos();
    let unpack_ns = t3.saturating_duration_since(t2).as_nanos();
    let total_ns = marshal_ns
        .saturating_add(ffi_ns)
        .saturating_add(unpack_ns);
    HellyProfileBreakdown {
        marshal_ns,
        ffi_ns,
        unpack_ns,
        total_ns,
        stats,
    }
}

impl<B: GpuTemporalBackend> AdaptiveDispatcher<B> {
    /// Profiles a single end-to-end Helly window evaluation using monotonic `Instant`
    /// checkpoints `t0 -> t1 -> t2 -> t3` so `marshal_ns + ffi_ns + unpack_ns == total_ns`
    /// within the same invocation.
    pub fn eval_helly_windows_profiled(
        &self,
        seg_offsets: &[usize],
        events: &[HellyEventInput],
        queries: &[HellyWindowQuery],
    ) -> Result<(Vec<bool>, HellyProfileBreakdown), String> {
        let t0 = std::time::Instant::now();
        let q_len = queries.len();

        if !self.backend.is_hardware_available() {
            let t1 = std::time::Instant::now();
            let exact = eval_helly_queries_exact(seg_offsets, events, queries)
                .map_err(|e| format!("{e:?}"))?;
            let t2 = std::time::Instant::now();
            let verdicts: Vec<bool> = exact.into_iter().map(|(sat, _)| sat).collect();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable),
                trace_len: events.len(),
                num_segments: None,
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((verdicts, build_helly_profile_breakdown(t0, t1, t2, t3, stats)));
        }

        if q_len == 0 {
            crate::helly::validate_helly_inputs(seg_offsets, events, queries)
                .map_err(|e| format!("{e:?}"))?;
            let t1 = std::time::Instant::now();
            let t2 = t1;
            let stats = DispatchStats {
                target: self.backend.execution_target(),
                trace_len: events.len(),
                num_segments: Some(seg_offsets.len().saturating_sub(1)),
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                Vec::new(),
                build_helly_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        if q_len < self.min_batch_threshold {
            let t1 = std::time::Instant::now();
            let exact = eval_helly_queries_exact(seg_offsets, events, queries)
                .map_err(|e| format!("{e:?}"))?;
            let t2 = std::time::Instant::now();
            let verdicts: Vec<bool> = exact.into_iter().map(|(sat, _)| sat).collect();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold),
                trace_len: events.len(),
                num_segments: None,
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((verdicts, build_helly_profile_breakdown(t0, t1, t2, t3, stats)));
        }

        match marshal_helly_batch(seg_offsets, events, queries) {
            Ok(batch) => {
                let t1 = std::time::Instant::now();
                match self.backend.launch_helly_queries_timed(&batch) {
                    Ok((out, timings)) => {
                        let t2 = std::time::Instant::now();
                        if out.len() != q_len {
                            return Err(format!(
                                "{:?}",
                                CudaInputError::InvalidBackendOutput(
                                    "helly query output length mismatch"
                                )
                            ));
                        }
                        let target = self.backend.execution_target();
                        let phase_timings =
                            timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                        let verdicts: Vec<bool> = out.into_iter().map(|(sat, _)| sat).collect();
                        let stats = DispatchStats {
                            target,
                            trace_len: events.len(),
                            num_segments: Some(batch.seg_offsets().len().saturating_sub(1)),
                            phase_timings,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((verdicts, build_helly_profile_breakdown(t0, t1, t2, t3, stats)))
                    }
                    Err(reason) => {
                        let exact = eval_helly_queries_exact(seg_offsets, events, queries)
                            .map_err(|e| format!("{e:?}"))?;
                        let t2 = std::time::Instant::now();
                        let verdicts: Vec<bool> = exact.into_iter().map(|(sat, _)| sat).collect();
                        let stats = DispatchStats {
                            target: ExecutionTarget::CpuFallback(reason),
                            trace_len: events.len(),
                            num_segments: None,
                            phase_timings: None,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((verdicts, build_helly_profile_breakdown(t0, t1, t2, t3, stats)))
                    }
                }
            }
            Err(MarshalError::Input(err)) => Err(format!("{err:?}")),
            Err(MarshalError::Fallback(reason)) => {
                let t1 = std::time::Instant::now();
                let exact = eval_helly_queries_exact(seg_offsets, events, queries)
                    .map_err(|e| format!("{e:?}"))?;
                let t2 = std::time::Instant::now();
                let verdicts: Vec<bool> = exact.into_iter().map(|(sat, _)| sat).collect();
                let stats = DispatchStats {
                    target: ExecutionTarget::CpuFallback(reason),
                    trace_len: events.len(),
                    num_segments: None,
                    phase_timings: None,
                };
                let t3 = std::time::Instant::now();
                Ok((verdicts, build_helly_profile_breakdown(t0, t1, t2, t3, stats)))
            }
        }
    }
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

fn phase_ns_from_checkpoints(
    t0: std::time::Instant,
    t1: std::time::Instant,
    t2: std::time::Instant,
    t3: std::time::Instant,
) -> (u128, u128, u128, u128) {
    let marshal_ns = t1.saturating_duration_since(t0).as_nanos();
    let ffi_ns = t2.saturating_duration_since(t1).as_nanos();
    let unpack_ns = t3.saturating_duration_since(t2).as_nanos();
    let total_ns = marshal_ns
        .saturating_add(ffi_ns)
        .saturating_add(unpack_ns);
    (marshal_ns, ffi_ns, unpack_ns, total_ns)
}

fn build_partitioned_profile_breakdown(
    t0: std::time::Instant,
    t1: std::time::Instant,
    t2: std::time::Instant,
    t3: std::time::Instant,
    stats: DispatchStats,
) -> PartitionedProfileBreakdown {
    let (marshal_ns, ffi_ns, unpack_ns, total_ns) = phase_ns_from_checkpoints(t0, t1, t2, t3);
    PartitionedProfileBreakdown {
        marshal_ns,
        ffi_ns,
        unpack_ns,
        total_ns,
        stats,
    }
}

fn build_single_trace_profile_breakdown(
    t0: std::time::Instant,
    t1: std::time::Instant,
    t2: std::time::Instant,
    t3: std::time::Instant,
    stats: DispatchStats,
) -> SingleTraceProfileBreakdown {
    let (marshal_ns, ffi_ns, unpack_ns, total_ns) = phase_ns_from_checkpoints(t0, t1, t2, t3);
    SingleTraceProfileBreakdown {
        marshal_ns,
        ffi_ns,
        unpack_ns,
        total_ns,
        stats,
    }
}

impl<B: GpuTemporalBackend> AdaptiveDispatcher<B> {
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

        if !self.backend.is_hardware_available() {
            let t1 = std::time::Instant::now();
            let verdicts = Self::run_cpu_single_scan(ts, theta, eta, interval, is_until);
            let t2 = std::time::Instant::now();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable),
                trace_len: n,
                num_segments: None,
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                verdicts,
                build_single_trace_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        if n == 0 {
            let t1 = std::time::Instant::now();
            let t2 = t1;
            let stats = DispatchStats {
                target: self.backend.execution_target(),
                trace_len: 0,
                num_segments: Some(0),
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                Vec::new(),
                build_single_trace_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        if n < self.min_batch_threshold {
            let t1 = std::time::Instant::now();
            let verdicts = Self::run_cpu_single_scan(ts, theta, eta, interval, is_until);
            let t2 = std::time::Instant::now();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold),
                trace_len: n,
                num_segments: None,
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                verdicts,
                build_single_trace_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        match marshal_single_trace(ts, theta, eta, interval) {
            Ok((batch, iv_gpu)) => {
                let num_segments = batch.num_segments();
                let t1 = std::time::Instant::now();
                let res = if is_until {
                    self.backend.launch_segmented_until_timed(&batch, iv_gpu)
                } else {
                    self.backend.launch_segmented_since_timed(&batch, iv_gpu)
                };
                match res {
                    Ok((verdicts, timings)) => {
                        let t2 = std::time::Instant::now();
                        if verdicts.len() != n {
                            return Err(CudaInputError::InvalidBackendOutput(
                                "backend verdict length != orig_len",
                            ));
                        }
                        let target = self.backend.execution_target();
                        let phase_timings =
                            timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                        let stats = DispatchStats {
                            target,
                            trace_len: n,
                            num_segments: Some(num_segments),
                            phase_timings,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((
                            verdicts,
                            build_single_trace_profile_breakdown(t0, t1, t2, t3, stats),
                        ))
                    }
                    Err(reason) => {
                        let verdicts = Self::run_cpu_single_scan(ts, theta, eta, interval, is_until);
                        let t2 = std::time::Instant::now();
                        let stats = DispatchStats {
                            target: ExecutionTarget::CpuFallback(reason),
                            trace_len: n,
                            num_segments: None,
                            phase_timings: None,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((
                            verdicts,
                            build_single_trace_profile_breakdown(t0, t1, t2, t3, stats),
                        ))
                    }
                }
            }
            Err(MarshalError::Input(e)) => Err(e),
            Err(MarshalError::Fallback(reason)) => {
                let t1 = std::time::Instant::now();
                let verdicts = Self::run_cpu_single_scan(ts, theta, eta, interval, is_until);
                let t2 = std::time::Instant::now();
                let stats = DispatchStats {
                    target: ExecutionTarget::CpuFallback(reason),
                    trace_len: n,
                    num_segments: None,
                    phase_timings: None,
                };
                let t3 = std::time::Instant::now();
                Ok((
                    verdicts,
                    build_single_trace_profile_breakdown(t0, t1, t2, t3, stats),
                ))
            }
        }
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
        let segments = validate_partitioned_trace_inputs(
            &trace.keys,
            &trace.ts,
            &trace.theta,
            &trace.eta,
            interval,
        )?;
        let n = trace.ts.len();

        if !self.backend.is_hardware_available() {
            let t1 = std::time::Instant::now();
            let verdicts =
                parallel_partitioned_temporal(trace, interval, is_until, ScanMode::MergeRank);
            let t2 = std::time::Instant::now();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable),
                trace_len: n,
                num_segments: Some(segments.len()),
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                verdicts,
                build_partitioned_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        if n == 0 {
            let t1 = std::time::Instant::now();
            let t2 = t1;
            let stats = DispatchStats {
                target: self.backend.execution_target(),
                trace_len: 0,
                num_segments: Some(0),
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                Vec::new(),
                build_partitioned_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        if n < self.min_batch_threshold {
            let t1 = std::time::Instant::now();
            let verdicts =
                parallel_partitioned_temporal(trace, interval, is_until, ScanMode::MergeRank);
            let t2 = std::time::Instant::now();
            let stats = DispatchStats {
                target: ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold),
                trace_len: n,
                num_segments: Some(segments.len()),
                phase_timings: None,
            };
            let t3 = std::time::Instant::now();
            return Ok((
                verdicts,
                build_partitioned_profile_breakdown(t0, t1, t2, t3, stats),
            ));
        }

        match marshal_partitioned_trace(
            &trace.keys,
            &trace.ts,
            &trace.theta,
            &trace.eta,
            interval,
        ) {
            Ok((batch, iv_gpu)) => {
                let num_segments = batch.num_segments();
                let t1 = std::time::Instant::now();
                let res = if is_until {
                    self.backend.launch_segmented_until_timed(&batch, iv_gpu)
                } else {
                    self.backend.launch_segmented_since_timed(&batch, iv_gpu)
                };
                match res {
                    Ok((verdicts, timings)) => {
                        let t2 = std::time::Instant::now();
                        if verdicts.len() != n {
                            return Err(CudaInputError::InvalidBackendOutput(
                                "backend verdict length != orig_len",
                            ));
                        }
                        let target = self.backend.execution_target();
                        let phase_timings =
                            timings.filter(|_| matches!(target, ExecutionTarget::CudaHardware));
                        let stats = DispatchStats {
                            target,
                            trace_len: n,
                            num_segments: Some(num_segments),
                            phase_timings,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((
                            verdicts,
                            build_partitioned_profile_breakdown(t0, t1, t2, t3, stats),
                        ))
                    }
                    Err(reason) => {
                        let verdicts = parallel_partitioned_temporal(
                            trace,
                            interval,
                            is_until,
                            ScanMode::MergeRank,
                        );
                        let t2 = std::time::Instant::now();
                        let stats = DispatchStats {
                            target: ExecutionTarget::CpuFallback(reason),
                            trace_len: n,
                            num_segments: Some(num_segments),
                            phase_timings: None,
                        };
                        let t3 = std::time::Instant::now();
                        Ok((
                            verdicts,
                            build_partitioned_profile_breakdown(t0, t1, t2, t3, stats),
                        ))
                    }
                }
            }
            Err(MarshalError::Input(e)) => Err(e),
            Err(MarshalError::Fallback(reason)) => {
                let t1 = std::time::Instant::now();
                let verdicts =
                    parallel_partitioned_temporal(trace, interval, is_until, ScanMode::MergeRank);
                let t2 = std::time::Instant::now();
                let stats = DispatchStats {
                    target: ExecutionTarget::CpuFallback(reason),
                    trace_len: n,
                    num_segments: Some(segments.len()),
                    phase_timings: None,
                };
                let t3 = std::time::Instant::now();
                Ok((
                    verdicts,
                    build_partitioned_profile_breakdown(t0, t1, t2, t3, stats),
                ))
            }
        }
    }
}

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
