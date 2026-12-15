//! Thin in-process C ABI FFI bridge linking `crv-cuda/cuda/crv_kernels.cu`.
//!
//! This is the SOLE crate in the `crv-rust` workspace exempted from `#![forbid(unsafe_code)]`.
//! All other workspace crates remain 100% Safe Rust.

#![deny(unsafe_op_in_unsafe_fn)]

use std::ffi::{CStr, c_char, c_int};
use std::mem::{align_of, offset_of, size_of};
use std::ptr::{self, NonNull};
use std::sync::Mutex;

use crv_cuda::{
    CsrTraceBatch, CudaFallbackReason, CudaPhaseTimings, ExcludedEntryGpu, ExecutionTarget,
    GpuBoundsMode, GpuTemporalBackend, HellyBoundGpu, HellyMonoidGpu, HellyWindowQueryGpu, I128Gpu,
    IntervalGpu, MarshaledHellyBatch, U128Gpu,
};

use crv_cuda::nra_filter::{GpuNraFilterBackend, MarshaledNraFilterBatch, NraFilterVerdict};

const CRV_CUDA_OK: c_int = 0;
#[cfg(all(test, not(crv_nvcc_linked)))]
const CRV_CUDA_ERR_INVALID_ARG: c_int = 1;
const CRV_CUDA_ERR_NO_DEVICE: c_int = 2;

const DEFAULT_WORKSPACE_SOFT_CAP_BYTES: usize = 512usize << 20;
const DEFAULT_MAX_POOLED_WORKSPACES: usize = 32;

#[repr(C)]
#[derive(Debug, Clone, Copy, Default)]
struct RawCudaPhaseTimings {
    h2d_ms: f32,
    kernel_ms: f32,
    d2h_ms: f32,
    valid: u8,
    _pad: [u8; 3],
}

const _: () = {
    assert!(size_of::<I128Gpu>() == 16 && align_of::<I128Gpu>() == 8);
    assert!(offset_of!(I128Gpu, lo) == 0 && offset_of!(I128Gpu, hi) == 8);

    assert!(size_of::<U128Gpu>() == 16 && align_of::<U128Gpu>() == 8);
    assert!(offset_of!(U128Gpu, lo) == 0 && offset_of!(U128Gpu, hi) == 8);

    assert!(size_of::<IntervalGpu>() == 40 && align_of::<IntervalGpu>() == 8);
    assert!(offset_of!(IntervalGpu, left) == 0 && offset_of!(IntervalGpu, right) == 16);
    assert!(offset_of!(IntervalGpu, has_right) == 32);
    assert!(offset_of!(IntervalGpu, left_open) == 33);
    assert!(offset_of!(IntervalGpu, right_open) == 34);
    assert!(offset_of!(IntervalGpu, _pad) == 35);

    assert!(size_of::<HellyBoundGpu>() == 24 && align_of::<HellyBoundGpu>() == 8);
    assert!(size_of::<HellyMonoidGpu>() == 56 && align_of::<HellyMonoidGpu>() == 8);

    assert!(size_of::<HellyWindowQueryGpu>() == 16 && align_of::<HellyWindowQueryGpu>() == 4);
    assert!(size_of::<ExcludedEntryGpu>() == 24 && align_of::<ExcludedEntryGpu>() == 8);

    assert!(size_of::<RawCudaPhaseTimings>() == 16 && align_of::<RawCudaPhaseTimings>() == 4);
    assert!(offset_of!(RawCudaPhaseTimings, h2d_ms) == 0);
    assert!(offset_of!(RawCudaPhaseTimings, kernel_ms) == 4);
    assert!(offset_of!(RawCudaPhaseTimings, d2h_ms) == 8);
    assert!(offset_of!(RawCudaPhaseTimings, valid) == 12);
    assert!(offset_of!(RawCudaPhaseTimings, _pad) == 13);
};

#[repr(C)]
struct RawNraFilterBatch {
    formula_count: u64,
    node_count: u64,
    poly_count: u64,
    coeff_count: u64,
    h_formula_node_offsets: *const u32,
    h_node_kinds: *const u8,
    h_node_op_or_val: *const u8,
    h_node_lhs_or_poly: *const u32,
    h_node_rhs: *const u32,
    h_poly_coeff_offsets: *const u32,
    h_poly_coeff_lo: *const f64,
    h_poly_coeff_hi: *const f64,
    h_cauchy_bounds: *const f64,
    h_tail_true_flags: *const u8,
    grid_cells: u32,
    _pad: [u8; 4],
}

const _: () = {
    assert!(size_of::<RawNraFilterBatch>() == 120 && align_of::<RawNraFilterBatch>() == 8);
    assert!(offset_of!(RawNraFilterBatch, formula_count) == 0);
    assert!(offset_of!(RawNraFilterBatch, node_count) == 8);
    assert!(offset_of!(RawNraFilterBatch, poly_count) == 16);
    assert!(offset_of!(RawNraFilterBatch, coeff_count) == 24);
    assert!(offset_of!(RawNraFilterBatch, h_formula_node_offsets) == 32);
    assert!(offset_of!(RawNraFilterBatch, h_node_kinds) == 40);
    assert!(offset_of!(RawNraFilterBatch, h_node_op_or_val) == 48);
    assert!(offset_of!(RawNraFilterBatch, h_node_lhs_or_poly) == 56);
    assert!(offset_of!(RawNraFilterBatch, h_node_rhs) == 64);
    assert!(offset_of!(RawNraFilterBatch, h_poly_coeff_offsets) == 72);
    assert!(offset_of!(RawNraFilterBatch, h_poly_coeff_lo) == 80);
    assert!(offset_of!(RawNraFilterBatch, h_poly_coeff_hi) == 88);
    assert!(offset_of!(RawNraFilterBatch, h_cauchy_bounds) == 96);
    assert!(offset_of!(RawNraFilterBatch, h_tail_true_flags) == 104);
    assert!(offset_of!(RawNraFilterBatch, grid_cells) == 112);
    assert!(offset_of!(RawNraFilterBatch, _pad) == 116);
};

#[repr(C)]
struct RawCudaWorkspace {
    _private: [u8; 0],
}

unsafe extern "C" {
    #[cfg(all(test, not(crv_nvcc_linked)))]
    fn crv_cuda_filter_nra_csr_timed(
        batch: *const RawNraFilterBatch,
        h_out_verdicts: *mut u8,
        out_timings: *mut RawCudaPhaseTimings,
    ) -> c_int;
    fn crv_cuda_filter_nra_csr_ws(
        ws: *mut RawCudaWorkspace,
        batch: *const RawNraFilterBatch,
        h_out_verdicts: *mut u8,
        prevalidated: c_int,
        out_timings: *mut RawCudaPhaseTimings,
    ) -> c_int;
    fn crv_cuda_is_available() -> c_int;
    fn crv_cuda_device_name(out_buf: *mut c_char, buf_cap: usize) -> c_int;
    fn crv_cuda_workspace_create(out_ws: *mut *mut RawCudaWorkspace) -> c_int;
    fn crv_cuda_workspace_destroy(ws: *mut RawCudaWorkspace);
    fn crv_cuda_workspace_shrink_to_fit(ws: *mut RawCudaWorkspace, soft_cap_bytes: usize) -> c_int;
    fn crv_cuda_eval_temporal_csr_ws(
        ws: *mut RawCudaWorkspace,
        n: u64,
        num_segments: u64,
        h_ts_lo: *const u64,
        h_ts_hi: *const i64,
        h_flags: *const u8,
        h_seg_offsets: *const u32,
        h_seg_ids: *const u32,
        h_orig_indices: *const u32,
        interval: IntervalGpu,
        is_until: c_int,
        use_merge_path: c_int,
        h_out_verdicts: *mut u8,
        prevalidated: c_int,
        out_timings: *mut RawCudaPhaseTimings,
    ) -> c_int;
    fn crv_cuda_eval_helly_csr_ws(
        ws: *mut RawCudaWorkspace,
        num_events: u64,
        num_segments: u64,
        num_excl: u64,
        num_queries: u64,
        h_seg_offsets: *const u32,
        h_event_monoids: *const HellyMonoidGpu,
        h_excluded_sorted: *const ExcludedEntryGpu,
        h_queries: *const HellyWindowQueryGpu,
        h_out_sat: *mut u8,
        h_out_scanned: *mut u8,
        prevalidated: c_int,
        out_timings: *mut RawCudaPhaseTimings,
    ) -> c_int;
    #[cfg(all(test, not(crv_nvcc_linked)))]
    fn crv_cuda_eval_temporal_csr_timed(
        n: u64,
        num_segments: u64,
        h_ts_lo: *const u64,
        h_ts_hi: *const i64,
        h_flags: *const u8,
        h_seg_offsets: *const u32,
        h_seg_ids: *const u32,
        h_orig_indices: *const u32,
        interval: IntervalGpu,
        is_until: c_int,
        use_merge_path: c_int,
        h_out_verdicts: *mut u8,
        out_timings: *mut RawCudaPhaseTimings,
    ) -> c_int;
    #[cfg(all(test, not(crv_nvcc_linked)))]
    fn crv_cuda_eval_helly_csr_timed(
        num_events: u64,
        num_segments: u64,
        num_excl: u64,
        num_queries: u64,
        h_seg_offsets: *const u32,
        h_event_monoids: *const HellyMonoidGpu,
        h_excluded_sorted: *const ExcludedEntryGpu,
        h_queries: *const HellyWindowQueryGpu,
        h_out_sat: *mut u8,
        h_out_scanned: *mut u8,
        out_timings: *mut RawCudaPhaseTimings,
    ) -> c_int;
    #[cfg(test)]
    fn crv_helly_event_locate(
        event_idx: u64,
        num_segments: u64,
        seg_offsets: *const u32,
        out_seg_id: *mut u32,
        out_local_idx: *mut u32,
        out_seg_len: *mut u32,
    ) -> c_int;
    #[cfg(test)]
    fn crv_helly_build_level_offsets(
        num_long_segs: u64,
        long_segs: *const u32,
        seg_offsets: *const u32,
        level_start: u32,
        out_level_off: *mut u64,
    ) -> u64;
    #[cfg(test)]
    fn crv_helly_level_locate(
        tid: u64,
        num_long_segs: u64,
        level_off: *const u64,
        long_segs: *const u32,
        level_start: u32,
        out_seg_id: *mut u32,
        out_node_idx: *mut u32,
    ) -> c_int;
    #[cfg(test)]
    fn crv_mp_build_tile_offsets(
        num_segments: u64,
        seg_offsets: *const u32,
        tile_size: u64,
        out_tile_seg_off: *mut u64,
    ) -> u64;
    #[cfg(test)]
    fn crv_mp_tile_locate(
        tile_id: u64,
        num_segments: u64,
        tile_seg_off: *const u64,
        out_seg_id: *mut u32,
        out_local_tile: *mut u64,
    ) -> c_int;
    #[cfg(test)]
    fn crv_mp_eval_tile_host(
        s_start: u32,
        m: u32,
        tile_id: u64,
        tile_size: u64,
        ts_lo: *const u64,
        ts_hi: *const i64,
        iv: IntervalGpu,
        kind: c_int,
        is_until: c_int,
        out_bounds: *mut u32,
    ) -> c_int;
    #[cfg(test)]
    fn crv_ws_next_capacity(cur_cap: usize, needed_bytes: usize, out_cap: *mut usize) -> c_int;
    #[cfg(test)]
    fn crv_ws_select_shrink_victim(
        num_slots: usize,
        slot_caps: *const usize,
        soft_cap_bytes: usize,
        out_total_bytes: *mut usize,
    ) -> usize;
}

trait PooledWorkspace: Sized {
    fn create() -> Result<Self, CudaFallbackReason>;
    fn shrink_to_fit(&mut self, soft_cap_bytes: usize) -> Result<(), CudaFallbackReason>;
}

struct WorkspaceHandle {
    ptr: NonNull<RawCudaWorkspace>,
}

// SAFETY: `crv_cuda_workspace_t` holds only CUDA stream/event/device/pinned allocations
// without thread-local affinity; each checked-out handle is exclusively borrowed by one caller
// at a time and synchronized on return before entering the `Mutex` pool.
unsafe impl Send for WorkspaceHandle {}

impl WorkspaceHandle {
    #[inline]
    fn as_mut_ptr(&mut self) -> *mut RawCudaWorkspace {
        self.ptr.as_ptr()
    }
}

impl PooledWorkspace for WorkspaceHandle {
    fn create() -> Result<Self, CudaFallbackReason> {
        let mut raw: *mut RawCudaWorkspace = ptr::null_mut();
        // SAFETY: `raw` is a valid aligned out-pointer for `crv_cuda_workspace_create`.
        let status = unsafe { crv_cuda_workspace_create(&mut raw) };
        if status != CRV_CUDA_OK {
            return Err(status_to_fallback(status));
        }
        NonNull::new(raw)
            .map(|ptr| Self { ptr })
            .ok_or(CudaFallbackReason::DeviceRuntimeFailure)
    }

    fn shrink_to_fit(&mut self, soft_cap_bytes: usize) -> Result<(), CudaFallbackReason> {
        // SAFETY: `self.ptr` is an exclusively owned valid workspace handle.
        let status =
            unsafe { crv_cuda_workspace_shrink_to_fit(self.ptr.as_ptr(), soft_cap_bytes) };
        if status == CRV_CUDA_OK {
            Ok(())
        } else {
            Err(status_to_fallback(status))
        }
    }
}

impl Drop for WorkspaceHandle {
    fn drop(&mut self) {
        // SAFETY: `self.ptr` was allocated by `crv_cuda_workspace_create` and is destroyed once.
        unsafe { crv_cuda_workspace_destroy(self.ptr.as_ptr()) };
    }
}

struct WorkspacePool<W: PooledWorkspace> {
    pool: Mutex<Vec<W>>,
    soft_cap_bytes: usize,
    max_cached: usize,
}

impl<W: PooledWorkspace> WorkspacePool<W> {
    const fn new(soft_cap_bytes: usize, max_cached: usize) -> Self {
        Self {
            pool: Mutex::new(Vec::new()),
            soft_cap_bytes,
            max_cached,
        }
    }

    fn checkout(&self) -> Result<WorkspaceLease<'_, W>, CudaFallbackReason> {
        let cached = {
            let mut guard = self.pool.lock().unwrap_or_else(|e| e.into_inner());
            guard.pop()
        };
        let ws = match cached {
            Some(ws) => ws,
            None => W::create()?,
        };
        Ok(WorkspaceLease {
            pool: self,
            ws: Some(ws),
            healthy: true,
        })
    }

    fn checkin(&self, mut ws: W, healthy: bool) {
        if !healthy || ws.shrink_to_fit(self.soft_cap_bytes).is_err() {
            drop(ws);
            return;
        }
        let mut guard = self.pool.lock().unwrap_or_else(|e| e.into_inner());
        if guard.len() < self.max_cached {
            guard.push(ws);
        } else {
            drop(guard);
            drop(ws);
        }
    }

    fn clear(&self) {
        let drained = {
            let mut guard = self.pool.lock().unwrap_or_else(|e| e.into_inner());
            std::mem::take(&mut *guard)
        };
        drop(drained);
    }

    #[cfg(test)]
    fn cached_len(&self) -> usize {
        self.pool.lock().unwrap_or_else(|e| e.into_inner()).len()
    }
}

struct WorkspaceLease<'a, W: PooledWorkspace> {
    pool: &'a WorkspacePool<W>,
    ws: Option<W>,
    healthy: bool,
}

impl<W: PooledWorkspace> WorkspaceLease<'_, W> {
    #[inline]
    fn get_mut(&mut self) -> &mut W {
        self.ws.as_mut().expect("workspace lease still active")
    }

    #[inline]
    fn mark_unhealthy(&mut self) {
        self.healthy = false;
    }
}

impl<W: PooledWorkspace> Drop for WorkspaceLease<'_, W> {
    fn drop(&mut self) {
        if let Some(ws) = self.ws.take() {
            let healthy = self.healthy && !std::thread::panicking();
            self.pool.checkin(ws, healthy);
        }
    }
}

static GLOBAL_WORKSPACE_POOL: WorkspacePool<WorkspaceHandle> = WorkspacePool::new(
    DEFAULT_WORKSPACE_SOFT_CAP_BYTES,
    DEFAULT_MAX_POOLED_WORKSPACES,
);

/// Release all cached persistent CUDA workspaces held by the process-wide pool.
pub fn clear_cuda_workspace_pool() {
    GLOBAL_WORKSPACE_POOL.clear();
}

#[inline]
pub const fn is_nvcc_linked() -> bool {
    cfg!(crv_nvcc_linked)
}

pub fn cuda_hardware_available() -> bool {
    if !is_nvcc_linked() {
        return false;
    }
    // SAFETY: `crv_cuda_is_available` takes no pointers and performs only `cudaGetDeviceCount`.
    unsafe { crv_cuda_is_available() != 0 }
}

pub fn cuda_device_name() -> Option<String> {
    if !is_nvcc_linked() {
        return None;
    }
    let mut buf = [0u8; 256];
    // SAFETY: `buf` is valid for `buf.len()` writable bytes and `crv_cuda_device_name`
    // always NUL-terminates within `buf_cap`.
    let status = unsafe { crv_cuda_device_name(buf.as_mut_ptr().cast::<c_char>(), buf.len()) };
    if status != CRV_CUDA_OK {
        return None;
    }
    CStr::from_bytes_until_nul(&buf)
        .ok()
        .and_then(|s| s.to_str().ok())
        .map(str::to_owned)
}

#[inline]
fn status_to_fallback(status: c_int) -> CudaFallbackReason {
    if status == CRV_CUDA_ERR_NO_DEVICE {
        CudaFallbackReason::HardwareUnavailable
    } else {
        CudaFallbackReason::DeviceRuntimeFailure
    }
}

/// Real GPU backend implementing `crv_cuda::GpuTemporalBackend` via in-process C ABI calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CudaHardwareBackend {
    pub bounds_mode: GpuBoundsMode,
}

impl Default for CudaHardwareBackend {
    fn default() -> Self {
        Self {
            bounds_mode: GpuBoundsMode::BinarySearch,
        }
    }
}

#[inline]
fn raw_timings_to_opt(raw: RawCudaPhaseTimings) -> Option<CudaPhaseTimings> {
    if raw.valid != 0 {
        Some(CudaPhaseTimings {
            h2d_ms: raw.h2d_ms as f64,
            kernel_ms: raw.kernel_ms as f64,
            d2h_ms: raw.d2h_ms as f64,
        })
    } else {
        None
    }
}

impl CudaHardwareBackend {
    pub const fn new(bounds_mode: GpuBoundsMode) -> Self {
        Self { bounds_mode }
    }

    fn launch_segmented_temporal_timed(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
        is_until: bool,
    ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        debug_assert!(batch.validate().is_ok());
        if !self.is_hardware_available() {
            return Err(CudaFallbackReason::HardwareUnavailable);
        }
        let n = batch.len();
        if n == 0 {
            return Ok((Vec::new(), None));
        }
        let mut lease = GLOBAL_WORKSPACE_POOL.checkout()?;
        let mut out = vec![0u8; n];
        let use_merge_path = c_int::from(self.bounds_mode == GpuBoundsMode::MergePath);
        let mut raw_timings = RawCudaPhaseTimings::default();

        // SAFETY: `CsrTraceBatch` enforces matching column lengths `n`, `seg_offsets.len() == num_segments + 1`,
        // and `out.len() == n`. All pointers remain valid and unmodified/exclusively written during the call,
        // `lease` exclusively owns a valid workspace, and `raw_timings` is an exclusively borrowed initialized struct.
        let status = unsafe {
            crv_cuda_eval_temporal_csr_ws(
                lease.get_mut().as_mut_ptr(),
                n as u64,
                batch.num_segments() as u64,
                batch.ts_lo().as_ptr(),
                batch.ts_hi().as_ptr(),
                batch.flags().as_ptr(),
                batch.seg_offsets().as_ptr(),
                batch.seg_ids().as_ptr(),
                batch.orig_indices().as_ptr(),
                interval,
                c_int::from(is_until),
                use_merge_path,
                out.as_mut_ptr(),
                1,
                &mut raw_timings,
            )
        };
        if status == CRV_CUDA_OK {
            Ok((
                out.into_iter().map(|b| b != 0).collect(),
                raw_timings_to_opt(raw_timings),
            ))
        } else {
            lease.mark_unhealthy();
            Err(status_to_fallback(status))
        }
    }
}

impl GpuTemporalBackend for CudaHardwareBackend {
    fn backend_name(&self) -> &'static str {
        match self.bounds_mode {
            GpuBoundsMode::BinarySearch => "cuda-hw-bsearch",
            GpuBoundsMode::MergePath => "cuda-hw-merge",
        }
    }

    fn execution_target(&self) -> ExecutionTarget {
        ExecutionTarget::CudaHardware
    }

    fn is_hardware_available(&self) -> bool {
        cuda_hardware_available()
    }

    fn launch_segmented_since(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        self.launch_segmented_temporal_timed(batch, interval, false)
            .map(|(v, _)| v)
    }

    fn launch_segmented_until(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        self.launch_segmented_temporal_timed(batch, interval, true)
            .map(|(v, _)| v)
    }

    fn launch_helly_queries(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
        self.launch_helly_queries_timed(batch).map(|(v, _)| v)
    }

    fn launch_segmented_since_timed(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        self.launch_segmented_temporal_timed(batch, interval, false)
    }

    fn launch_segmented_until_timed(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        self.launch_segmented_temporal_timed(batch, interval, true)
    }

    fn launch_helly_queries_timed(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        debug_assert!(batch.validate().is_ok());
        if !self.is_hardware_available() {
            return Err(CudaFallbackReason::HardwareUnavailable);
        }
        let queries = batch.queries();
        let num_queries = queries.len();
        if num_queries == 0 {
            return Ok((Vec::new(), None));
        }
        let seg_offsets = batch.seg_offsets();
        let event_monoids = batch.event_monoids();
        let excluded_sorted = batch.excluded_sorted();
        let num_events = event_monoids.len();
        let num_segments = seg_offsets.len().saturating_sub(1);
        let event_ptr = if num_events == 0 {
            ptr::null()
        } else {
            event_monoids.as_ptr()
        };
        let excl_ptr = if excluded_sorted.is_empty() {
            ptr::null()
        } else {
            excluded_sorted.as_ptr()
        };
        let mut lease = GLOBAL_WORKSPACE_POOL.checkout()?;
        let mut out_sat = vec![0u8; num_queries];
        let mut out_scanned = vec![0u8; num_queries];
        let mut raw_timings = RawCudaPhaseTimings::default();

        // SAFETY: `batch.validate()` verified `seg_offsets` starts at 0, ends at `num_events`,
        // is non-decreasing with per-segment length `<= u32::MAX / 2`, and all queries/exclusions
        // are in bounds; `event_ptr` and `excl_ptr` are NULL iff their element counts are 0,
        // `lease` exclusively owns a valid workspace, and `raw_timings` is an exclusively borrowed initialized struct.
        let status = unsafe {
            crv_cuda_eval_helly_csr_ws(
                lease.get_mut().as_mut_ptr(),
                num_events as u64,
                num_segments as u64,
                excluded_sorted.len() as u64,
                num_queries as u64,
                seg_offsets.as_ptr(),
                event_ptr,
                excl_ptr,
                queries.as_ptr(),
                out_sat.as_mut_ptr(),
                out_scanned.as_mut_ptr(),
                1,
                &mut raw_timings,
            )
        };
        if status == CRV_CUDA_OK {
            Ok((
                out_sat
                    .into_iter()
                    .zip(out_scanned)
                    .map(|(s, sc)| (s != 0, sc != 0))
                    .collect(),
                raw_timings_to_opt(raw_timings),
            ))
        } else {
            lease.mark_unhealthy();
            Err(status_to_fallback(status))
        }
    }
}

fn ptr_or_null<T>(slice: &[T]) -> *const T {
    if slice.is_empty() {
        ptr::null()
    } else {
        slice.as_ptr()
    }
}

impl GpuNraFilterBackend for CudaHardwareBackend {
    fn filter_backend_name(&self) -> &'static str {
        "cuda-hw-nra-filter"
    }

    fn filter_execution_target(&self) -> ExecutionTarget {
        ExecutionTarget::CudaHardware
    }

    fn is_nra_filter_hardware_available(&self) -> bool {
        cuda_hardware_available()
    }

    fn launch_nra_filter_batch(
        &self,
        batch: &MarshaledNraFilterBatch,
    ) -> Result<Vec<NraFilterVerdict>, CudaFallbackReason> {
        self.launch_nra_filter_batch_timed(batch)
            .map(|(out, _)| out)
    }

    fn launch_nra_filter_batch_timed(
        &self,
        batch: &MarshaledNraFilterBatch,
    ) -> Result<(Vec<NraFilterVerdict>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        if !self.is_nra_filter_hardware_available() {
            return Err(CudaFallbackReason::HardwareUnavailable);
        }
        let count = batch.formula_count();
        if count == 0 {
            return Ok((Vec::new(), None));
        }

        let raw_batch = RawNraFilterBatch {
            formula_count: count as u64,
            node_count: batch.node_count() as u64,
            poly_count: batch.poly_count() as u64,
            coeff_count: batch.poly_coeff_lo().len() as u64,
            h_formula_node_offsets: ptr_or_null(batch.formula_node_offsets()),
            h_node_kinds: ptr_or_null(batch.node_kinds()),
            h_node_op_or_val: ptr_or_null(batch.node_op_or_val()),
            h_node_lhs_or_poly: ptr_or_null(batch.node_lhs_or_poly()),
            h_node_rhs: ptr_or_null(batch.node_rhs()),
            h_poly_coeff_offsets: ptr_or_null(batch.poly_coeff_offsets()),
            h_poly_coeff_lo: ptr_or_null(batch.poly_coeff_lo()),
            h_poly_coeff_hi: ptr_or_null(batch.poly_coeff_hi()),
            h_cauchy_bounds: ptr_or_null(batch.cauchy_bounds()),
            h_tail_true_flags: ptr_or_null(batch.tail_true_flags()),
            grid_cells: batch.grid_cells(),
            _pad: [0; 4],
        };
        let mut lease = GLOBAL_WORKSPACE_POOL.checkout()?;
        let mut out = vec![NraFilterVerdict::Unknown as u8; count];
        let mut timings = RawCudaPhaseTimings::default();
        // SAFETY: MarshaledNraFilterBatch construction validates all input column lengths.
        // These slices outlive the synchronous C call, `lease` exclusively owns a valid
        // workspace, and `timings` is an exclusively borrowed initialized struct.
        let status = unsafe {
            crv_cuda_filter_nra_csr_ws(
                lease.get_mut().as_mut_ptr(),
                &raw_batch,
                out.as_mut_ptr(),
                1,
                &mut timings,
            )
        };
        if status != CRV_CUDA_OK {
            lease.mark_unhealthy();
            return Err(status_to_fallback(status));
        }
        let verdicts = out
            .into_iter()
            .map(|value| match value {
                0 => Ok(NraFilterVerdict::DefiniteFalse),
                1 => Ok(NraFilterVerdict::Unknown),
                2 => Ok(NraFilterVerdict::DefiniteTrue),
                _ => Err(CudaFallbackReason::DeviceRuntimeFailure),
            })
            .collect::<Result<_, _>>()?;
        Ok((verdicts, raw_timings_to_opt(timings)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crv_cuda::nra_filter::{decide_nra_batch_with_filter, marshal_nra_filter_batch};

    #[test]
    fn nra_route_empty_batch_and_no_device_fallback() {
        let backend = CudaHardwareBackend::default();
        let batch = marshal_nra_filter_batch(&[], 1).unwrap();
        assert_eq!(
            backend.filter_execution_target(),
            ExecutionTarget::CudaHardware
        );
        if backend.is_nra_filter_hardware_available() {
            assert_eq!(
                backend.launch_nra_filter_batch_timed(&batch),
                Ok((vec![], None))
            );
        } else {
            assert_eq!(
                backend.launch_nra_filter_batch(&batch),
                Err(CudaFallbackReason::HardwareUnavailable)
            );
            let (out, stats) = decide_nra_batch_with_filter(&backend, &[], 1, 0).unwrap();
            assert!(out.is_empty());
            assert_eq!(
                stats.target,
                ExecutionTarget::CpuFallback(CudaFallbackReason::HardwareUnavailable)
            );
            assert_eq!(stats.phase_timings, None);
        }
    }

    #[test]
    fn nra_guard_batch_uses_device_or_reports_unavailability() {
        use crv_cuda::nra_filter::{NRA_NODE_GUARD_FALSE, NRA_NODE_GUARD_TRUE, NRA_TAIL_POS_TRUE};

        let batch = MarshaledNraFilterBatch::try_new(
            vec![0, 1, 2],
            vec![NRA_NODE_GUARD_FALSE, NRA_NODE_GUARD_TRUE],
            vec![0, 0],
            vec![0, 0],
            vec![0, 0],
            vec![0],
            vec![],
            vec![],
            vec![1.0, 1.0],
            vec![0, NRA_TAIL_POS_TRUE],
            1,
        )
        .unwrap();
        let backend = CudaHardwareBackend::default();
        let result = backend.launch_nra_filter_batch_timed(&batch);
        if backend.is_nra_filter_hardware_available() {
            let (verdicts, timings) = result.unwrap();
            assert_eq!(
                verdicts,
                [
                    NraFilterVerdict::DefiniteFalse,
                    NraFilterVerdict::DefiniteTrue
                ]
            );
            assert!(timings.is_some());
        } else {
            assert_eq!(result, Err(CudaFallbackReason::HardwareUnavailable));
        }
    }

    #[cfg(not(crv_nvcc_linked))]
    #[test]
    fn nra_host_stub_clears_phase_timings() {
        let mut timings = RawCudaPhaseTimings {
            h2d_ms: 1.0,
            kernel_ms: 2.0,
            d2h_ms: 3.0,
            valid: 1,
            _pad: [0xff; 3],
        };
        // SAFETY: the stub ignores both batch and output pointers and writes the timings struct.
        let status =
            unsafe { crv_cuda_filter_nra_csr_timed(ptr::null(), ptr::null_mut(), &mut timings) };
        assert_eq!(status, CRV_CUDA_ERR_NO_DEVICE);
        assert_eq!(
            (timings.h2d_ms, timings.kernel_ms, timings.d2h_ms),
            (0.0, 0.0, 0.0)
        );
        assert_eq!(timings.valid, 0);
        assert_eq!(timings._pad, [0; 3]);
    }

    #[cfg(not(crv_nvcc_linked))]
    #[test]
    fn host_stub_workspace_and_ws_entrypoints_behave_safely() {
        let assert_zero_timings = |t: &RawCudaPhaseTimings| {
            assert_eq!((t.h2d_ms, t.kernel_ms, t.d2h_ms), (0.0, 0.0, 0.0));
            assert_eq!(t.valid, 0);
            assert_eq!(t._pad, [0; 3]);
        };
        let dirty_timings = || RawCudaPhaseTimings {
            h2d_ms: 9.5,
            kernel_ms: 4.5,
            d2h_ms: 2.5,
            valid: 1,
            _pad: [0xaa; 3],
        };

        // SAFETY: null out-pointer returns INVALID_ARG; non-null returns NO_DEVICE and clears out_ws.
        unsafe {
            assert_eq!(
                crv_cuda_workspace_create(ptr::null_mut()),
                CRV_CUDA_ERR_INVALID_ARG
            );
            let mut ws: *mut RawCudaWorkspace = NonNull::<RawCudaWorkspace>::dangling().as_ptr();
            assert_eq!(crv_cuda_workspace_create(&mut ws), CRV_CUDA_ERR_NO_DEVICE);
            assert!(ws.is_null());
            crv_cuda_workspace_destroy(ptr::null_mut());
            assert_eq!(
                crv_cuda_workspace_shrink_to_fit(ptr::null_mut(), 0),
                CRV_CUDA_ERR_INVALID_ARG
            );
            let dummy = NonNull::<RawCudaWorkspace>::dangling().as_ptr();
            assert_eq!(
                crv_cuda_workspace_shrink_to_fit(dummy, DEFAULT_WORKSPACE_SOFT_CAP_BYTES),
                CRV_CUDA_ERR_NO_DEVICE
            );

            let iv = IntervalGpu::try_new(U128Gpu::ZERO, None, false, false).unwrap();
            let mut t1 = dirty_timings();
            assert_eq!(
                crv_cuda_eval_temporal_csr_ws(
                    ptr::null_mut(),
                    0,
                    0,
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    iv,
                    0,
                    1,
                    ptr::null_mut(),
                    1,
                    &mut t1,
                ),
                CRV_CUDA_ERR_NO_DEVICE
            );
            assert_zero_timings(&t1);

            let mut t2 = dirty_timings();
            assert_eq!(
                crv_cuda_eval_temporal_csr_timed(
                    0,
                    0,
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    iv,
                    0,
                    1,
                    ptr::null_mut(),
                    &mut t2,
                ),
                CRV_CUDA_ERR_NO_DEVICE
            );
            assert_zero_timings(&t2);

            let mut t3 = dirty_timings();
            assert_eq!(
                crv_cuda_eval_helly_csr_ws(
                    ptr::null_mut(),
                    0,
                    0,
                    0,
                    0,
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null_mut(),
                    ptr::null_mut(),
                    1,
                    &mut t3,
                ),
                CRV_CUDA_ERR_NO_DEVICE
            );
            assert_zero_timings(&t3);

            let mut t4 = dirty_timings();
            assert_eq!(
                crv_cuda_eval_helly_csr_timed(
                    0,
                    0,
                    0,
                    0,
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null(),
                    ptr::null_mut(),
                    ptr::null_mut(),
                    &mut t4,
                ),
                CRV_CUDA_ERR_NO_DEVICE
            );
            assert_zero_timings(&t4);

            let mut t5 = dirty_timings();
            assert_eq!(
                crv_cuda_filter_nra_csr_ws(
                    ptr::null_mut(),
                    ptr::null(),
                    ptr::null_mut(),
                    1,
                    &mut t5,
                ),
                CRV_CUDA_ERR_NO_DEVICE
            );
            assert_zero_timings(&t5);
        }

        assert!(matches!(
            GLOBAL_WORKSPACE_POOL.checkout(),
            Err(CudaFallbackReason::HardwareUnavailable)
        ));
        clear_cuda_workspace_pool();
    }

    #[test]
    fn b1_helly_1d_csr_level_mapping_and_event_locate() {
        use std::collections::HashSet;

        // K = 70_005 (> 65535!) with empty segments, singletons, short (<= 256), and long (> 256).
        let num_segs = 70_005usize;
        let mut seg_offsets = Vec::with_capacity(num_segs + 1);
        seg_offsets.push(0u32);
        let mut acc = 0u32;
        for s in 0..num_segs {
            let len = match s {
                0 => 0,
                1 => 1,
                2 => 256,
                3 => 257,
                4 => 0,
                1000 => 512,
                65_600 => 513,
                70_003 => 1025,
                _ => 0,
            };
            acc += len;
            seg_offsets.push(acc);
        }
        let total_events = acc as usize;

        // Verify crv_helly_event_locate across every event and out-of-bounds.
        let mut seg_id = 0u32;
        let mut local_idx = 0u32;
        let mut seg_len = 0u32;
        for e in 0..total_events {
            // SAFETY: valid slice pointers and initialized output locals.
            let ok = unsafe {
                crv_helly_event_locate(
                    e as u64,
                    num_segs as u64,
                    seg_offsets.as_ptr(),
                    &mut seg_id,
                    &mut local_idx,
                    &mut seg_len,
                )
            };
            assert_eq!(ok, 1, "event {e} must locate");
            let s = seg_id as usize;
            let s0 = seg_offsets[s];
            let s1 = seg_offsets[s + 1];
            assert!(s1 > s0, "empty segment must never be returned");
            assert_eq!(seg_len, s1 - s0);
            assert_eq!(s0 + local_idx, e as u32);
        }
        // SAFETY: out-of-range event index and null pointer checks.
        unsafe {
            assert_eq!(
                crv_helly_event_locate(
                    total_events as u64,
                    num_segs as u64,
                    seg_offsets.as_ptr(),
                    &mut seg_id,
                    &mut local_idx,
                    &mut seg_len,
                ),
                0
            );
            assert_eq!(
                crv_helly_event_locate(
                    0,
                    num_segs as u64,
                    ptr::null(),
                    &mut seg_id,
                    &mut local_idx,
                    &mut seg_len,
                ),
                0
            );
        }

        // Verify long-segment 1D CSR level offsets and level_locate across all levels b_max..0.
        let long_segs: Vec<u32> = (0..num_segs)
            .filter(|&s| seg_offsets[s + 1] - seg_offsets[s] > 256)
            .map(|s| s as u32)
            .collect();
        assert_eq!(long_segs, vec![3, 1000, 65_600, 70_003]);
        let max_len = long_segs
            .iter()
            .map(|&s| seg_offsets[s as usize + 1] - seg_offsets[s as usize])
            .max()
            .unwrap();
        let b_max = u32::BITS - 1 - (max_len - 1).leading_zeros();
        assert_eq!(b_max, 10); // floor(log2(1024)) = 10

        let mut built_nodes: HashSet<(u32, u32)> = HashSet::new();
        let mut level_off = vec![0u64; long_segs.len() + 1];
        for b in (0..=b_max).rev() {
            let level_start = 1u32 << b;
            // SAFETY: `level_off` has `long_segs.len() + 1` elements.
            let m_b = unsafe {
                crv_helly_build_level_offsets(
                    long_segs.len() as u64,
                    long_segs.as_ptr(),
                    seg_offsets.as_ptr(),
                    level_start,
                    level_off.as_mut_ptr(),
                )
            };
            assert_eq!(level_off[0], 0);
            assert_eq!(level_off[long_segs.len()], m_b);

            for tid in 0..m_b {
                let mut out_seg = 0u32;
                let mut out_node = 0u32;
                // SAFETY: valid `level_off` and `long_segs` slices.
                let hit = unsafe {
                    crv_helly_level_locate(
                        tid,
                        long_segs.len() as u64,
                        level_off.as_ptr(),
                        long_segs.as_ptr(),
                        level_start,
                        &mut out_seg,
                        &mut out_node,
                    )
                };
                assert_eq!(hit, 1);
                let seg_len = seg_offsets[out_seg as usize + 1] - seg_offsets[out_seg as usize];
                assert!(out_node >= level_start && out_node < 2 * level_start);
                assert!(out_node >= 1 && out_node < seg_len);
                // Children must already be built in deeper levels or be leaves >= seg_len.
                for child in [2 * out_node, 2 * out_node + 1] {
                    assert!(
                        child >= seg_len || built_nodes.contains(&(out_seg, child)),
                        "level {b}: missing child ({out_seg}, {child})"
                    );
                }
                assert!(built_nodes.insert((out_seg, out_node)));
            }
            // Out-of-bounds tid returns 0.
            let mut out_seg = 0u32;
            let mut out_node = 0u32;
            // SAFETY: valid slices, testing out-of-range tid.
            let miss = unsafe {
                crv_helly_level_locate(
                    m_b,
                    long_segs.len() as u64,
                    level_off.as_ptr(),
                    long_segs.as_ptr(),
                    level_start,
                    &mut out_seg,
                    &mut out_node,
                )
            };
            assert_eq!(miss, 0);
        }

        let expected_internal: usize = long_segs
            .iter()
            .map(|&s| (seg_offsets[s as usize + 1] - seg_offsets[s as usize] - 1) as usize)
            .sum();
        assert_eq!(built_nodes.len(), expected_internal);
    }

    #[test]
    fn b3_merge_path_1d_tile_locate_and_host_parity_over_70k_segments() {
        use crv_core::interval::{Interval, RightBound};
        use crv_core::num::ExactRat;
        use crv_cuda::{CpuSimBackend, FLAG_ETA, FLAG_THETA, marshal_partitioned_trace};
        use crv_parallel::PartitionTuple;

        // 1. Test tile offset building & 1D tile location across K = 70_000 (> 65535!) segments.
        let num_segs = 70_000usize;
        let tile_size = 256u64;
        let mut seg_offsets = Vec::with_capacity(num_segs + 1);
        seg_offsets.push(0u32);
        let mut acc = 0u32;
        for s in 0..num_segs {
            let m = match s {
                0 => 0,
                1 => 1,
                2 => 128,
                3 => 129,
                4 => 0,
                65_536 => 256,
                69_999 => 600,
                _ => 0,
            };
            acc += m;
            seg_offsets.push(acc);
        }
        let mut tile_seg_off = vec![0u64; num_segs + 1];
        // SAFETY: `tile_seg_off` has `num_segs + 1` elements.
        let total_tiles = unsafe {
            crv_mp_build_tile_offsets(
                num_segs as u64,
                seg_offsets.as_ptr(),
                tile_size,
                tile_seg_off.as_mut_ptr(),
            )
        };
        assert_eq!(total_tiles, 1 + 1 + 2 + 2 + 5);
        assert_eq!(tile_seg_off[num_segs], total_tiles);

        let mut located = Vec::new();
        for tile_id in 0..total_tiles {
            let mut seg_id = 0u32;
            let mut local_tile = 0u64;
            // SAFETY: valid slices and output pointers.
            let ok = unsafe {
                crv_mp_tile_locate(
                    tile_id,
                    num_segs as u64,
                    tile_seg_off.as_ptr(),
                    &mut seg_id,
                    &mut local_tile,
                )
            };
            assert_eq!(ok, 1);
            let m = seg_offsets[seg_id as usize + 1] - seg_offsets[seg_id as usize];
            assert!(m > 0, "empty segment must never receive a tile");
            located.push((seg_id, local_tile));
        }
        assert_eq!(
            located,
            vec![
                (1, 0),
                (2, 0),
                (3, 0),
                (3, 1),
                (65_536, 0),
                (65_536, 1),
                (69_999, 0),
                (69_999, 1),
                (69_999, 2),
                (69_999, 3),
                (69_999, 4),
            ]
        );
        let mut seg_id = 0u32;
        let mut local_tile = 0u64;
        // SAFETY: testing out-of-range tile_id.
        assert_eq!(
            unsafe {
                crv_mp_tile_locate(
                    total_tiles,
                    num_segs as u64,
                    tile_seg_off.as_ptr(),
                    &mut seg_id,
                    &mut local_tile,
                )
            },
            0
        );

        // 2. Test exact parity between `crv_mp_eval_tile_host` (fused MergePath kernel logic)
        //    and `CpuSimBackend::run_since_stages` / `run_until_stages` across tile sizes & intervals.
        let mut keys = Vec::new();
        let mut ts = Vec::new();
        let mut theta = Vec::new();
        let mut eta = Vec::new();
        let per_seg_lens = [1usize, 3, 17, 128, 129, 256, 257];
        for (k_idx, &len) in per_seg_lens.iter().enumerate() {
            let mut cur = ExactRat::from_i64(-(k_idx as i64));
            for i in 0..len {
                if i % 3 != 0 {
                    cur = cur.add(&ExactRat::new((i % 4 + 1) as i128, 2));
                }
                keys.push(PartitionTuple(vec![format!("k{k_idx:02}")]));
                ts.push(cur.clone_rat());
                theta.push(i % 5 != 0);
                eta.push(i % 2 == 0);
            }
        }
        let intervals = [
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
            Interval {
                left: ExactRat::new(1, 2),
                right: RightBound::Finite(ExactRat::from_i64(5)),
                left_open: true,
                right_open: true,
            },
            Interval::unbounded(ExactRat::from_i64(1), true),
        ];

        for iv in &intervals {
            let (batch, iv_gpu) =
                marshal_partitioned_trace(&keys, &ts, &theta, &eta, iv).unwrap();
            let batch_k = batch.num_segments();
            for tile_sz in [7u32, 32, 256] {
                let sim = CpuSimBackend::new(tile_sz, GpuBoundsMode::MergePath);
                for is_until in [false, true] {
                    let stages = if is_until {
                        sim.run_until_stages(&batch, iv_gpu)
                    } else {
                        sim.run_since_stages(&batch, iv_gpu)
                    };
                    let mut tile_off = vec![0u64; batch_k + 1];
                    // SAFETY: `tile_off` has `batch_k + 1` elements.
                    let n_tiles = unsafe {
                        crv_mp_build_tile_offsets(
                            batch_k as u64,
                            batch.seg_offsets().as_ptr(),
                            tile_sz as u64,
                            tile_off.as_mut_ptr(),
                        )
                    };
                    let mut got_lo = vec![u32::MAX; batch.len()];
                    let mut got_stop = vec![u32::MAX; batch.len()];
                    let kind_lo = if is_until { 2 } else { 0 };
                    let kind_stop = if is_until { 3 } else { 1 };
                    for tid in 0..n_tiles {
                        let mut s_id = 0u32;
                        let mut l_tile = 0u64;
                        // SAFETY: `tid < n_tiles`, pointers valid.
                        unsafe {
                            assert_eq!(
                                crv_mp_tile_locate(
                                    tid,
                                    batch_k as u64,
                                    tile_off.as_ptr(),
                                    &mut s_id,
                                    &mut l_tile,
                                ),
                                1
                            );
                            let s0 = batch.seg_offsets()[s_id as usize];
                            let s1 = batch.seg_offsets()[s_id as usize + 1];
                            let m = s1 - s0;
                            assert_eq!(
                                crv_mp_eval_tile_host(
                                    s0,
                                    m,
                                    l_tile,
                                    tile_sz as u64,
                                    batch.ts_lo().as_ptr(),
                                    batch.ts_hi().as_ptr(),
                                    iv_gpu,
                                    kind_lo,
                                    c_int::from(is_until),
                                    got_lo.as_mut_ptr(),
                                ),
                                1
                            );
                            assert_eq!(
                                crv_mp_eval_tile_host(
                                    s0,
                                    m,
                                    l_tile,
                                    tile_sz as u64,
                                    batch.ts_lo().as_ptr(),
                                    batch.ts_hi().as_ptr(),
                                    iv_gpu,
                                    kind_stop,
                                    c_int::from(is_until),
                                    got_stop.as_mut_ptr(),
                                ),
                                1
                            );
                        }
                    }
                    assert_eq!(got_lo, stages.lo_bounds, "lo parity failed tile={tile_sz} until={is_until}");
                    assert_eq!(got_stop, stages.stop_bounds, "stop parity failed tile={tile_sz} until={is_until}");
                }
            }
        }

        // 3. Also test extreme i128::MIN / i128::MAX boundary tile evaluation against CpuSimBackend.
        let g_min = I128Gpu::from_i128(i128::MIN);
        let g_max = I128Gpu::from_i128(i128::MAX);
        let ext_batch = CsrTraceBatch::try_new(
            vec![g_min.lo, g_max.lo],
            vec![g_min.hi, g_max.hi],
            vec![FLAG_THETA | FLAG_ETA, FLAG_THETA | FLAG_ETA],
            vec![0, 0, 2, 2],
            vec![1, 1],
            vec![1, 0],
            2,
        )
        .unwrap();
        let iv_unbounded = IntervalGpu::try_new(U128Gpu::ZERO, None, false, false).unwrap();
        let sim = CpuSimBackend::new(256, GpuBoundsMode::MergePath);
        let stages = sim.run_since_stages(&ext_batch, iv_unbounded);
        let mut ext_lo = vec![u32::MAX; 2];
        let mut ext_stop = vec![u32::MAX; 2];
        // SAFETY: segment 1 spans `[0, 2)` and fits in tile 0 of size 256.
        unsafe {
            assert_eq!(
                crv_mp_eval_tile_host(
                    0,
                    2,
                    0,
                    256,
                    ext_batch.ts_lo().as_ptr(),
                    ext_batch.ts_hi().as_ptr(),
                    iv_unbounded,
                    0,
                    0,
                    ext_lo.as_mut_ptr(),
                ),
                1
            );
            assert_eq!(
                crv_mp_eval_tile_host(
                    0,
                    2,
                    0,
                    256,
                    ext_batch.ts_lo().as_ptr(),
                    ext_batch.ts_hi().as_ptr(),
                    iv_unbounded,
                    1,
                    0,
                    ext_stop.as_mut_ptr(),
                ),
                1
            );
        }
        assert_eq!(ext_lo, stages.lo_bounds);
        assert_eq!(ext_stop, stages.stop_bounds);
    }

    #[test]
    fn b4_workspace_hwm_planning_and_pool_lifecycle() {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

        // 1. Verify C++17 HWM capacity growth & shrink victim selection helpers.
        let mut cap = 0usize;
        // SAFETY: `cap` is a valid aligned out-pointer.
        unsafe {
            assert_eq!(crv_ws_next_capacity(0, 0, &mut cap), 1);
            assert_eq!(cap, 0);
            assert_eq!(crv_ws_next_capacity(0, 1, &mut cap), 1);
            assert_eq!(cap, 4096);
            assert_eq!(crv_ws_next_capacity(4096, 4096, &mut cap), 1);
            assert_eq!(cap, 4096);
            assert_eq!(crv_ws_next_capacity(4096, 4097, &mut cap), 1);
            assert_eq!(cap, 8192);
            assert_eq!(crv_ws_next_capacity(8192, 8193, &mut cap), 1);
            assert_eq!(cap, 16384);
            assert_eq!(crv_ws_next_capacity(8192, 100_000, &mut cap), 1);
            assert_eq!(cap, 102_400);
            assert_eq!(crv_ws_next_capacity(0, usize::MAX, &mut cap), 0);

            let mut caps = [4096usize, 600usize << 20, 128usize << 20, 64usize << 20];
            let mut total = 0usize;
            assert_eq!(
                crv_ws_select_shrink_victim(caps.len(), caps.as_ptr(), 512usize << 20, &mut total),
                1
            );
            assert_eq!(total, 4096 + (792usize << 20));
            caps[1] = 0;
            assert_eq!(
                crv_ws_select_shrink_victim(caps.len(), caps.as_ptr(), 512usize << 20, &mut total),
                usize::MAX
            );
            assert_eq!(total, 4096 + (192usize << 20));
        }

        // 2. Verify WorkspacePool<MockWs> reuse, shrink_to_fit on checkin, unhealthy drop, max_cached, panic safety, and multithreading.
        #[derive(Default)]
        struct MockCounters {
            creates: AtomicUsize,
            drops: AtomicUsize,
            shrinks: AtomicUsize,
            last_soft_cap: AtomicUsize,
            fail_shrink: AtomicBool,
        }
        static MOCK_COUNTERS: Mutex<Option<Arc<MockCounters>>> = Mutex::new(None);

        struct MockWs {
            id: usize,
            counters: Arc<MockCounters>,
        }
        impl PooledWorkspace for MockWs {
            fn create() -> Result<Self, CudaFallbackReason> {
                let counters = MOCK_COUNTERS
                    .lock()
                    .unwrap()
                    .as_ref()
                    .expect("mock counters initialized")
                    .clone();
                let id = counters.creates.fetch_add(1, Ordering::SeqCst);
                Ok(Self { id, counters })
            }

            fn shrink_to_fit(&mut self, soft_cap_bytes: usize) -> Result<(), CudaFallbackReason> {
                self.counters.shrinks.fetch_add(1, Ordering::SeqCst);
                self.counters
                    .last_soft_cap
                    .store(soft_cap_bytes, Ordering::SeqCst);
                if self.counters.fail_shrink.load(Ordering::SeqCst) {
                    Err(CudaFallbackReason::DeviceRuntimeFailure)
                } else {
                    Ok(())
                }
            }
        }
        impl Drop for MockWs {
            fn drop(&mut self) {
                self.counters.drops.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counters = Arc::new(MockCounters::default());
        *MOCK_COUNTERS.lock().unwrap() = Some(counters.clone());

        let pool: WorkspacePool<MockWs> = WorkspacePool::new(DEFAULT_WORKSPACE_SOFT_CAP_BYTES, 2);
        // Sequential reuse: 1 create, 2 shrinks, 0 drops while cached.
        let id1 = {
            let mut l = pool.checkout().unwrap();
            l.get_mut().id
        };
        assert_eq!(pool.cached_len(), 1);
        let id2 = {
            let mut l = pool.checkout().unwrap();
            l.get_mut().id
        };
        assert_eq!(id1, id2);
        assert_eq!(counters.creates.load(Ordering::SeqCst), 1);
        assert_eq!(counters.shrinks.load(Ordering::SeqCst), 2);
        assert_eq!(
            counters.last_soft_cap.load(Ordering::SeqCst),
            DEFAULT_WORKSPACE_SOFT_CAP_BYTES
        );
        assert_eq!(counters.drops.load(Ordering::SeqCst), 0);

        // Unhealthy lease is destroyed on drop instead of pooled.
        {
            let mut l = pool.checkout().unwrap();
            l.mark_unhealthy();
        }
        assert_eq!(pool.cached_len(), 0);
        assert_eq!(counters.drops.load(Ordering::SeqCst), 1);

        // Failed shrink_to_fit destroys on checkin instead of pooling.
        counters.fail_shrink.store(true, Ordering::SeqCst);
        {
            let _l = pool.checkout().unwrap();
        }
        assert_eq!(pool.cached_len(), 0);
        assert_eq!(counters.drops.load(Ordering::SeqCst), 2);
        counters.fail_shrink.store(false, Ordering::SeqCst);

        // Burst of 4 simultaneous leases caps cached count at max_cached=2 and drops excess 2.
        {
            let l1 = pool.checkout().unwrap();
            let l2 = pool.checkout().unwrap();
            let l3 = pool.checkout().unwrap();
            let l4 = pool.checkout().unwrap();
            assert_eq!(pool.cached_len(), 0);
            drop((l1, l2, l3, l4));
        }
        assert_eq!(pool.cached_len(), 2);
        assert_eq!(counters.drops.load(Ordering::SeqCst), 4);

        // Panic while holding lease does not re-pool or poison mutex.
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _l = pool.checkout().unwrap();
            panic!("simulated caller panic");
        }));
        assert!(res.is_err());
        assert_eq!(pool.cached_len(), 1);
        assert_eq!(counters.drops.load(Ordering::SeqCst), 5);

        // Multithreaded checkout/checkin across 8 threads.
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    for _ in 0..16 {
                        let mut l = pool.checkout().unwrap();
                        let _ = l.get_mut().id;
                    }
                });
            }
        });
        assert!(pool.cached_len() <= 2);
        pool.clear();
        assert_eq!(pool.cached_len(), 0);
        assert_eq!(
            counters.creates.load(Ordering::SeqCst),
            counters.drops.load(Ordering::SeqCst)
        );
        *MOCK_COUNTERS.lock().unwrap() = None;
    }
}
