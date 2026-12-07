//! Thin in-process C ABI FFI bridge linking `crv-cuda/cuda/crv_kernels.cu`.
//!
//! This is the SOLE crate in the `crv-rust` workspace exempted from `#![forbid(unsafe_code)]`.
//! All other workspace crates remain 100% Safe Rust.

#![deny(unsafe_op_in_unsafe_fn)]

use std::ffi::{CStr, c_char, c_int};
use std::mem::{align_of, offset_of, size_of};
use std::ptr;

use crv_cuda::{
    CsrTraceBatch, CudaFallbackReason, ExcludedEntryGpu, ExecutionTarget, GpuBoundsMode,
    GpuTemporalBackend, HellyBoundGpu, HellyMonoidGpu, HellyWindowQueryGpu, I128Gpu, IntervalGpu,
    MarshaledHellyBatch, U128Gpu,
};

const CRV_CUDA_OK: c_int = 0;
const CRV_CUDA_ERR_INVALID_ARG: c_int = 1;
const CRV_CUDA_ERR_NO_DEVICE: c_int = 2;
const CRV_CUDA_ERR_RUNTIME: c_int = 3;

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
    assert!(offset_of!(HellyWindowQueryGpu, seg_id) == 0);
    assert!(offset_of!(HellyWindowQueryGpu, lo_idx) == 4);
    assert!(offset_of!(HellyWindowQueryGpu, stop_idx) == 8);
    assert!(offset_of!(HellyWindowQueryGpu, query_guard_ok) == 12);
    assert!(offset_of!(HellyWindowQueryGpu, _pad) == 13);

    assert!(size_of::<ExcludedEntryGpu>() == 24 && align_of::<ExcludedEntryGpu>() == 8);
    assert!(offset_of!(ExcludedEntryGpu, val) == 0);
    assert!(offset_of!(ExcludedEntryGpu, seg_id) == 16);
    assert!(offset_of!(ExcludedEntryGpu, event_idx) == 20);
};

unsafe extern "C" {
    fn crv_cuda_is_available() -> c_int;
    fn crv_cuda_device_name(out_buf: *mut c_char, buf_cap: usize) -> c_int;
    fn crv_cuda_eval_temporal_csr(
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
    ) -> c_int;
    fn crv_cuda_eval_helly_csr(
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
    ) -> c_int;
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
    match status {
        CRV_CUDA_ERR_NO_DEVICE => CudaFallbackReason::HardwareUnavailable,
        CRV_CUDA_ERR_INVALID_ARG | CRV_CUDA_ERR_RUNTIME | _ => {
            CudaFallbackReason::DeviceRuntimeFailure
        }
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

impl CudaHardwareBackend {
    pub const fn new(bounds_mode: GpuBoundsMode) -> Self {
        Self { bounds_mode }
    }

    fn launch_segmented_temporal(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
        is_until: bool,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        if !self.is_hardware_available() {
            return Err(CudaFallbackReason::HardwareUnavailable);
        }
        let n = batch.len();
        if n == 0 {
            return Ok(Vec::new());
        }
        let mut out = vec![0u8; n];
        let use_merge_path = c_int::from(self.bounds_mode == GpuBoundsMode::MergePath);

        // SAFETY: `CsrTraceBatch` enforces matching column lengths `n`, `seg_offsets.len() == num_segments + 1`,
        // and `out.len() == n`. All pointers remain valid and unmodified/exclusively written during the call.
        let status = unsafe {
            crv_cuda_eval_temporal_csr(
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
            )
        };
        if status == CRV_CUDA_OK {
            Ok(out.into_iter().map(|b| b != 0).collect())
        } else {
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
        self.launch_segmented_temporal(batch, interval, false)
    }

    fn launch_segmented_until(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        self.launch_segmented_temporal(batch, interval, true)
    }

    fn launch_helly_queries(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
        if !self.is_hardware_available() {
            return Err(CudaFallbackReason::HardwareUnavailable);
        }
        let num_queries = batch.queries.len();
        if num_queries == 0 {
            return Ok(Vec::new());
        }
        let num_events = batch.event_monoids.len();
        let num_segments = batch.seg_offsets.len().saturating_sub(1);
        if batch.seg_offsets.len() != num_segments + 1 {
            return Err(CudaFallbackReason::DeviceRuntimeFailure);
        }
        let event_ptr = if num_events == 0 {
            ptr::null()
        } else {
            batch.event_monoids.as_ptr()
        };
        let excl_ptr = if batch.excluded_sorted.is_empty() {
            ptr::null()
        } else {
            batch.excluded_sorted.as_ptr()
        };
        let mut out_sat = vec![0u8; num_queries];
        let mut out_scanned = vec![0u8; num_queries];

        // SAFETY: `seg_offsets`, `queries`, `out_sat`, and `out_scanned` are non-empty slices of valid C ABI types;
        // `event_ptr` and `excl_ptr` are NULL iff their respective element counts are 0.
        let status = unsafe {
            crv_cuda_eval_helly_csr(
                num_events as u64,
                num_segments as u64,
                batch.excluded_sorted.len() as u64,
                num_queries as u64,
                batch.seg_offsets.as_ptr(),
                event_ptr,
                excl_ptr,
                batch.queries.as_ptr(),
                out_sat.as_mut_ptr(),
                out_scanned.as_mut_ptr(),
            )
        };
        if status == CRV_CUDA_OK {
            Ok(out_sat
                .into_iter()
                .zip(out_scanned)
                .map(|(s, sc)| (s != 0, sc != 0))
                .collect())
        } else {
            Err(status_to_fallback(status))
        }
    }
}
