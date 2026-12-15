#![forbid(unsafe_code)]

//! Exact CUDA-ready flat SoA/CSR backend framework, multi-window Helly evaluator,
//! and tiled host kernel simulator (`CpuSimBackend`).
//!
//! All seven non-FFI workspace crates (`crv-core`, `crv-parallel`, `crv-dogwood`,
//! `crv-cuda`, `crv-cli`, `crv-bench`, `crv-smt-baseline`) enforce `#![forbid(unsafe_code)]`,
//! while the thin C ABI bridge crate `crv-cuda-ffi` uses the stipulated
//! `#![deny(unsafe_op_in_unsafe_fn)]` exemption. Device kernels are specified in C/CUDA
//! under `cuda/crv_cuda_abi.h` and `cuda/crv_kernels.cu`.

pub mod backend;
pub mod helly;
pub mod marshal;
pub mod nra_filter;
pub mod types;

pub use backend::{
    AdaptiveDispatcher, CpuSimBackend, CudaPhaseTimings, DispatchStats, DispatcherThresholds,
    ExecutionTarget, GpuBoundsMode, GpuTemporalBackend, HellyProfileBreakdown,
    NraFilterProfileBreakdown, PartitionedProfileBreakdown, SingleTraceProfileBreakdown,
    StageBuffers, resolve_nra_exact_parallel,
};
pub use crv_core::nra_interval_filter::NraFilterVerdict;
pub use helly::{
    HellyEventInput, HellyWindowQuery, MarshaledHellyBatch, eval_helly_queries_exact,
    marshal_helly_batch,
};
pub use marshal::{MarshalError, marshal_partitioned_trace, marshal_single_trace};
pub use nra_filter::{
    GpuNraFilterBackend, MarshaledNraFilterBatch, NraFilterStats, decide_nra_batch_with_filter,
    marshal_nra_filter_batch,
};
pub use types::{
    CsrTraceBatch, CudaFallbackReason, CudaInputError, ExcludedEntryGpu, FLAG_ETA, FLAG_THETA,
    HellyBoundGpu, HellyMonoidGpu, HellyWindowQueryGpu, I128Gpu, IntervalGpu, U128Gpu,
    u128_diff_nonneg,
};
