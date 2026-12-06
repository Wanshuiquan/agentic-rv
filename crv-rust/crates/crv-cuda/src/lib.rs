#![forbid(unsafe_code)]

//! Exact CUDA-ready flat SoA/CSR backend framework, multi-window Helly evaluator,
//! and tiled host kernel simulator (`CpuSimBackend`).
//!
//! All Rust crates in the workspace enforce `#![forbid(unsafe_code)]`. Device kernels
//! are specified in C/CUDA under `cuda/crv_cuda_abi.h` and `cuda/crv_kernels.cu`.

pub mod backend;
pub mod helly;
pub mod marshal;
pub mod types;

pub use backend::{
    AdaptiveDispatcher, CpuSimBackend, DispatchStats, ExecutionTarget, GpuBoundsMode,
    GpuTemporalBackend, StageBuffers,
};
pub use helly::{
    HellyEventInput, HellyWindowQuery, MarshaledHellyBatch, eval_helly_queries_exact,
    marshal_helly_batch,
};
pub use marshal::{MarshalError, marshal_partitioned_trace, marshal_single_trace};
pub use types::{
    CsrTraceBatch, CudaFallbackReason, CudaInputError, ExcludedEntryGpu, FLAG_ETA, FLAG_THETA,
    HellyBoundGpu, HellyMonoidGpu, HellyWindowQueryGpu, I128Gpu, IntervalGpu, U128Gpu,
    u128_diff_nonneg,
};
