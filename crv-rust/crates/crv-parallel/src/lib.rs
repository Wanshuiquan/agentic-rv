#![forbid(unsafe_code)]

//! Parallel offline and incremental online runtime verification operators
//! with Verus contracts extracted from `crv-lean/CrvBlock4`.

pub mod lia_online;
pub mod offline;
pub mod online;
pub mod online_router;
pub mod partition;
pub mod scan_tree;
pub mod shared_since;

pub use lia_online::{
    CongrSwagDeque, CrtState, LiaHellyContribution, LiaHellyDeque, crt_merge,
    euclid_min_congr_witness,
};
pub use offline::{
    ScanMode, compute_bounds_bsearch, compute_bounds_merge, parallel_since,
    parallel_since_with_mode, parallel_until, parallel_until_with_mode,
};
pub use online::{HellyContribution, HellyDeque, SinceQueue, SingleAnchor, WindowBuffer};
pub use online_router::{
    CompiledOnlineLiaMonitor, CompiledOnlineLraMonitor, LiaFallbackWindow, LraFallbackWindow,
    OnlineLiaRoute, OnlineLraRoute, OnlineStepError, compile_online_lia, compile_online_lra,
};
pub use partition::{PartitionTuple, PartitionedTrace, parallel_partitioned_temporal};
pub use scan_tree::{par_join, prefix_max_scan};
pub use shared_since::{
    OneSidedInputError, OneSidedLowerInput, OneSidedSharedSinceDeque, OneSidedUpperInput,
    OneSidedUpperSharedSinceDeque, OnlineStepMonitor, SharedSinceInput, TwoSidedSharedSince,
    TwoSidedStepError, bounds_nonempty,
};
