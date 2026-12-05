#![forbid(unsafe_code)]

//! Parallel offline and incremental online runtime verification operators
//! with Verus contracts extracted from `crv-lean/CrvBlock4`.

pub mod offline;
pub mod online;
pub mod partition;
pub mod scan_tree;

pub use offline::{
    ScanMode, compute_bounds_bsearch, compute_bounds_merge, parallel_since,
    parallel_since_with_mode, parallel_until, parallel_until_with_mode,
};
pub use online::{HellyContribution, HellyDeque, SinceQueue, SingleAnchor, WindowBuffer};
pub use partition::{PartitionTuple, PartitionedTrace, parallel_partitioned_temporal};
pub use scan_tree::{par_join, prefix_max_scan};
