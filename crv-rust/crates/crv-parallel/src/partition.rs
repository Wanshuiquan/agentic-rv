//! Key-sliced parallel evaluation for partitioned policies (`PartitionKey`),
//! matching `algorithm/00` §3.3 and `algorithm/02` §3.

use std::collections::BTreeMap;
use rayon::prelude::*;

use crv_core::interval::Interval;
use crv_core::num::ExactRat;

use crate::offline::{ScanMode, parallel_since_with_mode, parallel_until_with_mode};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PartitionTuple(pub Vec<String>);

#[derive(Debug, Clone)]
pub struct PartitionedTrace {
    pub keys: Vec<PartitionTuple>,
    pub ts: Vec<ExactRat>,
    pub theta: Vec<bool>,
    pub eta: Vec<bool>,
}

/// Evaluate `Since` or `Until` independently across disjoint `PartitionTuple` shards in parallel.
pub fn parallel_partitioned_temporal(
    trace: &PartitionedTrace,
    interval: &Interval,
    is_until: bool,
    mode: ScanMode,
) -> Vec<bool> {
    let n = trace.ts.len();
    assert_eq!(trace.keys.len(), n);
    assert_eq!(trace.theta.len(), n);
    assert_eq!(trace.eta.len(), n);

    let mut groups: BTreeMap<&PartitionTuple, Vec<usize>> = BTreeMap::new();
    for (idx, k) in trace.keys.iter().enumerate() {
        groups.entry(k).or_default().push(idx);
    }

    let shards: Vec<Vec<usize>> = groups.into_values().collect();
    let shard_results: Vec<(Vec<usize>, Vec<bool>)> = shards
        .into_par_iter()
        .map(|indices| {
            let sub_ts: Vec<ExactRat> = indices.iter().map(|&i| trace.ts[i].clone()).collect();
            let sub_theta: Vec<bool> = indices.iter().map(|&i| trace.theta[i]).collect();
            let sub_eta: Vec<bool> = indices.iter().map(|&i| trace.eta[i]).collect();
            let verdicts = if is_until {
                parallel_until_with_mode(&sub_ts, &sub_theta, &sub_eta, interval, mode)
            } else {
                parallel_since_with_mode(&sub_ts, &sub_theta, &sub_eta, interval, mode)
            };
            (indices, verdicts)
        })
        .collect();

    let mut out = vec![false; n];
    for (indices, verdicts) in shard_results {
        for (i, v) in indices.into_iter().zip(verdicts.into_iter()) {
            out[i] = v;
        }
    }
    out
}
