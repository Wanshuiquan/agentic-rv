//! Key-sliced parallel evaluation for partitioned policies (`PartitionKey`),
//! matching `algorithm/00` §3.3 and `algorithm/02` §3.

use std::collections::{HashMap, VecDeque};
use rayon::prelude::*;

use crv_core::interval::Interval;
use crv_core::num::ExactRat;

use crate::offline::{ScanMode, parallel_since_with_mode, parallel_until_with_mode};
use crate::online::SinceQueue;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PartitionTuple(pub Vec<String>);

#[derive(Debug, Clone)]
pub struct PartitionedTrace {
    pub keys: Vec<PartitionTuple>,
    pub ts: Vec<ExactRat>,
    pub theta: Vec<bool>,
    pub eta: Vec<bool>,
}

const SHORT_SEG_MAX: usize = 64;

struct WorkerScratch {
    sub_ts: Vec<ExactRat>,
    sub_theta: Vec<bool>,
    sub_eta: Vec<bool>,
    until_anchors: VecDeque<usize>,
}

impl WorkerScratch {
    fn new() -> Self {
        Self {
            sub_ts: Vec::new(),
            sub_theta: Vec::new(),
            sub_eta: Vec::new(),
            until_anchors: VecDeque::new(),
        }
    }
}

fn eval_short_until_segment(
    trace: &PartitionedTrace,
    seg_indices: &[usize],
    interval: &Interval,
    anchors: &mut VecDeque<usize>,
    seg_out: &mut [bool],
) {
    anchors.clear();
    for k in (0..seg_indices.len()).rev() {
        let orig_idx = seg_indices[k];
        if !trace.theta[orig_idx] {
            anchors.clear();
        }
        if trace.eta[orig_idx] {
            anchors.push_back(orig_idx);
        }
        let t_cur = &trace.ts[orig_idx];
        while let Some(&front_idx) = anchors.front() {
            let delta = trace.ts[front_idx].sub(t_cur);
            if interval.upper_ok(&delta) {
                break;
            }
            let _ = anchors.pop_front();
        }
        seg_out[k] = match anchors.front() {
            None => false,
            Some(&front_idx) => {
                let delta = trace.ts[front_idx].sub(t_cur);
                interval.lower_ok(&delta)
            }
        };
    }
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
    if n == 0 {
        return Vec::new();
    }

    // Pass 1: assign dense segment IDs and count per-segment lengths in one hash pass.
    let mut key_to_seg: HashMap<&PartitionTuple, u32> = HashMap::new();
    let mut seg_counts: Vec<usize> = Vec::new();
    let mut event_seg: Vec<u32> = Vec::with_capacity(n);
    for k in &trace.keys {
        let seg_id = *key_to_seg.entry(k).or_insert_with(|| {
            let id = u32::try_from(seg_counts.len()).expect("partition count exceeds u32::MAX");
            seg_counts.push(0);
            id
        });
        seg_counts[seg_id as usize] += 1;
        event_seg.push(seg_id);
    }
    drop(key_to_seg);

    let num_segs = seg_counts.len();
    if num_segs == 1 {
        return if is_until {
            parallel_until_with_mode(&trace.ts, &trace.theta, &trace.eta, interval, mode)
        } else {
            parallel_since_with_mode(&trace.ts, &trace.theta, &trace.eta, interval, mode)
        };
    }

    let zero_in_interval = interval.contains(&ExactRat::zero());
    if num_segs == n {
        return trace.eta.iter().map(|&e| e && zero_in_interval).collect();
    }

    // Pass 2: build flat CSR `seg_offsets` and `flat_indices`, reusing `seg_counts` as write cursors.
    let mut seg_offsets = Vec::with_capacity(num_segs + 1);
    seg_offsets.push(0usize);
    let mut running = 0usize;
    for count in &mut seg_counts {
        let c = *count;
        *count = running;
        running += c;
        seg_offsets.push(running);
    }
    let mut cursors = seg_counts;
    let mut flat_indices = vec![0usize; n];
    for (idx, &seg_id) in event_seg.iter().enumerate() {
        let s = seg_id as usize;
        let pos = cursors[s];
        flat_indices[pos] = idx;
        cursors[s] = pos + 1;
    }
    drop(cursors);
    drop(event_seg);

    // Group segments into balanced Rayon work chunks (~2048 events per chunk).
    let num_threads = rayon::current_num_threads().max(1);
    let chunk_target = (n / (num_threads * 4)).clamp(256, 2048);
    let mut flat_verdicts = vec![false; n];
    let mut work_chunks: Vec<(usize, usize, &mut [bool])> = Vec::new();
    let mut rest = flat_verdicts.as_mut_slice();
    let mut chunk_start = 0usize;
    let mut chunk_events = 0usize;
    for s in 0..num_segs {
        let seg_len = seg_offsets[s + 1] - seg_offsets[s];
        if chunk_events > 0 && (seg_len >= chunk_target || chunk_events + seg_len > chunk_target) {
            let chunk_len = seg_offsets[s] - seg_offsets[chunk_start];
            let (slice, tail) = rest.split_at_mut(chunk_len);
            rest = tail;
            work_chunks.push((chunk_start, s, slice));
            chunk_start = s;
            chunk_events = 0;
        }
        chunk_events += seg_len;
        if seg_len >= chunk_target {
            let chunk_len = seg_offsets[s + 1] - seg_offsets[chunk_start];
            let (slice, tail) = rest.split_at_mut(chunk_len);
            rest = tail;
            work_chunks.push((chunk_start, s + 1, slice));
            chunk_start = s + 1;
            chunk_events = 0;
        }
    }
    if chunk_start < num_segs {
        work_chunks.push((chunk_start, num_segs, rest));
    }

    work_chunks.into_par_iter().for_each_init(
        WorkerScratch::new,
        |scratch, (seg_start, seg_end, chunk_out)| {
            let base = seg_offsets[seg_start];
            for s in seg_start..seg_end {
                let s_lo = seg_offsets[s];
                let s_hi = seg_offsets[s + 1];
                let seg_indices = &flat_indices[s_lo..s_hi];
                let seg_out = &mut chunk_out[(s_lo - base)..(s_hi - base)];
                let len = seg_indices.len();

                if len == 1 {
                    seg_out[0] = trace.eta[seg_indices[0]] && zero_in_interval;
                } else if len <= SHORT_SEG_MAX && !is_until {
                    let mut q = SinceQueue::new(interval.clone());
                    for (k, &orig_idx) in seg_indices.iter().enumerate() {
                        seg_out[k] = q.step_in_place(
                            trace.ts[orig_idx].clone(),
                            trace.theta[orig_idx],
                            trace.eta[orig_idx],
                        );
                    }
                } else if len <= SHORT_SEG_MAX && is_until {
                    eval_short_until_segment(
                        trace,
                        seg_indices,
                        interval,
                        &mut scratch.until_anchors,
                        seg_out,
                    );
                } else {
                    scratch.sub_ts.clear();
                    scratch.sub_theta.clear();
                    scratch.sub_eta.clear();
                    scratch.sub_ts.reserve(len);
                    scratch.sub_theta.reserve(len);
                    scratch.sub_eta.reserve(len);
                    for &orig_idx in seg_indices {
                        scratch.sub_ts.push(trace.ts[orig_idx].clone());
                        scratch.sub_theta.push(trace.theta[orig_idx]);
                        scratch.sub_eta.push(trace.eta[orig_idx]);
                    }
                    let verdicts = if is_until {
                        parallel_until_with_mode(
                            &scratch.sub_ts,
                            &scratch.sub_theta,
                            &scratch.sub_eta,
                            interval,
                            mode,
                        )
                    } else {
                        parallel_since_with_mode(
                            &scratch.sub_ts,
                            &scratch.sub_theta,
                            &scratch.sub_eta,
                            interval,
                            mode,
                        )
                    };
                    seg_out.copy_from_slice(&verdicts);
                }
            }
        },
    );

    let mut out = vec![false; n];
    for (&orig_idx, &v) in flat_indices.iter().zip(flat_verdicts.iter()) {
        out[orig_idx] = v;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crv_core::interval::RightBound;

    fn seq_since_oracle(
        ts: &[ExactRat],
        theta: &[bool],
        eta: &[bool],
        iv: &Interval,
    ) -> Vec<bool> {
        let mut out = Vec::with_capacity(ts.len());
        for i in 0..ts.len() {
            let mut ok = false;
            let mut j = i + 1;
            while j > 0 {
                j -= 1;
                if j < i && !theta[j + 1] {
                    break;
                }
                let d = ts[i].sub(&ts[j]);
                if eta[j] && iv.contains(&d) {
                    ok = true;
                    break;
                }
            }
            out.push(ok);
        }
        out
    }

    fn seq_until_oracle(
        ts: &[ExactRat],
        theta: &[bool],
        eta: &[bool],
        iv: &Interval,
    ) -> Vec<bool> {
        let mut out = Vec::with_capacity(ts.len());
        for i in 0..ts.len() {
            let mut ok = false;
            for j in i..ts.len() {
                if j > i && !theta[j - 1] {
                    break;
                }
                let d = ts[j].sub(&ts[i]);
                if eta[j] && iv.contains(&d) {
                    ok = true;
                    break;
                }
            }
            out.push(ok);
        }
        out
    }

    fn reference_partitioned(
        trace: &PartitionedTrace,
        interval: &Interval,
        is_until: bool,
    ) -> Vec<bool> {
        let mut groups: std::collections::BTreeMap<&PartitionTuple, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (idx, k) in trace.keys.iter().enumerate() {
            groups.entry(k).or_default().push(idx);
        }
        let mut out = vec![false; trace.ts.len()];
        for indices in groups.into_values() {
            let sub_ts: Vec<ExactRat> = indices.iter().map(|&i| trace.ts[i].clone()).collect();
            let sub_theta: Vec<bool> = indices.iter().map(|&i| trace.theta[i]).collect();
            let sub_eta: Vec<bool> = indices.iter().map(|&i| trace.eta[i]).collect();
            let verdicts = if is_until {
                seq_until_oracle(&sub_ts, &sub_theta, &sub_eta, interval)
            } else {
                seq_since_oracle(&sub_ts, &sub_theta, &sub_eta, interval)
            };
            for (orig_idx, v) in indices.into_iter().zip(verdicts) {
                out[orig_idx] = v;
            }
        }
        out
    }

    #[test]
    fn csr_partitioned_temporal_multi_tenant_parity_across_lengths_and_intervals() {
        let mut seed: u64 = 0x5EED_B5C9_1234_5678;
        let mut next_u32 = || -> u32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as u32
        };

        let intervals = vec![
            Interval::closed(ExactRat::zero(), ExactRat::zero()),
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
            Interval::closed(ExactRat::one(), ExactRat::from_i64(5)),
            Interval {
                left: ExactRat::new(1, 2),
                right: RightBound::Finite(ExactRat::new(7, 2)),
                left_open: true,
                right_open: true,
            },
            Interval {
                left: ExactRat::one(),
                right: RightBound::Finite(ExactRat::one()),
                left_open: true,
                right_open: false,
            }, // empty interval (1, 1]
            Interval::unbounded(ExactRat::new(1, 3), true),
        ];

        // 1. Empty trace
        let empty = PartitionedTrace {
            keys: vec![],
            ts: vec![],
            theta: vec![],
            eta: vec![],
        };
        assert_eq!(
            parallel_partitioned_temporal(&empty, &intervals[0], false, ScanMode::MergeRank),
            Vec::<bool>::new()
        );

        // 2. Single-key (K = 1) and all-unique (K = N) fast paths + exact boundary sizes (1, 2, 63, 64, 65, 130)
        for (num_tenants, total_events) in [
            (1usize, 90usize),
            (40usize, 40usize),
            (6usize, 420usize),
            (1200usize, 4500usize),
        ] {
            let mut cur_ts = vec![ExactRat::zero(); num_tenants];
            let mut keys = Vec::with_capacity(total_events);
            let mut ts = Vec::with_capacity(total_events);
            let mut theta = Vec::with_capacity(total_events);
            let mut eta = Vec::with_capacity(total_events);

            // Force skewed tenant lengths around 1, 2, 63, 64, 65, 130 when num_tenants == 6
            for idx in 0..total_events {
                let tid = if num_tenants == 6 {
                    if idx < 1 {
                        0
                    } else if idx < 3 {
                        1
                    } else if idx < 66 {
                        2
                    } else if idx < 130 {
                        3
                    } else if idx < 195 {
                        4
                    } else {
                        5
                    }
                } else if num_tenants == total_events {
                    idx
                } else {
                    (next_u32() as usize) % num_tenants
                };
                if next_u32() % 3 != 0 {
                    cur_ts[tid] = cur_ts[tid].add(&ExactRat::new(((next_u32() % 5) + 1) as i128, 2));
                }
                keys.push(PartitionTuple(vec![format!("tenant_{tid}")]));
                ts.push(cur_ts[tid].clone());
                theta.push(next_u32() % 4 != 0);
                eta.push(next_u32() % 3 == 0);
            }

            let trace = PartitionedTrace {
                keys,
                ts,
                theta,
                eta,
            };
            for iv in &intervals {
                for is_until in [false, true] {
                    let expected = reference_partitioned(&trace, iv, is_until);
                    for mode in [ScanMode::MergeRank, ScanMode::BinarySearch] {
                        let got = parallel_partitioned_temporal(&trace, iv, is_until, mode);
                        assert_eq!(
                            got, expected,
                            "mismatch k={num_tenants} n={total_events} is_until={is_until} mode={mode:?} iv={iv:?}"
                        );
                    }
                }
            }
        }
    }
}
