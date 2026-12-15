//! Multi-window Tier-2 Helly marshaling, exact CPU oracle evaluation,
//! and segmented range-reduction + sorted-exclusion probe (`[M-8]`).

use crv_core::num::ExactRat;
use crv_core::rqc::{LowerBound, UpperBound, helly_decide_bounds};
use crv_core::trace::exact_rat_is_wf;
use rayon::prelude::*;

use crate::marshal::{
    MarshalError, accumulate_rat_lcm, merge_lcm_results, scale_exact_rat_to_i128,
};
use crate::types::{
    CudaFallbackReason, CudaInputError, ExcludedEntryGpu, HellyBoundGpu, HellyMonoidGpu,
    HellyWindowQueryGpu, I128Gpu,
};

const MIN_HELLY_PARALLEL: usize = 2048;

#[derive(Debug, Clone)]
pub struct HellyEventInput {
    pub guard_ok: bool,
    pub lowers: Vec<LowerBound>,
    pub uppers: Vec<UpperBound>,
    pub excluded: Vec<ExactRat>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HellyWindowQuery {
    pub seg_id: usize,
    pub lo_idx: usize,
    pub stop_idx: usize,
    pub query_guard_ok: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MarshaledHellyBatch {
    seg_offsets: Vec<u32>,
    event_monoids: Vec<HellyMonoidGpu>,
    excluded_sorted: Vec<ExcludedEntryGpu>,
    queries: Vec<HellyWindowQueryGpu>,
}

impl MarshaledHellyBatch {
    pub fn try_new(
        seg_offsets: Vec<u32>,
        event_monoids: Vec<HellyMonoidGpu>,
        excluded_sorted: Vec<ExcludedEntryGpu>,
        queries: Vec<HellyWindowQueryGpu>,
    ) -> Result<Self, CudaInputError> {
        let batch = Self {
            seg_offsets,
            event_monoids,
            excluded_sorted,
            queries,
        };
        batch.validate()?;
        Ok(batch)
    }

    pub(crate) fn from_validated_parts(
        seg_offsets: Vec<u32>,
        event_monoids: Vec<HellyMonoidGpu>,
        excluded_sorted: Vec<ExcludedEntryGpu>,
        queries: Vec<HellyWindowQueryGpu>,
    ) -> Self {
        let batch = Self {
            seg_offsets,
            event_monoids,
            excluded_sorted,
            queries,
        };
        debug_assert!(batch.validate().is_ok());
        batch
    }

    pub fn validate(&self) -> Result<(), CudaInputError> {
        if self.seg_offsets.is_empty() {
            return Err(CudaInputError::InvalidHellyQuery(
                "seg_offsets must be non-empty",
            ));
        }
        let num_segments = self.seg_offsets.len() - 1;
        if (!self.queries.is_empty()
            || !self.event_monoids.is_empty()
            || !self.excluded_sorted.is_empty())
            && num_segments == 0
        {
            return Err(CudaInputError::InvalidHellyQuery(
                "non-empty Helly batch must have at least one segment",
            ));
        }
        if u32::try_from(num_segments).is_err() {
            return Err(CudaInputError::InvalidHellyQuery(
                "num_segments exceeds u32::MAX",
            ));
        }
        if self.seg_offsets[0] != 0 {
            return Err(CudaInputError::InvalidHellyQuery(
                "seg_offsets must start at 0",
            ));
        }
        for s in 0..num_segments {
            let s0 = self.seg_offsets[s];
            let s1 = self.seg_offsets[s + 1];
            if s0 > s1 {
                return Err(CudaInputError::InvalidHellyQuery(
                    "seg_offsets must be non-decreasing",
                ));
            }
            if (s1 - s0) > (u32::MAX / 2) {
                return Err(CudaInputError::InvalidHellyQuery(
                    "segment length exceeds u32::MAX / 2",
                ));
            }
        }
        if *self.seg_offsets.last().unwrap() as usize != self.event_monoids.len() {
            return Err(CudaInputError::InvalidHellyQuery(
                "seg_offsets tail must equal event_monoids.len()",
            ));
        }
        for m in &self.event_monoids {
            if m.guard_ok_u8() > 1
                || m.lo().present_u8() > 1
                || m.lo().strict_u8() > 1
                || m.hi().present_u8() > 1
                || m.hi().strict_u8() > 1
            {
                return Err(CudaInputError::InvalidHellyQuery(
                    "event_monoids contain non-canonical 0/1 flags",
                ));
            }
        }
        for q in &self.queries {
            let seg = q.seg_id() as usize;
            if seg >= num_segments {
                return Err(CudaInputError::InvalidHellyQuery(
                    "query seg_id out of range",
                ));
            }
            let s0 = self.seg_offsets[seg];
            let s1 = self.seg_offsets[seg + 1];
            if !(s0 <= q.lo_idx() && q.lo_idx() <= q.stop_idx() && q.stop_idx() <= s1) {
                return Err(CudaInputError::InvalidHellyQuery(
                    "query [lo_idx, stop_idx) must lie within segment bounds",
                ));
            }
            if q.empty_window_sat() > 1 {
                return Err(CudaInputError::InvalidHellyQuery(
                    "query empty_window_sat must be 0 or 1",
                ));
            }
        }
        for (i, e) in self.excluded_sorted.iter().enumerate() {
            let seg = e.seg_id() as usize;
            if seg >= num_segments {
                return Err(CudaInputError::InvalidHellyQuery(
                    "excluded entry seg_id out of range",
                ));
            }
            let s0 = self.seg_offsets[seg];
            let s1 = self.seg_offsets[seg + 1];
            if !(s0 <= e.event_idx() && e.event_idx() < s1) {
                return Err(CudaInputError::InvalidHellyQuery(
                    "excluded entry event_idx must lie within segment bounds",
                ));
            }
            if i > 0 && self.excluded_sorted[i - 1] > *e {
                return Err(CudaInputError::InvalidHellyQuery(
                    "excluded_sorted must be lexicographically sorted",
                ));
            }
        }
        Ok(())
    }

    #[inline]
    pub fn seg_offsets(&self) -> &[u32] {
        &self.seg_offsets
    }

    #[inline]
    pub fn event_monoids(&self) -> &[HellyMonoidGpu] {
        &self.event_monoids
    }

    #[inline]
    pub fn excluded_sorted(&self) -> &[ExcludedEntryGpu] {
        &self.excluded_sorted
    }

    #[inline]
    pub fn queries(&self) -> &[HellyWindowQueryGpu] {
        &self.queries
    }
}

fn validate_helly_seg_offsets(
    seg_offsets: &[usize],
    num_events: usize,
) -> Result<(), CudaInputError> {
    if seg_offsets.is_empty() || seg_offsets[0] != 0 || *seg_offsets.last().unwrap() != num_events {
        return Err(CudaInputError::InvalidHellyQuery(
            "seg_offsets must span 0..events.len()",
        ));
    }
    for s in 0..(seg_offsets.len() - 1) {
        if seg_offsets[s] > seg_offsets[s + 1] {
            return Err(CudaInputError::InvalidHellyQuery(
                "seg_offsets must be non-decreasing",
            ));
        }
    }
    Ok(())
}

#[inline]
fn validate_helly_event_wf(ev: &HellyEventInput) -> Result<(), CudaInputError> {
    for lb in &ev.lowers {
        if let LowerBound::Finite { val, .. } = lb
            && !exact_rat_is_wf(val)
        {
            return Err(CudaInputError::MalformedRational(
                "Helly lower bound denominator must be positive",
            ));
        }
    }
    for ub in &ev.uppers {
        if let UpperBound::Finite { val, .. } = ub
            && !exact_rat_is_wf(val)
        {
            return Err(CudaInputError::MalformedRational(
                "Helly upper bound denominator must be positive",
            ));
        }
    }
    for ex in &ev.excluded {
        if !exact_rat_is_wf(ex) {
            return Err(CudaInputError::MalformedRational(
                "Helly excluded value denominator must be positive",
            ));
        }
    }
    Ok(())
}

#[inline]
fn validate_helly_query(
    seg_offsets: &[usize],
    num_segs: usize,
    q: &HellyWindowQuery,
) -> Result<(), CudaInputError> {
    if q.seg_id >= num_segs {
        return Err(CudaInputError::InvalidHellyQuery(
            "query seg_id out of range",
        ));
    }
    let s_start = seg_offsets[q.seg_id];
    let s_end = seg_offsets[q.seg_id + 1];
    if !(s_start <= q.lo_idx && q.lo_idx <= q.stop_idx && q.stop_idx <= s_end) {
        return Err(CudaInputError::InvalidHellyQuery(
            "query [lo_idx, stop_idx) must lie within segment bounds",
        ));
    }
    Ok(())
}

fn validate_helly_queries(
    seg_offsets: &[usize],
    queries: &[HellyWindowQuery],
) -> Result<(), CudaInputError> {
    let num_segs = seg_offsets.len() - 1;
    if queries.len() >= MIN_HELLY_PARALLEL {
        queries
            .par_iter()
            .try_for_each(|q| validate_helly_query(seg_offsets, num_segs, q))
    } else {
        for q in queries {
            validate_helly_query(seg_offsets, num_segs, q)?;
        }
        Ok(())
    }
}

pub fn validate_helly_inputs(
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Result<(), CudaInputError> {
    validate_helly_seg_offsets(seg_offsets, events.len())?;
    if events.len() >= MIN_HELLY_PARALLEL {
        events.par_iter().try_for_each(validate_helly_event_wf)?;
    } else {
        for ev in events {
            validate_helly_event_wf(ev)?;
        }
    }
    validate_helly_queries(seg_offsets, queries)
}

pub(crate) fn eval_helly_queries_exact_unchecked(
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Vec<(bool, bool)> {
    let mut out = Vec::with_capacity(queries.len());
    for q in queries {
        let mut guards = q.query_guard_ok;
        let mut lo = LowerBound::NegInf;
        let mut hi = UpperBound::PosInf;
        for ev in &events[q.lo_idx..q.stop_idx] {
            guards &= ev.guard_ok;
            if !guards {
                break;
            }
            for lb in &ev.lowers {
                lo = lo.max_bound(lb);
            }
            for ub in &ev.uppers {
                hi = hi.min_bound(ub);
            }
        }
        if !guards {
            out.push((false, false));
            continue;
        }
        let (sat_no_excl, is_singleton) = helly_decide_bounds(&lo, &hi, &[]);
        if !is_singleton {
            out.push((sat_no_excl, false));
        } else {
            let excluded: Vec<ExactRat> = events[q.lo_idx..q.stop_idx]
                .iter()
                .flat_map(|ev| ev.excluded.iter().cloned())
                .collect();
            out.push(helly_decide_bounds(&lo, &hi, &excluded));
        }
    }
    out
}

/// Exact `crv-core` Tier-2 Helly evaluation over window slices `[lo_idx, stop_idx)` (`CRV.hellyDecideQ`).
/// Returns `(sat, scanned_excluded)` per query.
pub fn eval_helly_queries_exact(
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Result<Vec<(bool, bool)>, CudaInputError> {
    validate_helly_inputs(seg_offsets, events, queries)?;
    Ok(eval_helly_queries_exact_unchecked(events, queries))
}

#[inline]
fn accumulate_event_lcm(
    mut acc: Result<u128, MarshalError>,
    ev: &HellyEventInput,
) -> Result<u128, MarshalError> {
    for lb in &ev.lowers {
        if let LowerBound::Finite { val, .. } = lb {
            acc = accumulate_rat_lcm(acc, val);
            if matches!(acc, Err(MarshalError::Input(_))) {
                return acc;
            }
        }
    }
    for ub in &ev.uppers {
        if let UpperBound::Finite { val, .. } = ub {
            acc = accumulate_rat_lcm(acc, val);
            if matches!(acc, Err(MarshalError::Input(_))) {
                return acc;
            }
        }
    }
    for ex in &ev.excluded {
        acc = accumulate_rat_lcm(acc, ex);
        if matches!(acc, Err(MarshalError::Input(_))) {
            return acc;
        }
    }
    acc
}

#[inline]
fn scale_event_monoid(
    ev: &HellyEventInput,
    common_den_z: u128,
) -> Result<HellyMonoidGpu, MarshalError> {
    let mut lo = HellyBoundGpu::NONE;
    for lb in &ev.lowers {
        if let LowerBound::Finite { val, strict } = lb {
            let s = scale_exact_rat_to_i128(val, common_den_z)?;
            lo = HellyBoundGpu::max_lower(
                lo,
                HellyBoundGpu::finite(I128Gpu::from_i128(s), *strict),
            );
        }
    }
    let mut hi = HellyBoundGpu::NONE;
    for ub in &ev.uppers {
        if let UpperBound::Finite { val, strict } = ub {
            let s = scale_exact_rat_to_i128(val, common_den_z)?;
            hi = HellyBoundGpu::min_upper(
                hi,
                HellyBoundGpu::finite(I128Gpu::from_i128(s), *strict),
            );
        }
    }
    Ok(HellyMonoidGpu::new(ev.guard_ok, lo, hi))
}

fn build_segment_excluded(
    seg_id: u32,
    start: usize,
    end: usize,
    events: &[HellyEventInput],
    common_den_z: u128,
) -> Result<Vec<ExcludedEntryGpu>, MarshalError> {
    if start == end {
        return Ok(Vec::new());
    }
    let mut local_excl = if end - start >= MIN_HELLY_PARALLEL {
        let per_chunk: Vec<Vec<ExcludedEntryGpu>> = events[start..end]
            .par_chunks(1024)
            .enumerate()
            .map(|(chunk_idx, chunk)| {
                let base_idx = start + chunk_idx * 1024;
                let mut out = Vec::new();
                for (local_i, ev) in chunk.iter().enumerate() {
                    let event_idx = (base_idx + local_i) as u32;
                    for ex in &ev.excluded {
                        let s = scale_exact_rat_to_i128(ex, common_den_z)?;
                        out.push(ExcludedEntryGpu::new(
                            I128Gpu::from_i128(s),
                            seg_id,
                            event_idx,
                        ));
                    }
                }
                Ok(out)
            })
            .collect::<Result<Vec<_>, MarshalError>>()?;
        let total: usize = per_chunk.iter().map(Vec::len).sum();
        let mut combined = Vec::with_capacity(total);
        for chunk in per_chunk {
            combined.extend_from_slice(&chunk);
        }
        combined
    } else {
        let mut out = Vec::new();
        for (local_i, ev) in events[start..end].iter().enumerate() {
            let event_idx = (start + local_i) as u32;
            for ex in &ev.excluded {
                let s = scale_exact_rat_to_i128(ex, common_den_z)?;
                out.push(ExcludedEntryGpu::new(
                    I128Gpu::from_i128(s),
                    seg_id,
                    event_idx,
                ));
            }
        }
        out
    };
    if local_excl.len() >= MIN_HELLY_PARALLEL {
        local_excl.par_sort_unstable();
    } else if local_excl.len() > 1 {
        local_excl.sort_unstable();
    }
    Ok(local_excl)
}

/// Marshal per-event Helly constraints and queries into canonical scaled `I128Gpu` arrays
/// plus lexicographically sorted `ExcludedEntryGpu` entries (`(seg_id, val, event_idx)`).
pub fn marshal_helly_batch(
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Result<MarshaledHellyBatch, MarshalError> {
    validate_helly_seg_offsets(seg_offsets, events.len())?;

    let n = events.len();
    let common_den_res = if n >= MIN_HELLY_PARALLEL {
        events
            .par_iter()
            .fold(|| Ok(1u128), accumulate_event_lcm)
            .reduce(|| Ok(1u128), merge_lcm_results)
    } else {
        events.iter().fold(Ok(1u128), accumulate_event_lcm)
    };

    let common_den_z = match common_den_res {
        Err(MarshalError::Input(e)) => return Err(MarshalError::Input(e)),
        Err(MarshalError::Fallback(reason)) => {
            validate_helly_queries(seg_offsets, queries)?;
            return Err(MarshalError::Fallback(reason));
        }
        Ok(d) => {
            validate_helly_queries(seg_offsets, queries)?;
            d
        }
    };

    if u32::try_from(n).is_err()
        || u32::try_from(seg_offsets.len().saturating_sub(1)).is_err()
        || u32::try_from(queries.len()).is_err()
        || (0..seg_offsets.len().saturating_sub(1))
            .any(|s| seg_offsets[s + 1] - seg_offsets[s] > (u32::MAX / 2) as usize)
    {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }

    let num_segs = seg_offsets.len() - 1;
    let (event_monoids, excluded_sorted) = if n >= MIN_HELLY_PARALLEL {
        let event_monoids: Vec<HellyMonoidGpu> = events
            .par_iter()
            .map(|ev| scale_event_monoid(ev, common_den_z))
            .collect::<Result<Vec<_>, MarshalError>>()?;

        let per_seg_excl: Vec<Vec<ExcludedEntryGpu>> = if num_segs > 1 {
            (0..num_segs)
                .into_par_iter()
                .map(|seg_idx| {
                    build_segment_excluded(
                        seg_idx as u32,
                        seg_offsets[seg_idx],
                        seg_offsets[seg_idx + 1],
                        events,
                        common_den_z,
                    )
                })
                .collect::<Result<Vec<_>, MarshalError>>()?
        } else if num_segs == 1 {
            vec![build_segment_excluded(
                0,
                seg_offsets[0],
                seg_offsets[1],
                events,
                common_den_z,
            )?]
        } else {
            Vec::new()
        };
        let total_excl: usize = per_seg_excl.iter().map(Vec::len).sum();
        let mut excluded_sorted = Vec::with_capacity(total_excl);
        for seg_excl in per_seg_excl {
            excluded_sorted.extend_from_slice(&seg_excl);
        }
        (event_monoids, excluded_sorted)
    } else {
        let mut event_monoids = Vec::with_capacity(n);
        let mut excluded_sorted = Vec::new();
        for (seg_idx, w) in seg_offsets.windows(2).enumerate() {
            let seg_id = seg_idx as u32;
            for (local_i, ev) in events[w[0]..w[1]].iter().enumerate() {
                let idx = w[0] + local_i;
                event_monoids.push(scale_event_monoid(ev, common_den_z)?);
                for ex in &ev.excluded {
                    let s = scale_exact_rat_to_i128(ex, common_den_z)?;
                    excluded_sorted.push(ExcludedEntryGpu::new(
                        I128Gpu::from_i128(s),
                        seg_id,
                        idx as u32,
                    ));
                }
            }
        }
        excluded_sorted.sort_unstable();
        (event_monoids, excluded_sorted)
    };

    let queries_gpu = if queries.len() >= MIN_HELLY_PARALLEL {
        queries
            .par_iter()
            .map(|q| {
                HellyWindowQueryGpu::new(
                    q.seg_id as u32,
                    q.lo_idx as u32,
                    q.stop_idx as u32,
                    q.query_guard_ok,
                )
            })
            .collect()
    } else {
        queries
            .iter()
            .map(|q| {
                HellyWindowQueryGpu::new(
                    q.seg_id as u32,
                    q.lo_idx as u32,
                    q.stop_idx as u32,
                    q.query_guard_ok,
                )
            })
            .collect()
    };
    let seg_offsets_u32 = if seg_offsets.len() >= MIN_HELLY_PARALLEL {
        seg_offsets.par_iter().map(|&o| o as u32).collect()
    } else {
        seg_offsets.iter().map(|&o| o as u32).collect()
    };

    Ok(MarshaledHellyBatch::from_validated_parts(
        seg_offsets_u32,
        event_monoids,
        excluded_sorted,
        queries_gpu,
    ))
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;
    use num_rational::BigRational;

    use super::*;
    use crate::backend::{CpuSimBackend, GpuTemporalBackend};

    fn make_helly_events(n: usize) -> Vec<HellyEventInput> {
        (0..n)
            .map(|i| {
                let base = (i % 13) as i128 - 6;
                let lowers = if i % 3 == 0 {
                    vec![LowerBound::Finite {
                        val: ExactRat::new(base, 2),
                        strict: i % 2 == 0,
                    }]
                } else {
                    vec![]
                };
                let uppers = if i % 4 == 0 {
                    vec![UpperBound::Finite {
                        val: ExactRat::new(base + 5, 3),
                        strict: i % 5 == 0,
                    }]
                } else {
                    vec![]
                };
                // Unsorted excluded values (including negative and duplicate entries).
                let excluded = if i % 2 == 0 {
                    vec![
                        ExactRat::new(base + 3, 2),
                        ExactRat::new(base - 1, 3),
                        ExactRat::new(base, 2),
                    ]
                } else {
                    vec![]
                };
                HellyEventInput {
                    guard_ok: i % 19 != 0,
                    lowers,
                    uppers,
                    excluded,
                }
            })
            .collect()
    }

    #[test]
    fn helly_parallel_marshal_parity_multi_segment_and_single_segment() {
        // 1. Multi-segment (>= 2048) including empty segments.
        let n = 4_096;
        let events = make_helly_events(n);
        let mut seg_offsets = vec![0usize];
        let mut cur = 0usize;
        let mut seg_idx = 0usize;
        while cur < n {
            if seg_idx % 7 == 2 {
                // Empty segment
                seg_offsets.push(cur);
            } else {
                cur = (cur + 9).min(n);
                seg_offsets.push(cur);
            }
            seg_idx += 1;
        }
        let num_segs = seg_offsets.len() - 1;
        let mut queries = Vec::new();
        for s in 0..num_segs {
            let s0 = seg_offsets[s];
            let s1 = seg_offsets[s + 1];
            queries.push(HellyWindowQuery {
                seg_id: s,
                lo_idx: s0,
                stop_idx: s0,
                query_guard_ok: s % 2 == 0,
            });
            if s1 > s0 {
                queries.push(HellyWindowQuery {
                    seg_id: s,
                    lo_idx: s0,
                    stop_idx: s1,
                    query_guard_ok: true,
                });
            }
        }

        let batch = marshal_helly_batch(&seg_offsets, &events, &queries).unwrap();
        batch.validate().unwrap();
        assert!(batch.excluded_sorted().windows(2).all(|w| w[0] <= w[1]));

        let sim = CpuSimBackend::default();
        let sim_out = sim.launch_helly_queries(&batch).unwrap();
        let exact_out = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
        assert_eq!(sim_out, exact_out);

        // 2. Single giant segment (>= 2048).
        let single_seg = [0usize, n];
        let single_qs = vec![
            HellyWindowQuery {
                seg_id: 0,
                lo_idx: 10,
                stop_idx: 2500,
                query_guard_ok: true,
            },
            HellyWindowQuery {
                seg_id: 0,
                lo_idx: 1,
                stop_idx: 4000,
                query_guard_ok: true,
            },
        ];
        let single_batch = marshal_helly_batch(&single_seg, &events, &single_qs).unwrap();
        single_batch.validate().unwrap();
        assert_eq!(
            sim.launch_helly_queries(&single_batch).unwrap(),
            eval_helly_queries_exact(&single_seg, &events, &single_qs).unwrap()
        );
    }

    #[test]
    fn helly_parallel_m1_malformed_beats_nonsmall_and_invalid_query() {
        let n = 3_000;
        let mut events = make_helly_events(n);
        events[0].excluded.push(ExactRat::from_big_rational(BigRational::new(
            BigInt::from(1) << 150,
            BigInt::from(3),
        )));
        // NonSmallRational at 0 + InvalidHellyQuery must yield InvalidHellyQuery ([M-1]).
        let bad_queries = [HellyWindowQuery {
            seg_id: 99,
            lo_idx: 0,
            stop_idx: 1,
            query_guard_ok: true,
        }];
        assert!(matches!(
            marshal_helly_batch(&[0, n], &events, &bad_queries),
            Err(MarshalError::Input(CudaInputError::InvalidHellyQuery(_)))
        ));

        // NonSmallRational at 0 + MalformedRational at 2500 must yield MalformedRational ([M-1]).
        events[2_500].uppers.push(UpperBound::Finite {
            val: ExactRat::Small { num: 1, den: -3 },
            strict: false,
        });
        assert!(matches!(
            marshal_helly_batch(&[0, n], &events, &bad_queries),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));

        // Repairing 2500 and removing bad queries yields NonSmallRational fallback.
        events[2_500].uppers.pop();
        assert_eq!(
            marshal_helly_batch(&[0, n], &events, &[]),
            Err(MarshalError::Fallback(CudaFallbackReason::NonSmallRational))
        );

        // ScaledValueOverflow in parallel event scaling.
        let mut ov_events = make_helly_events(n);
        ov_events[2_800].excluded.push(ExactRat::from_i128(i128::MAX));
        assert_eq!(
            marshal_helly_batch(&[0, n], &ov_events, &[]),
            Err(MarshalError::Fallback(
                CudaFallbackReason::ScaledValueOverflow
            ))
        );
    }
}
