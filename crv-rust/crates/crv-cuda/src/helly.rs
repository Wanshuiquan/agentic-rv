//! Multi-window Tier-2 Helly marshaling, exact CPU oracle evaluation,
//! and segmented range-reduction + sorted-exclusion probe (`[M-8]`).

use crv_core::num::ExactRat;
use crv_core::rqc::{LowerBound, UpperBound, helly_decide};
use crv_core::trace::exact_rat_is_wf;

use crate::marshal::{MarshalError, compute_common_den, scale_exact_rat_to_i128};
use crate::types::{
    CudaFallbackReason, CudaInputError, ExcludedEntryGpu, HellyBoundGpu, HellyMonoidGpu,
    HellyWindowQueryGpu, I128Gpu,
};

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

pub fn validate_helly_inputs(
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Result<(), CudaInputError> {
    let n = events.len();
    if seg_offsets.is_empty() || seg_offsets[0] != 0 || *seg_offsets.last().unwrap() != n {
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
    for ev in events {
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
    }
    let num_segs = seg_offsets.len() - 1;
    for q in queries {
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
    }
    Ok(())
}

/// Exact `crv-core` Tier-2 Helly evaluation over window slices `[lo_idx, stop_idx)` (`CRV.hellyDecideQ`).
/// Returns `(sat, scanned_excluded)` per query.
pub fn eval_helly_queries_exact(
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Result<Vec<(bool, bool)>, CudaInputError> {
    validate_helly_inputs(seg_offsets, events, queries)?;
    let mut out = Vec::with_capacity(queries.len());
    for q in queries {
        let mut guards = q.query_guard_ok;
        let mut lowers = Vec::new();
        let mut uppers = Vec::new();
        let mut excluded = Vec::new();
        for ev in &events[q.lo_idx..q.stop_idx] {
            guards &= ev.guard_ok;
            lowers.extend(ev.lowers.iter().cloned());
            uppers.extend(ev.uppers.iter().cloned());
            excluded.extend(ev.excluded.iter().cloned());
        }
        let (sat, scanned_ghost) = helly_decide(guards, &lowers, &uppers, &excluded);
        let _ = scanned_ghost;
        let scanned_singleton = match (
            lowers
                .iter()
                .fold(LowerBound::NegInf, |acc, x| acc.max_bound(x)),
            uppers
                .iter()
                .fold(UpperBound::PosInf, |acc, x| acc.min_bound(x)),
        ) {
            (
                LowerBound::Finite { val: l, strict: false },
                UpperBound::Finite { val: u, strict: false },
            ) => guards && l.eq_rat(&u),
            _ => false,
        };
        out.push((sat, scanned_singleton));
    }
    Ok(out)
}

/// Marshal per-event Helly constraints and queries into canonical scaled `I128Gpu` arrays
/// plus lexicographically sorted `ExcludedEntryGpu` entries (`(seg_id, val, event_idx)`).
pub fn marshal_helly_batch(
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
) -> Result<MarshaledHellyBatch, MarshalError> {
    validate_helly_inputs(seg_offsets, events, queries)?;
    let n = events.len();
    if u32::try_from(n).is_err()
        || u32::try_from(seg_offsets.len().saturating_sub(1)).is_err()
        || u32::try_from(queries.len()).is_err()
        || (0..seg_offsets.len().saturating_sub(1))
            .any(|s| seg_offsets[s + 1] - seg_offsets[s] > (u32::MAX / 2) as usize)
    {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }

    let mut rat_refs: Vec<&ExactRat> = Vec::new();
    for ev in events {
        for lb in &ev.lowers {
            if let LowerBound::Finite { val, .. } = lb {
                rat_refs.push(val);
            }
        }
        for ub in &ev.uppers {
            if let UpperBound::Finite { val, .. } = ub {
                rat_refs.push(val);
            }
        }
        for ex in &ev.excluded {
            rat_refs.push(ex);
        }
    }
    let common_den_z = compute_common_den(rat_refs)?;

    let mut event_monoids = Vec::with_capacity(n);
    let mut excluded_sorted = Vec::new();
    let num_segs = seg_offsets.len() - 1;

    // Precompute segment assignment per event.
    let mut seg_of_event = vec![0u32; n];
    for s in 0..num_segs {
        for idx in seg_offsets[s]..seg_offsets[s + 1] {
            seg_of_event[idx] = s as u32;
        }
    }

    for (idx, ev) in events.iter().enumerate() {
        let mut m = HellyMonoidGpu::new(ev.guard_ok, HellyBoundGpu::NONE, HellyBoundGpu::NONE);
        for lb in &ev.lowers {
            let b = match lb {
                LowerBound::NegInf => HellyBoundGpu::NONE,
                LowerBound::Finite { val, strict } => {
                    let s = scale_exact_rat_to_i128(val, common_den_z)?;
                    HellyBoundGpu::finite(I128Gpu::from_i128(s), *strict)
                }
            };
            m = m.combine(HellyMonoidGpu::new(true, b, HellyBoundGpu::NONE));
        }
        for ub in &ev.uppers {
            let b = match ub {
                UpperBound::PosInf => HellyBoundGpu::NONE,
                UpperBound::Finite { val, strict } => {
                    let s = scale_exact_rat_to_i128(val, common_den_z)?;
                    HellyBoundGpu::finite(I128Gpu::from_i128(s), *strict)
                }
            };
            m = m.combine(HellyMonoidGpu::new(true, HellyBoundGpu::NONE, b));
        }
        event_monoids.push(m);

        let seg_id = seg_of_event[idx];
        for ex in &ev.excluded {
            let s = scale_exact_rat_to_i128(ex, common_den_z)?;
            excluded_sorted.push(ExcludedEntryGpu::new(
                I128Gpu::from_i128(s),
                seg_id,
                idx as u32,
            ));
        }
    }
    excluded_sorted.sort();

    let queries_gpu = queries
        .iter()
        .map(|q| {
            HellyWindowQueryGpu::new(
                q.seg_id as u32,
                q.lo_idx as u32,
                q.stop_idx as u32,
                q.query_guard_ok,
            )
        })
        .collect();

    Ok(MarshaledHellyBatch::try_new(
        seg_offsets.iter().map(|&o| o as u32).collect(),
        event_monoids,
        excluded_sorted,
        queries_gpu,
    )?)
}
