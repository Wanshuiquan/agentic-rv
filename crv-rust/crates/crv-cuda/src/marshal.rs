//! Input validation, common-denominator `u128` LCM scaling, and SoA CSR packing.

use std::collections::BTreeMap;

use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::trace::exact_rat_is_wf;
use crv_parallel::PartitionTuple;

use crate::types::{
    CsrTraceBatch, CudaFallbackReason, CudaInputError, FLAG_ETA, FLAG_THETA, I128Gpu, IntervalGpu,
    U128Gpu,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MarshalError {
    Input(CudaInputError),
    Fallback(CudaFallbackReason),
}

impl From<CudaInputError> for MarshalError {
    fn from(e: CudaInputError) -> Self {
        MarshalError::Input(e)
    }
}

impl From<CudaFallbackReason> for MarshalError {
    fn from(e: CudaFallbackReason) -> Self {
        MarshalError::Fallback(e)
    }
}

pub fn gcd_positive_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

pub(crate) fn scale_exact_rat_to_i128(
    r: &ExactRat,
    common_den: u128,
) -> Result<i128, MarshalError> {
    if !exact_rat_is_wf(r) {
        return Err(CudaInputError::MalformedRational("rational denominator must be positive").into());
    }
    let ExactRat::Small { num, den } = r else {
        return Err(CudaFallbackReason::NonSmallRational.into());
    };
    if *den <= 0 {
        return Err(CudaInputError::MalformedRational("rational denominator must be positive").into());
    }
    let factor = common_den / (*den as u128);
    let abs_scaled = num
        .unsigned_abs()
        .checked_mul(factor)
        .ok_or(MarshalError::Fallback(
            CudaFallbackReason::ScaledValueOverflow,
        ))?;
    if *num >= 0 {
        i128::try_from(abs_scaled)
            .map_err(|_| MarshalError::Fallback(CudaFallbackReason::ScaledValueOverflow))
    } else if abs_scaled == (i128::MAX as u128) + 1 {
        Ok(i128::MIN)
    } else if abs_scaled <= i128::MAX as u128 {
        Ok(-(abs_scaled as i128))
    } else {
        Err(CudaFallbackReason::ScaledValueOverflow.into())
    }
}

pub(crate) fn compute_common_den<'a, I>(vals: I) -> Result<u128, MarshalError>
where
    I: IntoIterator<Item = &'a ExactRat>,
{
    let mut lcm_den: u128 = 1;
    for r in vals {
        if !exact_rat_is_wf(r) {
            return Err(
                CudaInputError::MalformedRational("rational denominator must be positive").into(),
            );
        }
        let ExactRat::Small { den, .. } = r else {
            return Err(CudaFallbackReason::NonSmallRational.into());
        };
        if *den <= 0 {
            return Err(
                CudaInputError::MalformedRational("rational denominator must be positive").into(),
            );
        }
        let d = *den as u128;
        let g = gcd_positive_u128(lcm_den, d);
        lcm_den = (lcm_den / g)
            .checked_mul(d)
            .ok_or(MarshalError::Fallback(
                CudaFallbackReason::CommonDenominatorOverflow,
            ))?;
    }
    Ok(lcm_den)
}

fn scale_interval(interval: &Interval, common_den: u128) -> Result<IntervalGpu, MarshalError> {
    if !interval.is_well_formed() {
        return Err(CudaInputError::MalformedInterval.into());
    }
    let left_i = scale_exact_rat_to_i128(&interval.left, common_den)?;
    if left_i < 0 {
        return Err(CudaInputError::MalformedInterval.into());
    }
    let left = U128Gpu::from_u128(left_i as u128);
    let right = match &interval.right {
        RightBound::Infinite => None,
        RightBound::Finite(u) => {
            let right_i = scale_exact_rat_to_i128(u, common_den)?;
            if right_i < 0 {
                return Err(CudaInputError::MalformedInterval.into());
            }
            Some(U128Gpu::from_u128(right_i as u128))
        }
    };
    Ok(IntervalGpu::try_new(
        left,
        right,
        interval.left_open,
        interval.right_open,
    )?)
}

pub fn validate_single_trace_inputs(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(), CudaInputError> {
    let n = ts.len();
    if theta.len() != n || eta.len() != n {
        return Err(CudaInputError::MismatchedLengths);
    }
    if !interval.is_well_formed() {
        return Err(CudaInputError::MalformedInterval);
    }
    for t in ts {
        if !exact_rat_is_wf(t) {
            return Err(CudaInputError::MalformedRational(
                "timestamp denominator must be positive",
            ));
        }
    }
    for i in 1..n {
        if ts[i] < ts[i - 1] {
            return Err(CudaInputError::NonMonotoneTimestamp {
                segment: 0,
                index: i,
            });
        }
    }
    Ok(())
}

pub fn validate_partitioned_trace_inputs<'a>(
    keys: &'a [PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<Vec<Vec<usize>>, CudaInputError> {
    let n = ts.len();
    if keys.len() != n || theta.len() != n || eta.len() != n {
        return Err(CudaInputError::MismatchedLengths);
    }
    if !interval.is_well_formed() {
        return Err(CudaInputError::MalformedInterval);
    }
    for t in ts {
        if !exact_rat_is_wf(t) {
            return Err(CudaInputError::MalformedRational(
                "timestamp denominator must be positive",
            ));
        }
    }
    let mut groups: BTreeMap<&'a PartitionTuple, Vec<usize>> = BTreeMap::new();
    for (idx, k) in keys.iter().enumerate() {
        groups.entry(k).or_default().push(idx);
    }
    let segments: Vec<Vec<usize>> = groups.into_values().collect();
    for (seg_id, indices) in segments.iter().enumerate() {
        for w in 1..indices.len() {
            if ts[indices[w]] < ts[indices[w - 1]] {
                return Err(CudaInputError::NonMonotoneTimestamp {
                    segment: seg_id,
                    index: indices[w],
                });
            }
        }
    }
    Ok(segments)
}

/// Marshal a validated single monotone trace and interval into exact SoA CSR buffers.
pub fn marshal_single_trace(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    validate_single_trace_inputs(ts, theta, eta, interval)?;
    let n = ts.len();
    if u32::try_from(n).is_err() {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }

    let mut extra = vec![&interval.left];
    if let RightBound::Finite(u) = &interval.right {
        extra.push(u);
    }
    let common_den = compute_common_den(ts.iter().chain(extra.into_iter()))?;
    let iv_gpu = scale_interval(interval, common_den)?;

    if n == 0 {
        let batch = CsrTraceBatch::try_new(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![0],
            Vec::new(),
            Vec::new(),
            0,
        )?;
        return Ok((batch, iv_gpu));
    }

    let mut ts_lo = Vec::with_capacity(n);
    let mut ts_hi = Vec::with_capacity(n);
    let mut flags = Vec::with_capacity(n);
    let mut orig_indices = Vec::with_capacity(n);

    for i in 0..n {
        let scaled = scale_exact_rat_to_i128(&ts[i], common_den)?;
        let gpu_t = I128Gpu::from_i128(scaled);
        ts_lo.push(gpu_t.lo);
        ts_hi.push(gpu_t.hi);
        let f = (if theta[i] { FLAG_THETA } else { 0 }) | (if eta[i] { FLAG_ETA } else { 0 });
        flags.push(f);
        orig_indices.push(i as u32);
    }

    let batch = CsrTraceBatch::try_new(
        ts_lo,
        ts_hi,
        flags,
        vec![0u32, n as u32],
        vec![0u32; n],
        orig_indices,
        n,
    )?;
    Ok((batch, iv_gpu))
}

/// Marshal a validated key-partitioned trace into a flattened multi-segment CSR batch.
pub fn marshal_partitioned_trace(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    let segments = validate_partitioned_trace_inputs(keys, ts, theta, eta, interval)?;
    let n = ts.len();
    if u32::try_from(n).is_err() || u32::try_from(segments.len()).is_err() {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }

    let mut extra = vec![&interval.left];
    if let RightBound::Finite(u) = &interval.right {
        extra.push(u);
    }
    let common_den = compute_common_den(ts.iter().chain(extra.into_iter()))?;
    let iv_gpu = scale_interval(interval, common_den)?;

    if n == 0 {
        let batch = CsrTraceBatch::try_new(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![0],
            Vec::new(),
            Vec::new(),
            0,
        )?;
        return Ok((batch, iv_gpu));
    }

    let mut ts_lo = Vec::with_capacity(n);
    let mut ts_hi = Vec::with_capacity(n);
    let mut flags = Vec::with_capacity(n);
    let mut orig_indices = Vec::with_capacity(n);
    let mut seg_ids = Vec::with_capacity(n);
    let mut seg_offsets = Vec::with_capacity(segments.len() + 1);
    seg_offsets.push(0u32);

    for (seg_id, indices) in segments.into_iter().enumerate() {
        let seg_u32 = seg_id as u32;
        for orig_idx in indices {
            let scaled = scale_exact_rat_to_i128(&ts[orig_idx], common_den)?;
            let gpu_t = I128Gpu::from_i128(scaled);
            ts_lo.push(gpu_t.lo);
            ts_hi.push(gpu_t.hi);
            let f = (if theta[orig_idx] { FLAG_THETA } else { 0 })
                | (if eta[orig_idx] { FLAG_ETA } else { 0 });
            flags.push(f);
            orig_indices.push(orig_idx as u32);
            seg_ids.push(seg_u32);
        }
        seg_offsets.push(ts_lo.len() as u32);
    }

    let batch = CsrTraceBatch::try_new(
        ts_lo,
        ts_hi,
        flags,
        seg_offsets,
        seg_ids,
        orig_indices,
        n,
    )?;
    Ok((batch, iv_gpu))
}
