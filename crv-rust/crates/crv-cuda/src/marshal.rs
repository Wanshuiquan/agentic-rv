//! Input validation, common-denominator `u128` LCM scaling, and SoA CSR packing.

use std::collections::{BTreeMap, HashMap};

use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::trace::exact_rat_is_wf;
use crv_parallel::PartitionTuple;
use rayon::prelude::*;

use crate::types::{
    CsrTraceBatch, CudaFallbackReason, CudaInputError, FLAG_ETA, FLAG_THETA, I128Gpu, IntervalGpu,
    U128Gpu,
};

const MIN_MARSHAL_PARALLEL: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FlatPartitionSegments {
    pub(crate) seg_offsets: Vec<u32>,
    pub(crate) flat_indices: Vec<u32>,
}

impl FlatPartitionSegments {
    #[inline]
    pub(crate) fn num_segments(&self) -> usize {
        self.seg_offsets.len().saturating_sub(1)
    }
}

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

#[inline]
fn extract_small_wf(r: &ExactRat) -> Result<(i128, u128), MarshalError> {
    if !exact_rat_is_wf(r) {
        return Err(
            CudaInputError::MalformedRational("rational denominator must be positive").into(),
        );
    }
    match r {
        ExactRat::Small { num, den } => Ok((*num, *den as u128)),
        ExactRat::Big(_) => Err(CudaFallbackReason::NonSmallRational.into()),
    }
}

pub(crate) fn scale_exact_rat_to_i128(
    r: &ExactRat,
    common_den: u128,
) -> Result<i128, MarshalError> {
    let (num, den) = extract_small_wf(r)?;
    let factor = common_den / den;
    let abs_scaled = num
        .unsigned_abs()
        .checked_mul(factor)
        .ok_or(MarshalError::Fallback(
            CudaFallbackReason::ScaledValueOverflow,
        ))?;
    if num >= 0 {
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

#[inline]
pub(crate) fn accumulate_rat_lcm(
    acc: Result<u128, MarshalError>,
    r: &ExactRat,
) -> Result<u128, MarshalError> {
    match acc {
        Err(MarshalError::Input(_)) => acc,
        Err(MarshalError::Fallback(_)) => {
            if !exact_rat_is_wf(r) {
                Err(CudaInputError::MalformedRational(
                    "rational denominator must be positive",
                )
                .into())
            } else {
                acc
            }
        }
        Ok(lcm_den) => {
            let (_, d) = extract_small_wf(r)?;
            let g = gcd_positive_u128(lcm_den, d);
            (lcm_den / g)
                .checked_mul(d)
                .ok_or(MarshalError::Fallback(
                    CudaFallbackReason::CommonDenominatorOverflow,
                ))
        }
    }
}

#[inline]
pub(crate) fn merge_lcm_results(
    a: Result<u128, MarshalError>,
    b: Result<u128, MarshalError>,
) -> Result<u128, MarshalError> {
    match (a, b) {
        (Err(MarshalError::Input(e)), _) | (_, Err(MarshalError::Input(e))) => {
            Err(MarshalError::Input(e))
        }
        (Err(MarshalError::Fallback(r)), _) | (_, Err(MarshalError::Fallback(r))) => {
            Err(MarshalError::Fallback(r))
        }
        (Ok(d1), Ok(d2)) => {
            let g = gcd_positive_u128(d1, d2);
            (d1 / g).checked_mul(d2).ok_or(MarshalError::Fallback(
                CudaFallbackReason::CommonDenominatorOverflow,
            ))
        }
    }
}

pub(crate) fn compute_common_den<'a, I>(vals: I) -> Result<u128, MarshalError>
where
    I: IntoIterator<Item = &'a ExactRat>,
{
    let mut acc: Result<u128, MarshalError> = Ok(1);
    for r in vals {
        acc = accumulate_rat_lcm(acc, r);
        if matches!(acc, Err(MarshalError::Input(_))) {
            return acc;
        }
    }
    acc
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

fn build_flat_partition_segments(keys: &[PartitionTuple]) -> FlatPartitionSegments {
    let n = keys.len();
    if n == 0 {
        return FlatPartitionSegments {
            seg_offsets: vec![0],
            flat_indices: Vec::new(),
        };
    }

    let mut key_to_prov: HashMap<&PartitionTuple, u32> = HashMap::new();
    let mut unique_keys: Vec<&PartitionTuple> = Vec::new();
    let mut prov_counts: Vec<u32> = Vec::new();
    let mut event_prov: Vec<u32> = Vec::with_capacity(n);

    for k in keys {
        if let Some(&prov_id) = key_to_prov.get(k) {
            prov_counts[prov_id as usize] += 1;
            event_prov.push(prov_id);
        } else {
            let prov_id = unique_keys.len() as u32;
            unique_keys.push(k);
            prov_counts.push(1);
            key_to_prov.insert(k, prov_id);
            event_prov.push(prov_id);
        }
    }
    drop(key_to_prov);

    let num_segs = unique_keys.len();
    let mut sorted_prov_ids: Vec<u32> = (0..num_segs as u32).collect();
    if num_segs >= MIN_MARSHAL_PARALLEL {
        sorted_prov_ids
            .par_sort_unstable_by(|&a, &b| unique_keys[a as usize].cmp(unique_keys[b as usize]));
    } else {
        sorted_prov_ids
            .sort_unstable_by(|&a, &b| unique_keys[a as usize].cmp(unique_keys[b as usize]));
    }
    drop(unique_keys);

    // Reuse `prov_counts` as `prov_to_seg` and `sorted_prov_ids` as per-segment write cursors.
    let mut seg_offsets = Vec::with_capacity(num_segs + 1);
    let mut offset = 0u32;
    seg_offsets.push(0);
    for (seg_id, slot) in sorted_prov_ids.iter_mut().enumerate() {
        let prov_id = *slot as usize;
        let count = prov_counts[prov_id];
        prov_counts[prov_id] = seg_id as u32;
        *slot = offset;
        offset += count;
        seg_offsets.push(offset);
    }
    debug_assert_eq!(offset as usize, n);

    let mut flat_indices = vec![0u32; n];
    for (idx, &prov_id) in event_prov.iter().enumerate() {
        let seg_id = prov_counts[prov_id as usize] as usize;
        let dst = sorted_prov_ids[seg_id] as usize;
        flat_indices[dst] = idx as u32;
        sorted_prov_ids[seg_id] += 1;
    }

    FlatPartitionSegments {
        seg_offsets,
        flat_indices,
    }
}

#[inline]
fn first_nonmonotone_in_segment(seg_indices: &[u32], ts: &[ExactRat]) -> Option<usize> {
    if seg_indices.len() >= MIN_MARSHAL_PARALLEL {
        (1..seg_indices.len())
            .into_par_iter()
            .fold(
                || None::<usize>,
                |acc, w| {
                    if acc.is_some() {
                        return acc;
                    }
                    let cur = seg_indices[w] as usize;
                    let prev = seg_indices[w - 1] as usize;
                    if ts[cur] < ts[prev] { Some(w) } else { None }
                },
            )
            .reduce(
                || None,
                |a, b| match (a, b) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                },
            )
            .map(|w| seg_indices[w] as usize)
    } else {
        for w in 1..seg_indices.len() {
            let cur = seg_indices[w] as usize;
            let prev = seg_indices[w - 1] as usize;
            if ts[cur] < ts[prev] {
                return Some(cur);
            }
        }
        None
    }
}

pub(crate) fn validate_partitioned_trace_inputs_flat(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<FlatPartitionSegments, CudaInputError> {
    let n = ts.len();
    if keys.len() != n || theta.len() != n || eta.len() != n {
        return Err(CudaInputError::MismatchedLengths);
    }
    if !interval.is_well_formed() {
        return Err(CudaInputError::MalformedInterval);
    }
    if n >= MIN_MARSHAL_PARALLEL {
        if ts.par_iter().any(|t| !exact_rat_is_wf(t)) {
            return Err(CudaInputError::MalformedRational(
                "timestamp denominator must be positive",
            ));
        }
    } else {
        for t in ts {
            if !exact_rat_is_wf(t) {
                return Err(CudaInputError::MalformedRational(
                    "timestamp denominator must be positive",
                ));
            }
        }
    }
    if n == 0 {
        return Ok(FlatPartitionSegments {
            seg_offsets: vec![0],
            flat_indices: Vec::new(),
        });
    }
    assert!(
        u32::try_from(n).is_ok(),
        "partitioned trace length exceeds u32::MAX"
    );

    let flat = build_flat_partition_segments(keys);
    let num_segs = flat.num_segments();
    if n >= MIN_MARSHAL_PARALLEL && num_segs > 16 {
        let first_err = (0..num_segs)
            .into_par_iter()
            .fold(
                || None::<(usize, usize)>,
                |acc, seg_id| {
                    if acc.is_some() {
                        return acc;
                    }
                    let start = flat.seg_offsets[seg_id] as usize;
                    let end = flat.seg_offsets[seg_id + 1] as usize;
                    first_nonmonotone_in_segment(&flat.flat_indices[start..end], ts)
                        .map(|index| (seg_id, index))
                },
            )
            .reduce(
                || None,
                |a, b| match (a, b) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                },
            );
        if let Some((segment, index)) = first_err {
            return Err(CudaInputError::NonMonotoneTimestamp { segment, index });
        }
    } else {
        for seg_id in 0..num_segs {
            let start = flat.seg_offsets[seg_id] as usize;
            let end = flat.seg_offsets[seg_id + 1] as usize;
            if let Some(index) = first_nonmonotone_in_segment(&flat.flat_indices[start..end], ts) {
                return Err(CudaInputError::NonMonotoneTimestamp {
                    segment: seg_id,
                    index,
                });
            }
        }
    }
    Ok(flat)
}

fn prepare_common_den_and_interval(
    ts: &[ExactRat],
    interval: &Interval,
) -> Result<(u128, IntervalGpu), MarshalError> {
    let ts_den = if ts.len() >= MIN_MARSHAL_PARALLEL {
        ts.par_iter()
            .fold(|| Ok(1u128), accumulate_rat_lcm)
            .reduce(|| Ok(1u128), merge_lcm_results)
    } else {
        compute_common_den(ts.iter())
    };
    let acc = accumulate_rat_lcm(ts_den, &interval.left);
    let common_den = match &interval.right {
        RightBound::Infinite => acc?,
        RightBound::Finite(u) => accumulate_rat_lcm(acc, u)?,
    };
    let iv_gpu = scale_interval(interval, common_den)?;
    Ok((common_den, iv_gpu))
}

fn empty_csr_batch() -> CsrTraceBatch {
    CsrTraceBatch::from_validated_parts(
        Vec::new(),
        Vec::new(),
        Vec::new(),
        vec![0],
        Vec::new(),
        Vec::new(),
        0,
    )
}

#[inline]
fn pack_flags(theta: bool, eta: bool) -> u8 {
    (if theta { FLAG_THETA } else { 0 }) | (if eta { FLAG_ETA } else { 0 })
}

pub(crate) fn marshal_single_trace_validated(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    let n = ts.len();
    if u32::try_from(n).is_err() {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }
    let (common_den, iv_gpu) = prepare_common_den_and_interval(ts, interval)?;
    if n == 0 {
        return Ok((empty_csr_batch(), iv_gpu));
    }

    let mut ts_lo = Vec::with_capacity(n);
    let mut ts_hi = Vec::with_capacity(n);
    let mut flags = Vec::with_capacity(n);
    let mut orig_indices = Vec::with_capacity(n);

    for i in 0..n {
        let gpu_t = I128Gpu::from_i128(scale_exact_rat_to_i128(&ts[i], common_den)?);
        ts_lo.push(gpu_t.lo);
        ts_hi.push(gpu_t.hi);
        flags.push(pack_flags(theta[i], eta[i]));
        orig_indices.push(i as u32);
    }

    let batch = CsrTraceBatch::from_validated_parts(
        ts_lo,
        ts_hi,
        flags,
        vec![0u32, n as u32],
        vec![0u32; n],
        orig_indices,
        n,
    );
    Ok((batch, iv_gpu))
}

/// Marshal a validated single monotone trace and interval into exact SoA CSR buffers.
pub fn marshal_single_trace(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    validate_single_trace_inputs(ts, theta, eta, interval)?;
    marshal_single_trace_validated(ts, theta, eta, interval)
}

#[cfg(test)]
pub(crate) fn marshal_partitioned_trace_from_segments(
    segments: &[Vec<usize>],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    let n = ts.len();
    if u32::try_from(n).is_err() || u32::try_from(segments.len()).is_err() {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }
    let (common_den, iv_gpu) = prepare_common_den_and_interval(ts, interval)?;
    if n == 0 {
        return Ok((empty_csr_batch(), iv_gpu));
    }

    let mut ts_lo = Vec::with_capacity(n);
    let mut ts_hi = Vec::with_capacity(n);
    let mut flags = Vec::with_capacity(n);
    let mut orig_indices = Vec::with_capacity(n);
    let mut seg_ids = Vec::with_capacity(n);
    let mut seg_offsets = Vec::with_capacity(segments.len() + 1);
    seg_offsets.push(0u32);

    for (seg_id, indices) in segments.iter().enumerate() {
        let seg_u32 = seg_id as u32;
        for &orig_idx in indices {
            let gpu_t = I128Gpu::from_i128(scale_exact_rat_to_i128(&ts[orig_idx], common_den)?);
            ts_lo.push(gpu_t.lo);
            ts_hi.push(gpu_t.hi);
            flags.push(pack_flags(theta[orig_idx], eta[orig_idx]));
            orig_indices.push(orig_idx as u32);
            seg_ids.push(seg_u32);
        }
        seg_offsets.push(ts_lo.len() as u32);
    }

    let batch = CsrTraceBatch::from_validated_parts(
        ts_lo,
        ts_hi,
        flags,
        seg_offsets,
        seg_ids,
        orig_indices,
        n,
    );
    Ok((batch, iv_gpu))
}

pub(crate) fn marshal_partitioned_trace_from_flat(
    flat: FlatPartitionSegments,
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    let n = ts.len();
    let num_segs = flat.num_segments();
    if u32::try_from(n).is_err() || u32::try_from(num_segs).is_err() {
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }
    let (common_den, iv_gpu) = prepare_common_den_and_interval(ts, interval)?;
    if n == 0 {
        return Ok((empty_csr_batch(), iv_gpu));
    }

    let seg_offsets = flat.seg_offsets;
    let orig_indices = flat.flat_indices;
    debug_assert_eq!(orig_indices.len(), n);

    let mut ts_lo = vec![0u64; n];
    let mut ts_hi = vec![0i64; n];
    let mut flags = vec![0u8; n];
    let mut seg_ids = vec![0u32; n];

    if n >= MIN_MARSHAL_PARALLEL {
        let target_chunks = (rayon::current_num_threads() * 4).max(4);
        let chunk_size = n.div_ceil(target_chunks).max(1024);
        ts_lo
            .par_chunks_mut(chunk_size)
            .zip(ts_hi.par_chunks_mut(chunk_size))
            .zip(flags.par_chunks_mut(chunk_size))
            .zip(seg_ids.par_chunks_mut(chunk_size))
            .zip(orig_indices.par_chunks(chunk_size))
            .enumerate()
            .try_for_each(|(chunk_idx, ((((lo_c, hi_c), fl_c), sid_c), orig_c))| {
                let pos0 = chunk_idx * chunk_size;
                let mut seg = seg_offsets.partition_point(|&off| (off as usize) <= pos0) - 1;
                for local_i in 0..orig_c.len() {
                    let pos = pos0 + local_i;
                    while (seg_offsets[seg + 1] as usize) <= pos {
                        seg += 1;
                    }
                    let orig_idx = orig_c[local_i] as usize;
                    let gpu_t =
                        I128Gpu::from_i128(scale_exact_rat_to_i128(&ts[orig_idx], common_den)?);
                    lo_c[local_i] = gpu_t.lo;
                    hi_c[local_i] = gpu_t.hi;
                    fl_c[local_i] = pack_flags(theta[orig_idx], eta[orig_idx]);
                    sid_c[local_i] = seg as u32;
                }
                Ok::<(), MarshalError>(())
            })?;
    } else {
        for seg_id in 0..num_segs {
            let start = seg_offsets[seg_id] as usize;
            let end = seg_offsets[seg_id + 1] as usize;
            seg_ids[start..end].fill(seg_id as u32);
        }
        for pos in 0..n {
            let orig_idx = orig_indices[pos] as usize;
            let gpu_t = I128Gpu::from_i128(scale_exact_rat_to_i128(&ts[orig_idx], common_den)?);
            ts_lo[pos] = gpu_t.lo;
            ts_hi[pos] = gpu_t.hi;
            flags[pos] = pack_flags(theta[orig_idx], eta[orig_idx]);
        }
    }

    let batch = CsrTraceBatch::from_validated_parts(
        ts_lo,
        ts_hi,
        flags,
        seg_offsets,
        seg_ids,
        orig_indices,
        n,
    );
    Ok((batch, iv_gpu))
}

pub(crate) fn marshal_partitioned_trace_flat(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    if u32::try_from(ts.len()).is_err() {
        validate_partitioned_trace_inputs(keys, ts, theta, eta, interval)?;
        return Err(CudaFallbackReason::IndexExceedsU32.into());
    }
    let flat = validate_partitioned_trace_inputs_flat(keys, ts, theta, eta, interval)?;
    marshal_partitioned_trace_from_flat(flat, ts, theta, eta, interval)
}

/// Marshal a validated key-partitioned trace into a flattened multi-segment CSR batch.
pub fn marshal_partitioned_trace(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> Result<(CsrTraceBatch, IntervalGpu), MarshalError> {
    marshal_partitioned_trace_flat(keys, ts, theta, eta, interval)
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;
    use num_rational::BigRational;

    use super::*;

    fn build_partitioned_fixture(
        n: usize,
        num_keys: usize,
    ) -> (
        Vec<PartitionTuple>,
        Vec<ExactRat>,
        Vec<bool>,
        Vec<bool>,
        Interval,
    ) {
        let mut keys = Vec::with_capacity(n);
        let mut ts = Vec::with_capacity(n);
        let mut theta = Vec::with_capacity(n);
        let mut eta = Vec::with_capacity(n);
        let dens = [1i128, 2, 3, 5, 7];

        for i in 0..n {
            // Interleaved, reverse-ordered keys to exercise lexicographical segment sorting.
            let k = (num_keys - 1) - ((i * 37) % num_keys);
            keys.push(PartitionTuple(vec![
                format!("grp_{:03}", k / 7),
                format!("id_{k}"),
            ]));
            let den = dens[i % dens.len()];
            let num = (i as i128 - (n as i128 / 2)) * den + ((i % 3) as i128);
            ts.push(ExactRat::new(num, den));
            theta.push(i % 4 != 0);
            eta.push(i % 5 == 0);
        }
        let iv = Interval::closed(ExactRat::new(1, 6), ExactRat::new(7, 2));
        (keys, ts, theta, eta, iv)
    }

    #[test]
    fn flat_partitioned_csr_matches_btreemap_order_small_and_parallel() {
        for (n, num_keys) in [(0usize, 1usize), (250, 29), (8_500, 417), (8_500, 3)] {
            let (keys, ts, theta, eta, iv) = build_partitioned_fixture(n, num_keys);
            let segs = validate_partitioned_trace_inputs(&keys, &ts, &theta, &eta, &iv).unwrap();
            let expected =
                marshal_partitioned_trace_from_segments(&segs, &ts, &theta, &eta, &iv).unwrap();
            let actual = marshal_partitioned_trace(&keys, &ts, &theta, &eta, &iv).unwrap();
            actual.0.validate().unwrap();
            assert_eq!(actual, expected, "mismatch for n={n}, num_keys={num_keys}");
        }
    }

    #[test]
    fn flat_partitioned_nonmonotone_error_parity_with_btreemap() {
        for num_keys in [2usize, 64usize] {
            let (keys, mut ts, theta, eta, iv) = build_partitioned_fixture(8_500, num_keys);
            // Corrupt timestamps in two distinct places to verify exact smallest (segment, index).
            let flat = build_flat_partition_segments(&keys);
            for s in 0..flat.num_segments() {
                let start = flat.seg_offsets[s] as usize;
                let end = flat.seg_offsets[s + 1] as usize;
                if end - start >= 4 {
                    let bad_idx = flat.flat_indices[start + 2] as usize;
                    let prev_idx = flat.flat_indices[start + 1] as usize;
                    ts[bad_idx] = ts[prev_idx].sub(&ExactRat::one());
                }
            }
            let expected =
                validate_partitioned_trace_inputs(&keys, &ts, &theta, &eta, &iv).unwrap_err();
            let actual =
                validate_partitioned_trace_inputs_flat(&keys, &ts, &theta, &eta, &iv).unwrap_err();
            assert_eq!(actual, expected);
            assert!(matches!(
                actual,
                CudaInputError::NonMonotoneTimestamp { .. }
            ));
        }
    }

    #[test]
    fn parallel_common_den_m1_malformed_beats_nonsmall_and_overflow() {
        let n = 4_500;
        let (keys, mut ts, theta, eta, iv) = build_partitioned_fixture(n, 32);
        let big = ExactRat::from_big_rational(BigRational::new(
            BigInt::from(1) << 150,
            BigInt::from(3),
        ));
        ts[0] = big;
        // Keep monotonicity in segment of idx 4200 aside from malformed denominator.
        ts[4_200] = ExactRat::Small { num: 1, den: 0 };

        assert!(matches!(
            prepare_common_den_and_interval(&ts, &iv),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
        assert!(matches!(
            marshal_partitioned_trace(&keys, &ts, &theta, &eta, &iv),
            Err(MarshalError::Input(CudaInputError::MalformedRational(_)))
        ));
    }
}
