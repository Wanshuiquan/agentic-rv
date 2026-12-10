//! Exact fixed-width GPU numeric types (`I128Gpu`, `U128Gpu`), offset-locked C ABI structs,
//! canonical Helly monoid wrappers, and validated SoA CSR trace batches.

use std::cmp::Ordering;

pub const FLAG_THETA: u8 = 0b0000_0001;
pub const FLAG_ETA: u8 = 0b0000_0010;

/// Caller/data validation errors (never routed to silent CPU fallback).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CudaInputError {
    MismatchedLengths,
    MalformedInterval,
    MalformedRational(&'static str),
    NonMonotoneTimestamp { segment: usize, index: usize },
    InvalidCsrLayout(&'static str),
    InvalidHellyQuery(&'static str),
    InvalidBackendOutput(&'static str),
}

/// Representation/hardware fallback triggers on valid inputs guaranteeing exact CPU parity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CudaFallbackReason {
    NonSmallRational,
    CommonDenominatorOverflow,
    ScaledValueOverflow,
    IndexExceedsU32,
    BelowGpuThreshold,
    HardwareUnavailable,
    DeviceRuntimeFailure,
}

/// Two-limb exact signed 128-bit integer (`value = hi * 2^64 + lo`), 8-byte aligned.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct I128Gpu {
    pub lo: u64,
    pub hi: i64,
}

impl I128Gpu {
    pub const ZERO: Self = Self { lo: 0, hi: 0 };

    #[inline]
    pub const fn from_i128(v: i128) -> Self {
        let bits = v as u128;
        Self {
            lo: bits as u64,
            hi: ((bits >> 64) as u64) as i64,
        }
    }

    #[inline]
    pub const fn to_i128(self) -> i128 {
        (((self.hi as u64) as u128) << 64 | (self.lo as u128)) as i128
    }
}

impl Ord for I128Gpu {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match self.hi.cmp(&other.hi) {
            Ordering::Equal => self.lo.cmp(&other.lo),
            ord => ord,
        }
    }
}

impl PartialOrd for I128Gpu {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Two-limb exact unsigned 128-bit integer (`value = hi * 2^64 + lo`) for non-negative deltas & bounds.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct U128Gpu {
    pub lo: u64,
    pub hi: u64,
}

impl U128Gpu {
    pub const ZERO: Self = Self { lo: 0, hi: 0 };

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self {
            lo: v as u64,
            hi: (v >> 64) as u64,
        }
    }

    #[inline]
    pub const fn to_u128(self) -> u128 {
        ((self.hi as u128) << 64) | (self.lo as u128)
    }
}

impl Ord for U128Gpu {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match self.hi.cmp(&other.hi) {
            Ordering::Equal => self.lo.cmp(&other.lo),
            ord => ord,
        }
    }
}

impl PartialOrd for U128Gpu {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Overflow-free unsigned delta `hi_ts - lo_ts` assuming `hi_ts >= lo_ts`.
/// Mirrors two's-complement PTX `sub.cc.u64` / `subc.u64`, handling full `i128::MAX - i128::MIN`.
#[inline]
pub fn u128_diff_nonneg(hi_ts: I128Gpu, lo_ts: I128Gpu) -> U128Gpu {
    debug_assert!(hi_ts >= lo_ts, "hi_ts must be >= lo_ts for non-negative delta");
    let (lo, borrow) = hi_ts.lo.overflowing_sub(lo_ts.lo);
    let hi = (hi_ts.hi as u64)
        .wrapping_sub(lo_ts.hi as u64)
        .wrapping_sub(borrow as u64);
    U128Gpu { lo, hi }
}

/// Scaled metric interval `[left, right]` / `(left, right)` over unsigned `U128Gpu` deltas.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntervalGpu {
    pub left: U128Gpu,
    pub right: U128Gpu,
    pub has_right: u8,
    pub left_open: u8,
    pub right_open: u8,
    pub _pad: [u8; 5],
}

impl IntervalGpu {
    pub fn try_new(
        left: U128Gpu,
        right: Option<U128Gpu>,
        left_open: bool,
        right_open: bool,
    ) -> Result<Self, CudaInputError> {
        if let Some(r) = right {
            let ok = left < r || (left == r && !left_open && !right_open);
            if !ok {
                return Err(CudaInputError::MalformedInterval);
            }
        }
        Ok(Self {
            left,
            right: right.unwrap_or(U128Gpu::ZERO),
            has_right: u8::from(right.is_some()),
            left_open: u8::from(left_open),
            right_open: u8::from(right_open),
            _pad: [0; 5],
        })
    }

    #[inline]
    pub fn lower_ok(self, d: U128Gpu) -> bool {
        if self.left_open != 0 {
            d > self.left
        } else {
            d >= self.left
        }
    }

    #[inline]
    pub fn upper_ok(self, d: U128Gpu) -> bool {
        if self.has_right == 0 {
            true
        } else if self.right_open != 0 {
            d < self.right
        } else {
            d <= self.right
        }
    }

    #[inline]
    pub fn contains(self, d: U128Gpu) -> bool {
        self.lower_ok(d) && self.upper_ok(d)
    }
}

/// Canonical Helly bound (`val`, `present ∈ {0,1}`, `strict ∈ {0,1}`, zero `_pad`), 8-byte aligned.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HellyBoundGpu {
    val: I128Gpu,
    present: u8,
    strict: u8,
    _pad: [u8; 6],
}

impl Default for HellyBoundGpu {
    fn default() -> Self {
        Self::NONE
    }
}

impl HellyBoundGpu {
    pub const NONE: Self = Self {
        val: I128Gpu::ZERO,
        present: 0,
        strict: 0,
        _pad: [0; 6],
    };

    #[inline]
    pub const fn none() -> Self {
        Self::NONE
    }

    #[inline]
    pub const fn finite(val: I128Gpu, strict: bool) -> Self {
        Self {
            val,
            present: 1,
            strict: if strict { 1 } else { 0 },
            _pad: [0; 6],
        }
    }

    pub fn try_from_raw(
        val: I128Gpu,
        present: u8,
        strict: u8,
    ) -> Result<Self, CudaInputError> {
        if present > 1 || strict > 1 {
            return Err(CudaInputError::InvalidHellyQuery(
                "HellyBoundGpu flags must be canonical 0/1",
            ));
        }
        if present == 0 {
            Ok(Self::NONE)
        } else {
            Ok(Self::finite(val, strict != 0))
        }
    }

    #[inline]
    pub const fn val(self) -> I128Gpu {
        self.val
    }

    #[inline]
    pub const fn is_present(self) -> bool {
        self.present != 0
    }

    #[inline]
    pub const fn is_strict(self) -> bool {
        self.strict != 0
    }

    #[inline]
    pub const fn present_u8(self) -> u8 {
        self.present
    }

    #[inline]
    pub const fn strict_u8(self) -> u8 {
        self.strict
    }

    #[inline]
    fn canonical(self) -> Self {
        if self.present == 0 {
            Self::NONE
        } else {
            Self::finite(self.val, self.strict != 0)
        }
    }

    /// Tighter lower bound (higher value wins; on ties, strict `>` dominates `>=`).
    #[inline]
    pub fn max_lower(a: Self, b: Self) -> Self {
        let a = a.canonical();
        let b = b.canonical();
        match (a.present != 0, b.present != 0) {
            (false, _) => b,
            (true, false) => a,
            (true, true) => match a.val.cmp(&b.val) {
                Ordering::Greater => a,
                Ordering::Less => b,
                Ordering::Equal => {
                    if a.strict >= b.strict {
                        a
                    } else {
                        b
                    }
                }
            },
        }
    }

    /// Tighter upper bound (smaller value wins; on ties, strict `<` dominates `<=`).
    #[inline]
    pub fn min_upper(a: Self, b: Self) -> Self {
        let a = a.canonical();
        let b = b.canonical();
        match (a.present != 0, b.present != 0) {
            (false, _) => b,
            (true, false) => a,
            (true, true) => match a.val.cmp(&b.val) {
                Ordering::Less => a,
                Ordering::Greater => b,
                Ordering::Equal => {
                    if a.strict >= b.strict {
                        a
                    } else {
                        b
                    }
                }
            },
        }
    }
}

/// Canonical commutative/associative Helly monoid (`guard_ok ∈ {0,1}`, zero `_pad`), 8-byte aligned.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HellyMonoidGpu {
    lo: HellyBoundGpu,
    hi: HellyBoundGpu,
    guard_ok: u8,
    _pad: [u8; 7],
}

impl Default for HellyMonoidGpu {
    fn default() -> Self {
        Self::identity()
    }
}

impl HellyMonoidGpu {
    pub const fn identity() -> Self {
        Self {
            lo: HellyBoundGpu::NONE,
            hi: HellyBoundGpu::NONE,
            guard_ok: 1,
            _pad: [0; 7],
        }
    }

    #[inline]
    pub const fn new(guard_ok: bool, lo: HellyBoundGpu, hi: HellyBoundGpu) -> Self {
        Self {
            lo,
            hi,
            guard_ok: if guard_ok { 1 } else { 0 },
            _pad: [0; 7],
        }
    }

    pub fn try_from_raw(
        guard_ok: u8,
        lo: HellyBoundGpu,
        hi: HellyBoundGpu,
    ) -> Result<Self, CudaInputError> {
        if guard_ok > 1 {
            return Err(CudaInputError::InvalidHellyQuery(
                "HellyMonoidGpu guard_ok must be canonical 0/1",
            ));
        }
        Ok(Self::new(guard_ok != 0, lo.canonical(), hi.canonical()))
    }

    #[inline]
    pub const fn lo(self) -> HellyBoundGpu {
        self.lo
    }

    #[inline]
    pub const fn hi(self) -> HellyBoundGpu {
        self.hi
    }

    #[inline]
    pub const fn is_guard_ok(self) -> bool {
        self.guard_ok != 0
    }

    #[inline]
    pub const fn guard_ok_u8(self) -> u8 {
        self.guard_ok
    }

    #[inline]
    pub fn combine(self, rhs: Self) -> Self {
        Self {
            lo: HellyBoundGpu::max_lower(self.lo, rhs.lo),
            hi: HellyBoundGpu::min_upper(self.hi, rhs.hi),
            guard_ok: u8::from((self.guard_ok != 0) && (rhs.guard_ok != 0)),
            _pad: [0; 7],
        }
    }
}

/// Multi-window Helly range query `(seg_id, lo_idx, stop_idx, query_guard_ok)` aligned to C ABI.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HellyWindowQueryGpu {
    seg_id: u32,
    lo_idx: u32,
    stop_idx: u32,
    query_guard_ok: u8,
    _pad: [u8; 3],
}

impl HellyWindowQueryGpu {
    #[inline]
    pub const fn new(seg_id: u32, lo_idx: u32, stop_idx: u32, query_guard_ok: bool) -> Self {
        Self {
            seg_id,
            lo_idx,
            stop_idx,
            query_guard_ok: if query_guard_ok { 1 } else { 0 },
            _pad: [0; 3],
        }
    }

    pub fn try_from_raw(
        seg_id: u32,
        lo_idx: u32,
        stop_idx: u32,
        query_guard_ok: u8,
    ) -> Result<Self, CudaInputError> {
        if query_guard_ok > 1 {
            return Err(CudaInputError::InvalidHellyQuery(
                "HellyWindowQueryGpu query_guard_ok must be 0 or 1",
            ));
        }
        Ok(Self::new(seg_id, lo_idx, stop_idx, query_guard_ok != 0))
    }

    #[inline]
    pub const fn seg_id(self) -> u32 {
        self.seg_id
    }

    #[inline]
    pub const fn lo_idx(self) -> u32 {
        self.lo_idx
    }

    #[inline]
    pub const fn stop_idx(self) -> u32 {
        self.stop_idx
    }

    #[inline]
    pub const fn is_query_guard_ok(self) -> bool {
        self.query_guard_ok != 0
    }

    #[inline]
    pub const fn query_guard_ok_u8(self) -> u8 {
        self.query_guard_ok
    }

    #[inline]
    pub const fn empty_window_sat(self) -> u8 {
        self.query_guard_ok
    }
}

/// Sorted exclusion record `(seg_id, val, event_idx)` for $O(\log |E|)$ closed-singleton probe.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExcludedEntryGpu {
    val: I128Gpu,
    seg_id: u32,
    event_idx: u32,
}

impl ExcludedEntryGpu {
    #[inline]
    pub const fn new(val: I128Gpu, seg_id: u32, event_idx: u32) -> Self {
        Self {
            val,
            seg_id,
            event_idx,
        }
    }

    #[inline]
    pub const fn val(self) -> I128Gpu {
        self.val
    }

    #[inline]
    pub const fn seg_id(self) -> u32 {
        self.seg_id
    }

    #[inline]
    pub const fn event_idx(self) -> u32 {
        self.event_idx
    }
}

impl Ord for ExcludedEntryGpu {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.seg_id
            .cmp(&other.seg_id)
            .then_with(|| self.val.cmp(&other.val))
            .then_with(|| self.event_idx.cmp(&other.event_idx))
    }
}

impl PartialOrd for ExcludedEntryGpu {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Validated flat SoA CSR trace batch (private fields guarantee identical CPU-sim & CUDA views).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CsrTraceBatch {
    ts_lo: Vec<u64>,
    ts_hi: Vec<i64>,
    flags: Vec<u8>,
    seg_offsets: Vec<u32>,
    seg_ids: Vec<u32>,
    orig_indices: Vec<u32>,
    orig_len: usize,
}

impl CsrTraceBatch {
    fn validate_parts(
        ts_lo: &[u64],
        ts_hi: &[i64],
        flags: &[u8],
        seg_offsets: &[u32],
        seg_ids: &[u32],
        orig_indices: &[u32],
        orig_len: usize,
    ) -> Result<(), CudaInputError> {
        if ts_lo.len() != orig_len
            || ts_hi.len() != orig_len
            || flags.len() != orig_len
            || seg_ids.len() != orig_len
            || orig_indices.len() != orig_len
        {
            return Err(CudaInputError::InvalidCsrLayout(
                "SoA column lengths must equal orig_len",
            ));
        }
        if u32::try_from(orig_len).is_err() {
            return Err(CudaInputError::InvalidCsrLayout(
                "orig_len exceeds u32::MAX",
            ));
        }
        if flags.iter().any(|&f| (f & !(FLAG_THETA | FLAG_ETA)) != 0) {
            return Err(CudaInputError::InvalidCsrLayout(
                "flags contain unknown bits outside THETA|ETA",
            ));
        }
        if seg_offsets.is_empty() || seg_offsets[0] != 0 {
            return Err(CudaInputError::InvalidCsrLayout(
                "seg_offsets must start with 0",
            ));
        }
        if *seg_offsets.last().unwrap() as usize != orig_len {
            return Err(CudaInputError::InvalidCsrLayout(
                "seg_offsets must end at orig_len",
            ));
        }
        if orig_len == 0 && seg_offsets.len() != 1 {
            return Err(CudaInputError::InvalidCsrLayout(
                "empty batch must have canonical seg_offsets == [0]",
            ));
        }

        let num_segs = seg_offsets.len() - 1;
        if u32::try_from(num_segs).is_err() {
            return Err(CudaInputError::InvalidCsrLayout(
                "num_segments exceeds u32::MAX",
            ));
        }
        // Validate monotonicity and upper bound across all segments BEFORE any slice indexing.
        for s in 0..num_segs {
            let start = seg_offsets[s] as usize;
            let end = seg_offsets[s + 1] as usize;
            if start > end {
                return Err(CudaInputError::InvalidCsrLayout(
                    "seg_offsets must be non-decreasing",
                ));
            }
            if end > orig_len {
                return Err(CudaInputError::InvalidCsrLayout(
                    "seg_offsets exceeds orig_len",
                ));
            }
        }
        for s in 0..num_segs {
            let start = seg_offsets[s] as usize;
            let end = seg_offsets[s + 1] as usize;
            for idx in start..end {
                if seg_ids[idx] as usize != s {
                    return Err(CudaInputError::InvalidCsrLayout(
                        "seg_ids disagrees with seg_offsets range",
                    ));
                }
                if idx > start {
                    let prev_t = I128Gpu {
                        lo: ts_lo[idx - 1],
                        hi: ts_hi[idx - 1],
                    };
                    let cur_t = I128Gpu {
                        lo: ts_lo[idx],
                        hi: ts_hi[idx],
                    };
                    if cur_t < prev_t {
                        return Err(CudaInputError::NonMonotoneTimestamp {
                            segment: s,
                            index: orig_indices[idx] as usize,
                        });
                    }
                }
            }
        }

        let mut seen = vec![false; orig_len];
        for &orig in orig_indices {
            let o = orig as usize;
            if o >= orig_len || seen[o] {
                return Err(CudaInputError::InvalidCsrLayout(
                    "orig_indices must be a permutation of 0..orig_len",
                ));
            }
            seen[o] = true;
        }
        Ok(())
    }

    pub fn validate(&self) -> Result<(), CudaInputError> {
        Self::validate_parts(
            &self.ts_lo,
            &self.ts_hi,
            &self.flags,
            &self.seg_offsets,
            &self.seg_ids,
            &self.orig_indices,
            self.orig_len,
        )
    }

    pub fn try_new(
        ts_lo: Vec<u64>,
        ts_hi: Vec<i64>,
        flags: Vec<u8>,
        seg_offsets: Vec<u32>,
        seg_ids: Vec<u32>,
        orig_indices: Vec<u32>,
        orig_len: usize,
    ) -> Result<Self, CudaInputError> {
        Self::validate_parts(
            &ts_lo,
            &ts_hi,
            &flags,
            &seg_offsets,
            &seg_ids,
            &orig_indices,
            orig_len,
        )?;
        Ok(Self {
            ts_lo,
            ts_hi,
            flags,
            seg_offsets,
            seg_ids,
            orig_indices,
            orig_len,
        })
    }

    #[inline]
    pub fn ts_lo(&self) -> &[u64] {
        &self.ts_lo
    }

    #[inline]
    pub fn ts_hi(&self) -> &[i64] {
        &self.ts_hi
    }

    #[inline]
    pub fn flags(&self) -> &[u8] {
        &self.flags
    }

    #[inline]
    pub fn seg_offsets(&self) -> &[u32] {
        &self.seg_offsets
    }

    #[inline]
    pub fn seg_ids(&self) -> &[u32] {
        &self.seg_ids
    }

    #[inline]
    pub fn orig_indices(&self) -> &[u32] {
        &self.orig_indices
    }

    #[inline]
    pub fn orig_len(&self) -> usize {
        self.orig_len
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.ts_lo.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ts_lo.is_empty()
    }

    #[inline]
    pub fn num_segments(&self) -> usize {
        self.seg_offsets.len().saturating_sub(1)
    }

    #[inline]
    pub fn timestamp_at(&self, idx: usize) -> I128Gpu {
        I128Gpu {
            lo: self.ts_lo[idx],
            hi: self.ts_hi[idx],
        }
    }

    #[inline]
    pub fn theta_at(&self, idx: usize) -> bool {
        (self.flags[idx] & FLAG_THETA) != 0
    }

    #[inline]
    pub fn eta_at(&self, idx: usize) -> bool {
        (self.flags[idx] & FLAG_ETA) != 0
    }
}

#[cfg(test)]
mod tests {
    use std::mem::{align_of, offset_of, size_of};

    use super::*;

    #[test]
    fn helly_gpu_private_field_abi_layout_matches_c_header() {
        assert_eq!(size_of::<HellyWindowQueryGpu>(), 16);
        assert_eq!(align_of::<HellyWindowQueryGpu>(), 4);
        assert_eq!(offset_of!(HellyWindowQueryGpu, seg_id), 0);
        assert_eq!(offset_of!(HellyWindowQueryGpu, lo_idx), 4);
        assert_eq!(offset_of!(HellyWindowQueryGpu, stop_idx), 8);
        assert_eq!(offset_of!(HellyWindowQueryGpu, query_guard_ok), 12);
        assert_eq!(offset_of!(HellyWindowQueryGpu, _pad), 13);

        assert_eq!(size_of::<ExcludedEntryGpu>(), 24);
        assert_eq!(align_of::<ExcludedEntryGpu>(), 8);
        assert_eq!(offset_of!(ExcludedEntryGpu, val), 0);
        assert_eq!(offset_of!(ExcludedEntryGpu, seg_id), 16);
        assert_eq!(offset_of!(ExcludedEntryGpu, event_idx), 20);

        assert_eq!(size_of::<HellyBoundGpu>(), 24);
        assert_eq!(align_of::<HellyBoundGpu>(), 8);
        assert_eq!(offset_of!(HellyBoundGpu, val), 0);
        assert_eq!(offset_of!(HellyBoundGpu, present), 16);
        assert_eq!(offset_of!(HellyBoundGpu, strict), 17);
        assert_eq!(offset_of!(HellyBoundGpu, _pad), 18);

        assert_eq!(size_of::<HellyMonoidGpu>(), 56);
        assert_eq!(align_of::<HellyMonoidGpu>(), 8);
        assert_eq!(offset_of!(HellyMonoidGpu, lo), 0);
        assert_eq!(offset_of!(HellyMonoidGpu, hi), 24);
        assert_eq!(offset_of!(HellyMonoidGpu, guard_ok), 48);
        assert_eq!(offset_of!(HellyMonoidGpu, _pad), 49);
    }
}
