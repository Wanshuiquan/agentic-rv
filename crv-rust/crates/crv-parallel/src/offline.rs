//! Offline parallel Dual Monotone Scan for `Since` and `Until` (`O(n)` work / `O(log n)`
//! span C2 merge-rank variant, `O(n log n)` work / `O(log n)` span C1 binary-search variant),
//! plus denominator-normalized `i128` fast path with `ExactRat` fallback.
//!
//! Extracted from `crv-lean/CrvBlock4/DualScan.lean` and `CrvBlock4/RankMerge.lean`.

use std::sync::atomic::{AtomicBool, Ordering};

use rayon::prelude::*;
use vstd::prelude::*;

use crv_core::interval::RightBound;
use crv_core::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crv_core::num::{rat_add, rat_eq, rat_lt, rat_sub};
#[cfg(verus_keep_ghost)]
use crv_core::trace::monotone_times_spec;
use crv_core::Interval;

use crate::scan_tree::prefix_max_scan;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScanMode {
    /// C2: `O(n)` work, `O(log n)` span via parallel monotone rank-merge.
    MergeRank,
    /// C1: `O(n log n)` work, `O(log n)` span via independent binary searches.
    BinarySearch,
}

verus! {

pub open spec fn since_spec(
    ts: Seq<ExactRat>,
    theta: Seq<bool>,
    eta: Seq<bool>,
    interval: Interval,
    i: int,
) -> bool {
    exists|j: int|
        0 <= j <= i
            && i < ts.len()
            && interval.contains_rat_spec(rat_sub(ts[i].view_rat(), ts[j].view_rat()))
            && eta[j]
            && (forall|k: int| j < k <= i ==> theta[k])
}

pub open spec fn until_spec(
    ts: Seq<ExactRat>,
    theta: Seq<bool>,
    eta: Seq<bool>,
    interval: Interval,
    i: int,
) -> bool {
    exists|j: int|
        i <= j < ts.len()
            && 0 <= i
            && interval.contains_rat_spec(rat_sub(ts[j].view_rat(), ts[i].view_rat()))
            && eta[j]
            && (forall|k: int| i <= k < j ==> theta[k])
}

/// Evaluate offline `theta S_I eta` across the entire trace using C2 parallel rank-merge (`O(n)` work, `O(log n)` span).
/// Mirrors `CrvBlock4.parallelSince`, `parallelSince_length`, `parallelSince_correct`, and `parallelScan_merge_work_span`.
#[verifier::external_body]
pub fn parallel_since(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> (res: Vec<bool>)
    requires
        ts@.len() == theta@.len(),
        ts@.len() == eta@.len(),
        monotone_times_spec(ts@),
        interval.well_formed_spec(),
    ensures
        res@.len() == ts@.len(),
        forall|i: int| 0 <= i < res@.len() ==> (#[trigger] res@[i]) == since_spec(ts@, theta@, eta@, *interval, i),
{
    parallel_since_with_mode(ts, theta, eta, interval, ScanMode::MergeRank)
}

/// Evaluate offline `theta U_I eta` across the entire trace via order reversal + timestamp negation (`CrvBlock4.parallelUntil`).
/// Mirrors `CrvBlock4.parallelUntil`, `parallelUntil_length`, `parallelUntil_correct`, and `parallelScan_merge_work_span`.
#[verifier::external_body]
pub fn parallel_until(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
) -> (res: Vec<bool>)
    requires
        ts@.len() == theta@.len(),
        ts@.len() == eta@.len(),
        monotone_times_spec(ts@),
        interval.well_formed_spec(),
    ensures
        res@.len() == ts@.len(),
        forall|i: int| 0 <= i < res@.len() ==> (#[trigger] res@[i]) == until_spec(ts@, theta@, eta@, *interval, i),
{
    parallel_until_with_mode(ts, theta, eta, interval, ScanMode::MergeRank)
}

} // verus!

const MERGE_PAR_THRESHOLD: usize = 256;

fn before_cmp<T: Ord>(right_first: bool, x: &T, y: &T) -> bool {
    if right_first { x < y } else { x <= y }
}

/// Zero-copy timestamp sequence view avoiding `Vec<ExactRat>` clones and drop glue during
/// `Until` reversal (`ReversedNeg`) and exact merge-rank scans (`[Major #2]`).
#[derive(Clone, Copy)]
pub enum TsView<'a> {
    Forward(&'a [ExactRat]),
    ReversedNeg(&'a [ExactRat]),
}

impl<'a> TsView<'a> {
    #[inline]
    pub fn len(self) -> usize {
        match self {
            TsView::Forward(s) | TsView::ReversedNeg(s) => s.len(),
        }
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn raw_slice(self) -> &'a [ExactRat] {
        match self {
            TsView::Forward(s) | TsView::ReversedNeg(s) => s,
        }
    }

    #[inline]
    fn scale_to_i128(self, i: usize, lcm_den: i128) -> Option<i128> {
        match self {
            TsView::Forward(s) => s[i].scale_to_i128(lcm_den),
            TsView::ReversedNeg(s) => s[s.len() - 1 - i].scale_to_i128(lcm_den)?.checked_neg(),
        }
    }
}

/// Pure-`Copy` 448-bit sign-magnitude integer eliminating all `ExactRat` temporaries and
/// drop-discriminant checks on the all-`ExactRat::Small` comparison path (`Round-13 Minor #2`).
///
/// Exact worst-case bound for `(n_a * d_b - n_b * d_a) * d_c` vs `n_c * d_a * d_b` with
/// `n in [i128::MIN, i128::MAX]` and `d in [1, i128::MAX]`: magnitudes are strictly `< 2^382`,
/// leaving 66+ bits of headroom inside 7 `u64` limbs (448 bits).
#[derive(Clone, Copy, PartialEq, Eq)]
struct SignedU448 {
    neg: bool,
    limbs: [u64; 7],
}

const _: () = assert!(!core::mem::needs_drop::<SignedU448>());

#[inline]
fn u448_is_zero(a: &[u64; 7]) -> bool {
    a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0 && a[4] == 0 && a[5] == 0 && a[6] == 0
}

#[inline]
fn u448_from_u128(x: u128) -> [u64; 7] {
    [x as u64, (x >> 64) as u64, 0, 0, 0, 0, 0]
}

#[inline]
fn u448_cmp(a: &[u64; 7], b: &[u64; 7]) -> std::cmp::Ordering {
    let mut idx = 7usize;
    while idx > 0 {
        idx -= 1;
        if a[idx] != b[idx] {
            return a[idx].cmp(&b[idx]);
        }
    }
    std::cmp::Ordering::Equal
}

#[inline]
fn u448_add(a: &[u64; 7], b: &[u64; 7]) -> [u64; 7] {
    let mut out = [0u64; 7];
    let mut carry = 0u128;
    let mut idx = 0usize;
    while idx < 7 {
        let sum = (a[idx] as u128) + (b[idx] as u128) + carry;
        out[idx] = sum as u64;
        carry = sum >> 64;
        idx += 1;
    }
    debug_assert!(carry == 0);
    out
}

#[inline]
fn u448_sub(a: &[u64; 7], b: &[u64; 7]) -> [u64; 7] {
    let mut out = [0u64; 7];
    let mut borrow = 0u128;
    let mut idx = 0usize;
    while idx < 7 {
        let av = a[idx] as u128;
        let sub = (b[idx] as u128) + borrow;
        if av >= sub {
            out[idx] = (av - sub) as u64;
            borrow = 0;
        } else {
            out[idx] = ((1u128 << 64) + av - sub) as u64;
            borrow = 1;
        }
        idx += 1;
    }
    debug_assert!(borrow == 0);
    out
}

#[inline]
fn u448_mul_u128(a: &[u64; 7], b: u128) -> [u64; 7] {
    let b0 = (b as u64) as u128;
    let b1 = ((b >> 64) as u64) as u128;
    let mut out = [0u64; 7];
    let mut carry0 = 0u128;
    let mut idx = 0usize;
    while idx < 7 {
        let prod = (a[idx] as u128) * b0 + carry0;
        out[idx] = prod as u64;
        carry0 = prod >> 64;
        idx += 1;
    }
    debug_assert!(carry0 == 0);
    let mut carry1 = 0u128;
    let mut idx = 0usize;
    while idx < 6 {
        let prod = (a[idx] as u128) * b1 + (out[idx + 1] as u128) + carry1;
        out[idx + 1] = prod as u64;
        carry1 = prod >> 64;
        idx += 1;
    }
    debug_assert!(carry1 == 0 && (a[6] == 0 || b1 == 0));
    out
}

impl SignedU448 {
    const ZERO: Self = Self {
        neg: false,
        limbs: [0u64; 7],
    };

    #[inline]
    fn normalized(neg: bool, limbs: [u64; 7]) -> Self {
        if u448_is_zero(&limbs) {
            Self::ZERO
        } else {
            Self { neg, limbs }
        }
    }

    #[inline]
    fn from_prod_i128(n: i128, d: u128) -> Self {
        if n == 0 || d == 0 {
            return Self::ZERO;
        }
        Self {
            neg: n < 0,
            limbs: u448_mul_u128(&u448_from_u128(n.unsigned_abs()), d),
        }
    }

    #[inline]
    fn mul_pos_u128(self, rhs: u128) -> Self {
        if rhs == 0 || u448_is_zero(&self.limbs) {
            return Self::ZERO;
        }
        Self {
            neg: self.neg,
            limbs: u448_mul_u128(&self.limbs, rhs),
        }
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        if u448_is_zero(&rhs.limbs) {
            return self;
        }
        let rhs_neg = !rhs.neg;
        if u448_is_zero(&self.limbs) {
            return Self {
                neg: rhs_neg,
                limbs: rhs.limbs,
            };
        }
        if self.neg == rhs_neg {
            Self::normalized(self.neg, u448_add(&self.limbs, &rhs.limbs))
        } else {
            match u448_cmp(&self.limbs, &rhs.limbs) {
                std::cmp::Ordering::Greater => {
                    Self::normalized(self.neg, u448_sub(&self.limbs, &rhs.limbs))
                }
                std::cmp::Ordering::Less => {
                    Self::normalized(rhs_neg, u448_sub(&rhs.limbs, &self.limbs))
                }
                std::cmp::Ordering::Equal => Self::ZERO,
            }
        }
    }

    #[inline]
    fn cmp_signed(self, rhs: Self) -> std::cmp::Ordering {
        if self.neg != rhs.neg {
            if self.neg {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        } else if self.neg {
            u448_cmp(&rhs.limbs, &self.limbs)
        } else {
            u448_cmp(&self.limbs, &rhs.limbs)
        }
    }
}

#[inline]
fn view_delta_endpoints(ts: TsView<'_>, i: usize, j: usize) -> (&ExactRat, &ExactRat) {
    match ts {
        TsView::Forward(s) => (&s[i], &s[j]),
        TsView::ReversedNeg(s) => {
            let n = s.len();
            (&s[n - 1 - j], &s[n - 1 - i])
        }
    }
}

#[cold]
#[inline(never)]
fn view_delta_cmp_big(a: &ExactRat, b: &ExactRat, bound: &ExactRat) -> std::cmp::Ordering {
    if crv_core::trace::exact_rat_is_wf(a)
        && crv_core::trace::exact_rat_is_wf(b)
        && crv_core::trace::exact_rat_is_wf(bound)
    {
        let diff = a.to_big_rational() - b.to_big_rational();
        diff.cmp(&bound.to_big_rational())
    } else {
        a.sub(b).cmp_rat(bound)
    }
}

#[inline]
fn view_delta_cmp_rat(
    ts: TsView<'_>,
    i: usize,
    j: usize,
    bound: &ExactRat,
) -> std::cmp::Ordering {
    let (a, b) = view_delta_endpoints(ts, i, j);
    match (a, b, bound) {
        (
            ExactRat::Small { num: na, den: da },
            ExactRat::Small { num: nb, den: db },
            ExactRat::Small { num: nc, den: dc },
        ) if *da > 0 && *db > 0 && *dc > 0 => {
            let da_u = *da as u128;
            let db_u = *db as u128;
            let dc_u = *dc as u128;
            let diff_num = SignedU448::from_prod_i128(*na, db_u)
                .sub(SignedU448::from_prod_i128(*nb, da_u));
            let lhs = diff_num.mul_pos_u128(dc_u);
            let da_db = u448_mul_u128(&u448_from_u128(da_u), db_u);
            let rhs = SignedU448::normalized(*nc < 0, u448_mul_u128(&da_db, nc.unsigned_abs()));
            lhs.cmp_signed(rhs)
        }
        _ => view_delta_cmp_big(a, b, bound),
    }
}

#[inline]
fn view_upper_ok(ts: TsView<'_>, i: usize, j: usize, interval: &Interval) -> bool {
    match &interval.right {
        RightBound::Infinite => true,
        RightBound::Finite(b) => {
            let ord = view_delta_cmp_rat(ts, i, j, b);
            if interval.right_open {
                ord == std::cmp::Ordering::Less
            } else {
                ord != std::cmp::Ordering::Greater
            }
        }
    }
}

#[inline]
fn view_lower_ok(ts: TsView<'_>, i: usize, j: usize, interval: &Interval) -> bool {
    let ord = view_delta_cmp_rat(ts, i, j, &interval.left);
    if interval.left_open {
        ord == std::cmp::Ordering::Greater
    } else {
        ord != std::cmp::Ordering::Less
    }
}

/// Zero-copy boolean sequence view avoiding `Vec<bool>` reversal clones in `parallel_until_with_mode`.
#[derive(Clone, Copy)]
pub enum BoolView<'a> {
    Forward(&'a [bool]),
    Reversed(&'a [bool]),
}

impl<'a> BoolView<'a> {
    #[inline]
    pub fn len(self) -> usize {
        match self {
            BoolView::Forward(s) | BoolView::Reversed(s) => s.len(),
        }
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn get(self, i: usize) -> bool {
        match self {
            BoolView::Forward(s) => s[i],
            BoolView::Reversed(s) => s[s.len() - 1 - i],
        }
    }
}

/// Binary-searches the unique co-rank split `(i, j)` (`i + j == k`, `0 <= i <= m`,
/// `0 <= j <= n`) in `u128` index space with respect to the monotone comparator `before(i, j)`
/// in `O(log(m + n))` time without ZST length overflow.
fn co_rank_by<F>(k: u128, m: usize, n: usize, before: &F) -> (usize, usize)
where
    F: Fn(usize, usize) -> bool,
{
    let m_u = m as u128;
    let n_u = n as u128;
    let k = k.min(m_u + n_u);
    let mut low = k.saturating_sub(n_u);
    let mut high = k.min(m_u);
    while low <= high {
        let i_u128 = low + (high - low) / 2;
        let j_u128 = k - i_u128;
        let i = i_u128 as usize;
        let j = j_u128 as usize;
        if i > 0 && j < n && !before(i - 1, j) {
            high = i_u128 - 1;
        } else if j > 0 && i < m && before(i, j - 1) {
            low = i_u128 + 1;
        } else {
            return (i, j);
        }
    }
    (low as usize, (k - low) as usize)
}

/// Binary-searches the unique co-rank split `(i, j)` (`i + j == k`, `0 <= i <= xs.len()`,
/// `0 <= j <= ys.len()`) in `u128` index space in the merged order induced by
/// `before_cmp(right_first, ..)` in `O(log(|xs| + |ys|))` time without ZST length overflow.
fn co_rank_u128<T: Ord>(right_first: bool, k: u128, xs: &[T], ys: &[T]) -> (usize, usize) {
    co_rank_by(k, xs.len(), ys.len(), &|i, j| {
        before_cmp(right_first, &xs[i], &ys[j])
    })
}

/// Binary-searches the unique co-rank split `(i, j)` (`i + j == k`, `0 <= i <= xs.len()`,
/// `0 <= j <= ys.len()`) in the merged order induced by `before_cmp(right_first, ..)` in `O(log n)` time.
pub fn co_rank<T: Ord>(right_first: bool, k: usize, xs: &[T], ys: &[T]) -> (usize, usize) {
    co_rank_u128(right_first, k as u128, xs, ys)
}

fn merge_block_by<F>(
    before: &F,
    start: (usize, usize),
    end: (usize, usize),
    out_block: &mut [usize],
) where
    F: Fn(usize, usize) -> bool,
{
    let (mut i, mut j) = start;
    let (i1, j1) = end;
    let mut out_idx = 0usize;
    while j < j1 {
        while i < i1 && before(i, j) {
            i += 1;
        }
        out_block[out_idx] = i;
        out_idx += 1;
        j += 1;
    }
}

fn merge_blocks_par_by<F>(before: &F, starts: &[(usize, usize)], out: &mut [usize])
where
    F: Fn(usize, usize) -> bool + Sync,
{
    let blocks = starts.len() - 1;
    if blocks == 1 {
        merge_block_by(before, starts[0], starts[1], out);
        return;
    }
    let mid = blocks / 2;
    let left_out_len = starts[mid].1 - starts[0].1;
    let (left_starts, right_starts) = (&starts[..=mid], &starts[mid..]);
    let (out_left, out_right) = out.split_at_mut(left_out_len);
    rayon::join(
        || merge_blocks_par_by(before, left_starts, out_left),
        || merge_blocks_par_by(before, right_starts, out_right),
    );
}

fn par_zeros(len: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(len);
    (0..len)
        .into_par_iter()
        .map(|_| 0usize)
        .collect_into_vec(&mut out);
    out
}

fn par_try_map<I, U, F>(iter: I, len: usize, f: F) -> Option<Vec<U>>
where
    I: IndexedParallelIterator,
    U: Default + Send,
    F: Fn(I::Item) -> Option<U> + Sync,
{
    let failed = AtomicBool::new(false);
    let mut out = Vec::with_capacity(len);
    iter.map(|item| match f(item) {
        Some(v) => v,
        None => {
            failed.store(true, Ordering::Relaxed);
            U::default()
        }
    })
    .collect_into_vec(&mut out);
    if failed.load(Ordering::Relaxed) {
        None
    } else {
        Some(out)
    }
}

/// Index-only parallel monotone rank merge (`O(n)` work, `O(log n)` span via two-phase Co-Ranked Block Merge)
/// using comparator `before(i, j)` without allocating intermediate transformed `Vec`s.
fn merge_ranks_by<F>(m: usize, n: usize, before: F) -> Vec<usize>
where
    F: Fn(usize, usize) -> bool + Sync,
{
    if n == 0 {
        return Vec::new();
    }
    if m == 0 {
        return par_zeros(n);
    }
    let total: u128 = (m as u128) + (n as u128);
    if total <= MERGE_PAR_THRESHOLD as u128 {
        let mut out = vec![0usize; n];
        merge_block_by(&before, (0, 0), (m, n), &mut out);
        return out;
    }
    // When `m` is massively larger than `n` (e.g., ZST `&vec![(); usize::MAX]` vs `&[()]`),
    // parallel binary search runs in `O(n * log m) << total` work and `O(log m)` span
    // without allocating `total / log(total)` co-rank block boundaries.
    let n_bs_cost = (n as u128).saturating_mul((m.max(2).ilog2() as u128) + 1);
    if n_bs_cost < total {
        let mut out = Vec::with_capacity(n);
        (0..n)
            .into_par_iter()
            .map(|j| {
                let mut lo = 0usize;
                let mut hi = m;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if before(mid, j) {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                lo
            })
            .collect_into_vec(&mut out);
        return out;
    }
    let mut out = par_zeros(n);
    let block_size: usize = ((total.ilog2() as usize) + 1).max(1);
    let num_blocks: usize =
        usize::try_from(total.div_ceil(block_size as u128)).expect("block count exceeds usize::MAX");
    let mut starts = Vec::with_capacity(num_blocks + 1);
    (0..num_blocks + 1)
        .into_par_iter()
        .map(|b| {
            co_rank_by(
                (b as u128).saturating_mul(block_size as u128).min(total),
                m,
                n,
                &before,
            )
        })
        .collect_into_vec(&mut starts);
    merge_blocks_par_by(&before, &starts, &mut out);
    out
}

/// Parallel monotone rank merge (`O(n)` work, `O(log n)` span via two-phase Co-Ranked Block Merge):
/// for each `i`, returns count of indices `j` in `xs` such that
/// `if right_first { xs[j] < ys[i] } else { xs[j] <= ys[i] }`.
pub fn merge_ranks<T: Ord + Sync>(right_first: bool, xs: &[T], ys: &[T]) -> Vec<usize> {
    merge_ranks_by(xs.len(), ys.len(), |i, j| {
        before_cmp(right_first, &xs[i], &ys[j])
    })
}

fn lcm_i128_checked(a: i128, b: i128) -> Option<i128> {
    if a <= 0 || b <= 0 {
        return None;
    }
    let g = gcd_positive(a, b);
    let q = a.checked_div(g)?;
    q.checked_mul(b)
}

fn try_scale_i128_view(
    ts: TsView<'_>,
    interval: &Interval,
) -> Option<(Vec<i128>, i128, Option<i128>)> {
    let raw = ts.raw_slice();
    let mut lcm_den: i128 = raw
        .par_iter()
        .try_fold(
            || 1i128,
            |acc, r| match r {
                ExactRat::Small { den, .. } if *den > 0 => lcm_i128_checked(acc, *den),
                _ => None,
            },
        )
        .try_reduce(|| 1i128, lcm_i128_checked)?;

    let ExactRat::Small { den: l_den, .. } = &interval.left else {
        return None;
    };
    lcm_den = lcm_i128_checked(lcm_den, *l_den)?;
    if let RightBound::Finite(u) = &interval.right {
        let ExactRat::Small { den: r_den, .. } = u else {
            return None;
        };
        lcm_den = lcm_i128_checked(lcm_den, *r_den)?;
    }

    let n = ts.len();
    let scaled_ts = par_try_map((0..n).into_par_iter(), n, |i| ts.scale_to_i128(i, lcm_den))?;
    let left_s = interval.left.scale_to_i128(lcm_den)?;
    let right_s = match &interval.right {
        RightBound::Infinite => None,
        RightBound::Finite(u) => Some(u.scale_to_i128(lcm_den)?),
    };
    Some((scaled_ts, left_s, right_s))
}

fn gcd_positive(a: i128, b: i128) -> i128 {
    let mut x = a.unsigned_abs();
    let mut y = b.unsigned_abs();
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    x as i128
}

/// C2 window bounds `[lo, stop)` using `i128` fast path when representable without overflow,
/// falling back seamlessly to `ExactRat` merge-rank on overflow (`CRV.computeBoundsMerge`).
pub fn compute_bounds_merge(ts: &[ExactRat], interval: &Interval) -> Vec<(usize, usize)> {
    compute_bounds_merge_view(TsView::Forward(ts), interval)
}

fn compute_bounds_merge_view(ts: TsView<'_>, interval: &Interval) -> Vec<(usize, usize)> {
    let n = ts.len();
    if n == 0 {
        return Vec::new();
    }
    if let Some((scaled, left_s, right_s)) = try_scale_i128_view(ts, interval) {
        let lo_ranks = match right_s {
            None => par_zeros(n),
            Some(u) => {
                if let Some(shifted) = par_try_map(scaled.par_iter(), n, |t| t.checked_sub(u)) {
                    merge_ranks(!interval.right_open, &scaled, &shifted)
                } else {
                    return compute_bounds_merge_exact_view(ts, interval);
                }
            }
        };
        if let Some(shifted_l) = par_try_map(scaled.par_iter(), n, |t| t.checked_sub(left_s)) {
            let hi_ranks = merge_ranks(interval.left_open, &scaled, &shifted_l);
            let mut out = Vec::with_capacity(n);
            (0..n)
                .into_par_iter()
                .map(|i| (lo_ranks[i].min(i + 1), hi_ranks[i].min(i + 1)))
                .collect_into_vec(&mut out);
            return out;
        }
    }
    compute_bounds_merge_exact_view(ts, interval)
}

fn compute_bounds_merge_exact_view(ts: TsView<'_>, interval: &Interval) -> Vec<(usize, usize)> {
    let n = ts.len();
    if n == 0 {
        return Vec::new();
    }
    let lo_ranks = match &interval.right {
        RightBound::Infinite => par_zeros(n),
        RightBound::Finite(_) => merge_ranks_by(n, n, |j, i| !view_upper_ok(ts, i, j, interval)),
    };
    let hi_ranks = merge_ranks_by(n, n, |j, i| view_lower_ok(ts, i, j, interval));
    let mut out = Vec::with_capacity(n);
    (0..n)
        .into_par_iter()
        .map(|i| (lo_ranks[i].min(i + 1), hi_ranks[i].min(i + 1)))
        .collect_into_vec(&mut out);
    out
}

/// C1 window bounds `[lo, stop)` via independent binary searches (`CRV.computeBoundsBSearch`).
pub fn compute_bounds_bsearch(ts: &[ExactRat], interval: &Interval) -> Vec<(usize, usize)> {
    compute_bounds_bsearch_view(TsView::Forward(ts), interval)
}

fn compute_bounds_bsearch_view(ts: TsView<'_>, interval: &Interval) -> Vec<(usize, usize)> {
    let n = ts.len();
    if n == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(n);
    (0..n)
        .into_par_iter()
        .map(|i| {
            let mut l = 0usize;
            let mut r = i + 1;
            while l < r {
                let mid = l + (r - l) / 2;
                if view_upper_ok(ts, i, mid, interval) {
                    r = mid;
                } else {
                    l = mid + 1;
                }
            }
            let lo = l;

            let mut l2 = 0usize;
            let mut r2 = i + 1;
            while l2 < r2 {
                let mid = l2 + (r2 - l2) / 2;
                if !view_lower_ok(ts, i, mid, interval) {
                    r2 = mid;
                } else {
                    l2 = mid + 1;
                }
            }
            let stop = l2;
            (lo, stop)
        })
        .collect_into_vec(&mut out);
    out
}

fn witness_codes_view(xs: BoolView<'_>, want: bool) -> Vec<usize> {
    let n = xs.len();
    let mut out = Vec::with_capacity(n);
    (0..n)
        .into_par_iter()
        .map(|i| if xs.get(i) == want { i + 1 } else { 0 })
        .collect_into_vec(&mut out);
    out
}

fn eval_since_with_bounds_view(
    theta: BoolView<'_>,
    eta: BoolView<'_>,
    bounds: &[(usize, usize)],
    reverse_out: bool,
) -> Vec<bool> {
    let n = bounds.len();
    let bad_codes = witness_codes_view(theta, false);
    let good_codes = witness_codes_view(eta, true);
    let (bad, good) = rayon::join(
        || prefix_max_scan(&bad_codes),
        || prefix_max_scan(&good_codes),
    );
    let mut out = Vec::with_capacity(n);
    (0..n)
        .into_par_iter()
        .map(|out_idx| {
            let i = if reverse_out { n - 1 - out_idx } else { out_idx };
            let (lo, stop) = bounds[i];
            if lo < stop && stop <= i + 1 {
                let a = good[stop - 1];
                lo < a && bad[i] <= a
            } else {
                false
            }
        })
        .collect_into_vec(&mut out);
    out
}

fn parallel_since_view(
    ts: TsView<'_>,
    theta: BoolView<'_>,
    eta: BoolView<'_>,
    interval: &Interval,
    mode: ScanMode,
    reverse_out: bool,
) -> Vec<bool> {
    let n = ts.len();
    debug_assert_eq!(n, theta.len());
    debug_assert_eq!(n, eta.len());
    if n == 0 {
        return Vec::new();
    }
    let bounds = match mode {
        ScanMode::MergeRank => compute_bounds_merge_view(ts, interval),
        ScanMode::BinarySearch => compute_bounds_bsearch_view(ts, interval),
    };
    eval_since_with_bounds_view(theta, eta, &bounds, reverse_out)
}

pub fn parallel_since_with_mode(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
    mode: ScanMode,
) -> Vec<bool> {
    assert_eq!(ts.len(), theta.len());
    assert_eq!(ts.len(), eta.len());
    parallel_since_view(
        TsView::Forward(ts),
        BoolView::Forward(theta),
        BoolView::Forward(eta),
        interval,
        mode,
        false,
    )
}

pub fn parallel_until_with_mode(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &Interval,
    mode: ScanMode,
) -> Vec<bool> {
    assert_eq!(ts.len(), theta.len());
    assert_eq!(ts.len(), eta.len());
    parallel_since_view(
        TsView::ReversedNeg(ts),
        BoolView::Reversed(theta),
        BoolView::Reversed(eta),
        interval,
        mode,
        true,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    const _: () = {
        assert!(!std::mem::needs_drop::<TsView<'static>>());
        assert!(!std::mem::needs_drop::<BoolView<'static>>());
        assert!(!std::mem::needs_drop::<i128>());
        assert!(!std::mem::needs_drop::<usize>());
        assert!(!std::mem::needs_drop::<(usize, usize)>());
        assert!(!std::mem::needs_drop::<bool>());
    };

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

    #[test]
    fn offline_zero_copy_views_no_drop_glue_and_edge_parity() {
        assert!(!std::mem::needs_drop::<TsView<'_>>());
        assert!(!std::mem::needs_drop::<BoolView<'_>>());
        assert!(!std::mem::needs_drop::<SignedU448>());
        assert!(!std::mem::needs_drop::<i128>());
        assert!(!std::mem::needs_drop::<usize>());
        assert!(!std::mem::needs_drop::<(usize, usize)>());
        assert!(!std::mem::needs_drop::<bool>());

        let big_delta = ExactRat::new(1, i128::MAX).mul(&ExactRat::new(1, 5));
        let big_iv_bound = ExactRat::new(3, i128::MAX).mul(&ExactRat::new(1, 5));
        assert!(matches!(big_delta, ExactRat::Big(_)));

        let ivs = [
            Interval::closed(ExactRat::zero(), ExactRat::zero()),
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(2)),
            Interval {
                left: ExactRat::new(1, 3),
                right: RightBound::Finite(ExactRat::new(5, 2)),
                left_open: true,
                right_open: true,
            },
            Interval::unbounded(ExactRat::new(1, 2), false),
            Interval::unbounded(ExactRat::zero(), true),
            Interval::closed(big_delta.clone(), big_iv_bound),
        ];

        let mut tied_ts = Vec::with_capacity(9);
        tied_ts.push(ExactRat::zero());
        tied_ts.push(ExactRat::zero());
        tied_ts.push(ExactRat::new(1, 2));
        tied_ts.push(ExactRat::new(1, 2));
        tied_ts.push(ExactRat::new(1, 2));
        tied_ts.push(ExactRat::from_i64(2));
        tied_ts.push(ExactRat::from_i64(2));
        tied_ts.push(ExactRat::from_i64(3));
        tied_ts.push(ExactRat::from_i64(5));
        let tied_th = vec![true, true, true, false, true, true, true, true, true];
        let tied_et = vec![false, true, false, false, true, true, false, true, false];

        let mut big_ts = Vec::with_capacity(600);
        let mut cur = ExactRat::zero();
        for idx in 0..600usize {
            if idx % 3 != 0 {
                cur = cur.add(&big_delta);
            }
            big_ts.push(cur.clone());
        }
        let mut big_th = Vec::with_capacity(600);
        let mut big_et = Vec::with_capacity(600);
        for idx in 0..600usize {
            big_th.push(idx % 17 != 0);
            big_et.push(idx % 5 == 0);
        }

        let cases: [(&[ExactRat], &[bool], &[bool]); 4] = [
            (&[], &[], &[]),
            (&[ExactRat::from_i64(7)], &[true], &[true]),
            (&tied_ts, &tied_th, &tied_et),
            (&big_ts, &big_th, &big_et),
        ];

        for (ts, th, et) in cases {
            for iv in &ivs {
                let s_m = parallel_since_with_mode(ts, th, et, iv, ScanMode::MergeRank);
                let s_b = parallel_since_with_mode(ts, th, et, iv, ScanMode::BinarySearch);
                let s_r = seq_since_oracle(ts, th, et, iv);
                assert_eq!(s_m, s_r);
                assert_eq!(s_b, s_r);

                let u_m = parallel_until_with_mode(ts, th, et, iv, ScanMode::MergeRank);
                let u_b = parallel_until_with_mode(ts, th, et, iv, ScanMode::BinarySearch);
                let u_r = seq_until_oracle(ts, th, et, iv);
                assert_eq!(u_m, u_r);
                assert_eq!(u_b, u_r);
            }
        }
    }

    #[test]
    fn offline_small_signed_u448_large_den_and_extreme_timestamp_parity() {
        let small_iv = Interval::closed(
            ExactRat::new(1, i128::MAX),
            ExactRat::new(2, i128::MAX - 2),
        );
        assert!(matches!(small_iv.left, ExactRat::Small { .. }));
        assert!(matches!(small_iv.right, RightBound::Finite(ExactRat::Small { .. })));

        // Direct SignedU448 comparator parity against exact BigRational subtraction.
        let extreme_points = [
            ExactRat::Small {
                num: i128::MIN,
                den: 1,
            },
            ExactRat::Small {
                num: i128::MIN,
                den: i128::MAX,
            },
            ExactRat::new(-1, i128::MAX - 1),
            ExactRat::zero(),
            ExactRat::new(1, i128::MAX),
            ExactRat::new(1, i128::MAX - 2),
            ExactRat::new(2, i128::MAX - 2),
            ExactRat::Small {
                num: i128::MAX,
                den: i128::MAX - 2,
            },
            ExactRat::Small {
                num: i128::MAX,
                den: 1,
            },
            ExactRat::new(1, i128::MAX).mul(&ExactRat::new(1, 3)),
        ];
        for i in 0..extreme_points.len() {
            for j in 0..=i {
                for bound in &extreme_points {
                    let expected = (extreme_points[i].to_big_rational()
                        - extreme_points[j].to_big_rational())
                    .cmp(&bound.to_big_rational());
                    assert_eq!(
                        view_delta_cmp_rat(TsView::Forward(&extreme_points), i, j, bound),
                        expected
                    );
                }
            }
        }

        // Exact closed interval [1/M, 2/(M-2)] overflow-denominator fallback at n = 2, 128, 257.
        let step_a = ExactRat::new(1, i128::MAX);
        let step_b = ExactRat::new(1, i128::MAX - 2);
        for n in [2usize, 128, 257] {
            let mut ts = Vec::with_capacity(n);
            let mut th = Vec::with_capacity(n);
            let mut et = Vec::with_capacity(n);
            let mut acc = ExactRat::zero();
            for k in 0..n {
                if k > 0 {
                    acc = acc.add(if k % 2 == 1 { &step_a } else { &step_b });
                }
                ts.push(acc.clone());
                th.push(k % 11 != 5);
                et.push(k % 3 == 0 || k == n - 1);
            }
            let s_m = parallel_since_with_mode(&ts, &th, &et, &small_iv, ScanMode::MergeRank);
            let s_b = parallel_since_with_mode(&ts, &th, &et, &small_iv, ScanMode::BinarySearch);
            let s_r = seq_since_oracle(&ts, &th, &et, &small_iv);
            assert_eq!(s_m, s_r);
            assert_eq!(s_b, s_r);

            let u_m = parallel_until_with_mode(&ts, &th, &et, &small_iv, ScanMode::MergeRank);
            let u_b = parallel_until_with_mode(&ts, &th, &et, &small_iv, ScanMode::BinarySearch);
            let u_r = seq_until_oracle(&ts, &th, &et, &small_iv);
            assert_eq!(u_m, u_r);
            assert_eq!(u_b, u_r);
        }

        // Extreme i128::MIN / i128::MAX timestamps and huge span comparison.
        let extreme_ts = [
            ExactRat::Small {
                num: i128::MIN,
                den: 1,
            },
            ExactRat::Small {
                num: i128::MIN,
                den: 1,
            },
            ExactRat::new(-1, 3),
            ExactRat::zero(),
            ExactRat::new(2, 3),
            ExactRat::Small {
                num: i128::MAX - 1,
                den: 1,
            },
            ExactRat::Small {
                num: i128::MAX,
                den: 1,
            },
        ];
        let extreme_th = [true, true, true, false, true, true, true];
        let extreme_et = [true, false, true, true, false, true, true];
        let huge_ivs = [
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)),
            Interval::closed(
                ExactRat::new(1, 3),
                ExactRat::Small {
                    num: i128::MAX,
                    den: 1,
                },
            ),
            Interval::unbounded(ExactRat::from_i64(1), false),
        ];
        for iv in &huge_ivs {
            let s_m =
                parallel_since_with_mode(&extreme_ts, &extreme_th, &extreme_et, iv, ScanMode::MergeRank);
            let s_b = parallel_since_with_mode(
                &extreme_ts,
                &extreme_th,
                &extreme_et,
                iv,
                ScanMode::BinarySearch,
            );
            let s_r = seq_since_oracle(&extreme_ts, &extreme_th, &extreme_et, iv);
            assert_eq!(s_m, s_r);
            assert_eq!(s_b, s_r);

            let u_m =
                parallel_until_with_mode(&extreme_ts, &extreme_th, &extreme_et, iv, ScanMode::MergeRank);
            let u_b = parallel_until_with_mode(
                &extreme_ts,
                &extreme_th,
                &extreme_et,
                iv,
                ScanMode::BinarySearch,
            );
            let u_r = seq_until_oracle(&extreme_ts, &extreme_th, &extreme_et, iv);
            assert_eq!(u_m, u_r);
            assert_eq!(u_b, u_r);
        }
    }
}
