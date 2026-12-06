//! Offline parallel Dual Monotone Scan for `Since` and `Until` (`O(n)` work / `O(log n)`
//! span C2 merge-rank variant, `O(n log n)` work / `O(log n)` span C1 binary-search variant),
//! plus denominator-normalized `i128` fast path with `ExactRat` fallback.
//!
//! Extracted from `crv-lean/CrvBlock4/DualScan.lean` and `CrvBlock4/RankMerge.lean`.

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

/// Parallel monotone rank merge: for each `i`, returns count of indices `j` in `xs`
/// such that `if right_first { xs[j] < ys[i] } else { xs[j] <= ys[i] }`.
pub fn merge_ranks<T: Ord + Sync>(right_first: bool, xs: &[T], ys: &[T]) -> Vec<usize> {
    let mut out = vec![0usize; ys.len()];
    merge_ranks_slice(right_first, xs, 0, ys, &mut out);
    out
}

fn before_cmp<T: Ord>(right_first: bool, x: &T, y: &T) -> bool {
    if right_first { x < y } else { x <= y }
}

fn merge_ranks_slice<T: Ord + Sync>(
    right_first: bool,
    xs: &[T],
    x_offset: usize,
    ys: &[T],
    out: &mut [usize],
) {
    if ys.is_empty() {
        return;
    }
    if xs.len() + ys.len() <= MERGE_PAR_THRESHOLD {
        let mut j = 0usize;
        for (dst, y) in out.iter_mut().zip(ys.iter()) {
            while j < xs.len() && before_cmp(right_first, &xs[j], y) {
                j += 1;
            }
            *dst = x_offset + j;
        }
        return;
    }
    if ys.len() >= xs.len() {
        let y_mid = ys.len() / 2;
        let pivot = &ys[y_mid];
        let split_x = xs.partition_point(|x| before_cmp(right_first, x, pivot));
        let (x_left, x_right) = xs.split_at(split_x);
        let (y_left, y_right_incl) = ys.split_at(y_mid);
        let (o_left, o_right_incl) = out.split_at_mut(y_mid);
        let (o_mid, o_right) = o_right_incl.split_at_mut(1);
        o_mid[0] = x_offset + split_x;
        let y_right = &y_right_incl[1..];
        rayon::join(
            || merge_ranks_slice(right_first, x_left, x_offset, y_left, o_left),
            || merge_ranks_slice(right_first, x_right, x_offset + split_x, y_right, o_right),
        );
    } else {
        let x_mid = xs.len() / 2;
        let pivot = &xs[x_mid];
        let split_y = ys.partition_point(|y| !before_cmp(right_first, pivot, y));
        let (x_left, x_right_incl) = xs.split_at(x_mid);
        let x_right = &x_right_incl[1..];
        let (y_left, y_right) = ys.split_at(split_y);
        let (o_left, o_right) = out.split_at_mut(split_y);
        rayon::join(
            || merge_ranks_slice(right_first, x_left, x_offset, y_left, o_left),
            || merge_ranks_slice(right_first, x_right, x_offset + x_mid + 1, y_right, o_right),
        );
    }
}

fn try_scale_i128(ts: &[ExactRat], interval: &Interval) -> Option<(Vec<i128>, i128, Option<i128>)> {
    let mut lcm_den: i128 = 1;
    let mut extra = vec![&interval.left];
    if let RightBound::Finite(u) = &interval.right {
        extra.push(u);
    }
    for r in ts.iter().chain(extra.into_iter()) {
        let ExactRat::Small { den, .. } = r else {
            return None;
        };
        let g = gcd_positive(lcm_den, *den);
        let q = lcm_den.checked_div(g)?;
        lcm_den = q.checked_mul(*den)?;
    }

    let mut scaled_ts = Vec::with_capacity(ts.len());
    for r in ts {
        scaled_ts.push(r.scale_to_i128(lcm_den)?);
    }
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
    let n = ts.len();
    if let Some((scaled, left_s, right_s)) = try_scale_i128(ts, interval) {
        let lo_ranks = match right_s {
            None => vec![0usize; n],
            Some(u) => {
                if let Some(shifted) = scaled.iter().map(|t| t.checked_sub(u)).collect::<Option<Vec<i128>>>() {
                    merge_ranks(!interval.right_open, &scaled, &shifted)
                } else {
                    return compute_bounds_merge_exact(ts, interval);
                }
            }
        };
        if let Some(shifted_l) = scaled.iter().map(|t| t.checked_sub(left_s)).collect::<Option<Vec<i128>>>() {
            let hi_ranks = merge_ranks(interval.left_open, &scaled, &shifted_l);
            return (0..n)
                .map(|i| (lo_ranks[i].min(i + 1), hi_ranks[i].min(i + 1)))
                .collect();
        }
    }
    compute_bounds_merge_exact(ts, interval)
}

fn compute_bounds_merge_exact(ts: &[ExactRat], interval: &Interval) -> Vec<(usize, usize)> {
    let n = ts.len();
    let lo_ranks = match &interval.right {
        RightBound::Infinite => vec![0usize; n],
        RightBound::Finite(u) => {
            let shifted: Vec<ExactRat> = ts.par_iter().map(|t| t.sub(u)).collect();
            merge_ranks(!interval.right_open, ts, &shifted)
        }
    };
    let shifted_l: Vec<ExactRat> = ts.par_iter().map(|t| t.sub(&interval.left)).collect();
    let hi_ranks = merge_ranks(interval.left_open, ts, &shifted_l);
    (0..n)
        .map(|i| (lo_ranks[i].min(i + 1), hi_ranks[i].min(i + 1)))
        .collect()
}

/// C1 window bounds `[lo, stop)` via independent binary searches (`CRV.computeBoundsBSearch`).
pub fn compute_bounds_bsearch(ts: &[ExactRat], interval: &Interval) -> Vec<(usize, usize)> {
    (0..ts.len())
        .into_par_iter()
        .map(|i| {
            let prefix = &ts[..=i];
            let lo = prefix.partition_point(|tj| {
                let delta = ts[i].sub(tj);
                !interval.upper_ok(&delta)
            });
            let stop = prefix.partition_point(|tj| {
                let delta = ts[i].sub(tj);
                interval.lower_ok(&delta)
            });
            (lo, stop)
        })
        .collect()
}

fn witness_codes(xs: &[bool], want: bool) -> Vec<usize> {
    xs.par_iter()
        .enumerate()
        .map(|(i, &b)| if b == want { i + 1 } else { 0 })
        .collect()
}

fn eval_since_with_bounds(
    theta: &[bool],
    eta: &[bool],
    bounds: &[(usize, usize)],
) -> Vec<bool> {
    let bad_codes = witness_codes(theta, false);
    let good_codes = witness_codes(eta, true);
    let (bad, good) = rayon::join(
        || prefix_max_scan(&bad_codes),
        || prefix_max_scan(&good_codes),
    );
    (0..bounds.len())
        .into_par_iter()
        .map(|i| {
            let (lo, stop) = bounds[i];
            if lo < stop && stop <= i + 1 {
                let a = good[stop - 1];
                lo < a && bad[i] <= a
            } else {
                false
            }
        })
        .collect()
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
    if ts.is_empty() {
        return Vec::new();
    }
    let bounds = match mode {
        ScanMode::MergeRank => compute_bounds_merge(ts, interval),
        ScanMode::BinarySearch => compute_bounds_bsearch(ts, interval),
    };
    eval_since_with_bounds(theta, eta, &bounds)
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
    if ts.is_empty() {
        return Vec::new();
    }
    let rev_ts: Vec<ExactRat> = ts.iter().rev().map(ExactRat::neg).collect();
    let rev_theta: Vec<bool> = theta.iter().rev().copied().collect();
    let rev_eta: Vec<bool> = eta.iter().rev().copied().collect();
    let mut res = parallel_since_with_mode(&rev_ts, &rev_theta, &rev_eta, interval, mode);
    res.reverse();
    res
}
