/*
 * Reference CUDA C++17 kernels matching `algorithm/05-cuda-backend-architecture.md`
 * and `crates/crv-cuda/src/backend.rs` (`CpuSimBackend`) 1-to-1.
 *
 * Includes:
 *  - PTX-accelerated overflow-free unsigned diff `u128_diff_nonneg_ptx`
 *  - Kernel 1A/1B: Segmented CSR C1 binary search (`Since` and forward `Until`)
 *  - Kernel 1C:    Shift-free Segmented Odeh-Green-Birk MergePath
 *  - Kernel 2A/2B: 3-Pass Tiled Segmented Inclusive Prefix-Max / Suffix-Min Scan
 *  - Kernel 3A/3B: Bounds-guarded verdict emission & scatter
 *  - Kernel 4:     Segmented binary range-tree + conditional sorted exclusion probe (Helly)
 *  - Host staging drivers with stream synchronization & error cleanup (`cudaFree`/`cudaStreamDestroy`)
 */

#include "crv_cuda_abi.h"

#include <stdlib.h>
#include <string.h>

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define CRV_HD __host__ __device__ __forceinline__
#define CRV_GLOBAL __global__
#else
#define CRV_HD static inline
#define CRV_GLOBAL
#endif

CRV_HD int crv_i128_cmp(crv_i128_gpu a, crv_i128_gpu b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

CRV_HD int crv_u128_cmp(crv_u128_gpu a, crv_u128_gpu b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

/* Overflow-free `hi_ts - lo_ts` assuming `hi_ts >= lo_ts`. */
CRV_HD crv_u128_gpu crv_u128_diff_nonneg(crv_i128_gpu hi_ts, crv_i128_gpu lo_ts) {
    crv_u128_gpu out;
#if defined(__CUDA_ARCH__)
    uint64_t hi_u = (uint64_t)hi_ts.hi;
    uint64_t lo_u = (uint64_t)lo_ts.hi;
    asm("sub.cc.u64 %0, %2, %3;\n\t"
        "subc.u64   %1, %4, %5;"
        : "=&l"(out.lo), "=l"(out.hi)
        : "l"(hi_ts.lo), "l"(lo_ts.lo), "l"(hi_u), "l"(lo_u));
#else
    uint64_t borrow = (hi_ts.lo < lo_ts.lo) ? 1ULL : 0ULL;
    out.lo = hi_ts.lo - lo_ts.lo;
    out.hi = ((uint64_t)hi_ts.hi - (uint64_t)lo_ts.hi) - borrow;
#endif
    return out;
}

CRV_HD bool crv_lower_ok(crv_interval_gpu iv, crv_u128_gpu d) {
    int c = crv_u128_cmp(d, iv.left);
    return iv.left_open ? (c > 0) : (c >= 0);
}

CRV_HD bool crv_upper_ok(crv_interval_gpu iv, crv_u128_gpu d) {
    if (!iv.has_right) return true;
    int c = crv_u128_cmp(d, iv.right);
    return iv.right_open ? (c < 0) : (c <= 0);
}

CRV_HD crv_i128_gpu crv_load_ts(const uint64_t* ts_lo, const int64_t* ts_hi, uint32_t idx) {
    crv_i128_gpu out;
    out.lo = ts_lo[idx];
    out.hi = ts_hi[idx];
    return out;
}

/* Kernel 1A: Segmented Since C1 binary search over `[seg_start, t]`. */
CRV_GLOBAL void k_since_bounds_bsearch_csr(
    uint64_t n,
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    const uint32_t* seg_offsets,
    const uint32_t* seg_ids,
    crv_interval_gpu iv,
    uint32_t* lo_out,
    uint32_t* stop_out)
{
#ifdef __CUDACC__
    uint64_t t = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (t >= n) return;
    uint32_t seg = seg_ids[t];
    uint32_t s_start = seg_offsets[seg];
    uint32_t local_i = (uint32_t)t - s_start;
    crv_i128_gpu ti = crv_load_ts(ts_lo, ts_hi, (uint32_t)t);

    uint32_t l = 0, r = local_i + 1;
    while (l < r) {
        uint32_t mid = l + (r - l) / 2;
        crv_u128_gpu d = crv_u128_diff_nonneg(ti, crv_load_ts(ts_lo, ts_hi, s_start + mid));
        if (crv_upper_ok(iv, d)) r = mid; else l = mid + 1;
    }
    lo_out[t] = s_start + l;

    uint32_t l2 = 0, r2 = local_i + 1;
    while (l2 < r2) {
        uint32_t mid = l2 + (r2 - l2) / 2;
        crv_u128_gpu d = crv_u128_diff_nonneg(ti, crv_load_ts(ts_lo, ts_hi, s_start + mid));
        if (!crv_lower_ok(iv, d)) r2 = mid; else l2 = mid + 1;
    }
    stop_out[t] = s_start + l2;
#endif
}

/* Kernel 1B: Segmented Forward Until C1 binary search over `[t, seg_end)` (no negation). */
CRV_GLOBAL void k_until_bounds_bsearch_csr(
    uint64_t n,
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    const uint32_t* seg_offsets,
    const uint32_t* seg_ids,
    crv_interval_gpu iv,
    uint32_t* lo_out,
    uint32_t* stop_out)
{
#ifdef __CUDACC__
    uint64_t t = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (t >= n) return;
    uint32_t seg = seg_ids[t];
    uint32_t s_start = seg_offsets[seg];
    uint32_t s_end = seg_offsets[seg + 1];
    uint32_t len = s_end - s_start;
    uint32_t local_i = (uint32_t)t - s_start;
    crv_i128_gpu ti = crv_load_ts(ts_lo, ts_hi, (uint32_t)t);

    uint32_t l = local_i, r = len;
    while (l < r) {
        uint32_t mid = l + (r - l) / 2;
        crv_u128_gpu d = crv_u128_diff_nonneg(crv_load_ts(ts_lo, ts_hi, s_start + mid), ti);
        if (crv_lower_ok(iv, d)) r = mid; else l = mid + 1;
    }
    lo_out[t] = s_start + l;

    uint32_t l2 = local_i, r2 = len;
    while (l2 < r2) {
        uint32_t mid = l2 + (r2 - l2) / 2;
        crv_u128_gpu d = crv_u128_diff_nonneg(crv_load_ts(ts_lo, ts_hi, s_start + mid), ti);
        if (!crv_upper_ok(iv, d)) r2 = mid; else l2 = mid + 1;
    }
    stop_out[t] = s_start + l2;
#endif
}

/* Kernel 1C predicate: shift-free Odeh-Green-Birk rank comparator ([M-6]). */
enum {
    CRV_MP_SINCE_LO = 0,
    CRV_MP_SINCE_STOP = 1,
    CRV_MP_UNTIL_LO = 2,
    CRV_MP_UNTIL_STOP = 3
};

CRV_HD bool crv_mp_pred(int kind, crv_i128_gpu a_ts, crv_i128_gpu b_ts, crv_interval_gpu iv) {
    int cmp_ab = crv_i128_cmp(a_ts, b_ts);
    if (kind == CRV_MP_SINCE_LO) {
        return cmp_ab <= 0 && !crv_upper_ok(iv, crv_u128_diff_nonneg(b_ts, a_ts));
    } else if (kind == CRV_MP_SINCE_STOP) {
        return cmp_ab <= 0 && crv_lower_ok(iv, crv_u128_diff_nonneg(b_ts, a_ts));
    } else if (kind == CRV_MP_UNTIL_LO) {
        return cmp_ab < 0 || !crv_lower_ok(iv, crv_u128_diff_nonneg(a_ts, b_ts));
    } else {
        return cmp_ab < 0 || crv_upper_ok(iv, crv_u128_diff_nonneg(a_ts, b_ts));
    }
}

CRV_HD void crv_diag_cut(
    uint64_t d,
    uint32_t s_start,
    uint32_t m,
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    crv_interval_gpu iv,
    int kind,
    uint32_t* out_a,
    uint32_t* out_b)
{
    uint64_t a_min = (d > m) ? (d - m) : 0ULL;
    uint64_t a_max = (d < m) ? d : (uint64_t)m;
    uint64_t lo = a_min, hi = a_max;
    while (lo <= hi) {
        uint64_t a = lo + (hi - lo) / 2;
        uint64_t b = d - a;
        if (a < m && b > 0 && crv_mp_pred(kind,
            crv_load_ts(ts_lo, ts_hi, s_start + (uint32_t)a),
            crv_load_ts(ts_lo, ts_hi, s_start + (uint32_t)(b - 1)), iv)) {
            lo = a + 1;
        } else if (a > 0 && b < m && !crv_mp_pred(kind,
            crv_load_ts(ts_lo, ts_hi, s_start + (uint32_t)(a - 1)),
            crv_load_ts(ts_lo, ts_hi, s_start + (uint32_t)b), iv)) {
            hi = a - 1;
        } else {
            *out_a = (uint32_t)a;
            *out_b = (uint32_t)b;
            return;
        }
    }
    *out_a = (uint32_t)lo;
    *out_b = (uint32_t)(d - lo);
}

/* Kernel 1C: Per-segment tile MergePath launched one thread-block per diagonal tile. */
CRV_GLOBAL void k_bounds_merge_path_seg(
    uint32_t s_start,
    uint32_t m,
    uint64_t tile_size,
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    crv_interval_gpu iv,
    int kind,
    int is_until,
    uint32_t* out_bounds)
{
#ifdef __CUDACC__
    if (m == 0) return;
    uint64_t total_diag = (uint64_t)2 * (uint64_t)m;
    uint64_t tile_idx = (uint64_t)blockIdx.x;
    uint64_t d0 = tile_idx * tile_size;
    if (d0 >= total_diag) return;
    uint64_t d1 = d0 + tile_size;
    if (d1 > total_diag) d1 = total_diag;

    if (threadIdx.x != 0) return; /* Reference single-leader per diagonal tile for parity clarity. */

    uint32_t a0, b0, a1, b1;
    crv_diag_cut(d0, s_start, m, ts_lo, ts_hi, iv, kind, &a0, &b0);
    crv_diag_cut(d1, s_start, m, ts_lo, ts_hi, iv, kind, &a1, &b1);

    uint32_t a = a0, b = b0;
    while (a < a1 && b < b1) {
        if (crv_mp_pred(kind, crv_load_ts(ts_lo, ts_hi, s_start + a),
                        crv_load_ts(ts_lo, ts_hi, s_start + b), iv)) {
            a += 1;
        } else {
            uint32_t clamped = is_until ? (a > b ? a : b) : (a < b + 1 ? a : b + 1);
            out_bounds[s_start + b] = s_start + clamped;
            b += 1;
        }
    }
    while (b < b1) {
        uint32_t clamped = is_until ? (a > b ? a : b) : (a < b + 1 ? a : b + 1);
        out_bounds[s_start + b] = s_start + clamped;
        b += 1;
    }
#endif
}

/* Kernel 2: 3-Pass Tiled Segmented Inclusive Scan (block leader + spine + propagation). */
typedef struct crv_spine_entry {
    uint32_t first_seg;
    uint32_t last_seg;
    uint32_t carry_bad;
    uint32_t carry_good;
    uint32_t out_bad;
    uint32_t out_good;
} crv_spine_entry;

CRV_GLOBAL void k_seg_prefix_max_pass1(
    uint64_t n,
    const uint8_t* flags,
    const uint32_t* seg_ids,
    uint32_t* scan_bad,
    uint32_t* scan_good,
    crv_spine_entry* spine)
{
#ifdef __CUDACC__
    uint64_t blk = (uint64_t)blockIdx.x;
    uint64_t start = blk * (uint64_t)blockDim.x;
    if (start >= n || threadIdx.x != 0) return;
    uint64_t end = start + (uint64_t)blockDim.x;
    if (end > n) end = n;

    uint32_t acc_bad = 0, acc_good = 0;
    for (uint64_t t = start; t < end; ++t) {
        if (t == start || seg_ids[t] != seg_ids[t - 1]) {
            acc_bad = 0;
            acc_good = 0;
        }
        uint8_t f = flags[t];
        if ((f & CRV_FLAG_THETA) == 0 && (uint32_t)(t + 1) > acc_bad) acc_bad = (uint32_t)(t + 1);
        if ((f & CRV_FLAG_ETA) != 0 && (uint32_t)(t + 1) > acc_good) acc_good = (uint32_t)(t + 1);
        scan_bad[t] = acc_bad;
        scan_good[t] = acc_good;
    }
    spine[blk].first_seg = seg_ids[start];
    spine[blk].last_seg = seg_ids[end - 1];
    spine[blk].carry_bad = 0;
    spine[blk].carry_good = 0;
    spine[blk].out_bad = acc_bad;
    spine[blk].out_good = acc_good;
#endif
}

CRV_GLOBAL void k_seg_prefix_max_pass2(uint64_t num_blocks, crv_spine_entry* spine) {
#ifdef __CUDACC__
    if (blockIdx.x != 0 || threadIdx.x != 0) return;
    uint32_t run_seg = 0xFFFFFFFFU, run_bad = 0, run_good = 0;
    for (uint64_t b = 0; b < num_blocks; ++b) {
        uint32_t fs = spine[b].first_seg;
        uint32_t ls = spine[b].last_seg;
        if (b > 0 && fs == run_seg) {
            spine[b].carry_bad = run_bad;
            spine[b].carry_good = run_good;
        }
        if (fs == ls && b > 0 && fs == run_seg) {
            if (spine[b].out_bad > run_bad) run_bad = spine[b].out_bad;
            if (spine[b].out_good > run_good) run_good = spine[b].out_good;
        } else {
            run_seg = ls;
            run_bad = spine[b].out_bad;
            run_good = spine[b].out_good;
        }
    }
#endif
}

CRV_GLOBAL void k_seg_prefix_max_pass3(
    uint64_t n,
    const uint32_t* seg_ids,
    const crv_spine_entry* spine,
    uint32_t* scan_bad,
    uint32_t* scan_good)
{
#ifdef __CUDACC__
    uint64_t blk = (uint64_t)blockIdx.x;
    uint64_t t = blk * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (t >= n) return;
    crv_spine_entry s = spine[blk];
    if (seg_ids[t] == s.first_seg) {
        if (s.carry_bad > scan_bad[t]) scan_bad[t] = s.carry_bad;
        if (s.carry_good > scan_good[t]) scan_good[t] = s.carry_good;
    }
#endif
}

CRV_GLOBAL void k_seg_suffix_min_pass1(
    uint64_t n,
    const uint8_t* flags,
    const uint32_t* seg_offsets,
    const uint32_t* seg_ids,
    uint32_t* scan_bad,
    uint32_t* scan_good,
    crv_spine_entry* spine)
{
#ifdef __CUDACC__
    uint64_t blk = (uint64_t)blockIdx.x;
    uint64_t start = blk * (uint64_t)blockDim.x;
    if (start >= n || threadIdx.x != 0) return;
    uint64_t end = start + (uint64_t)blockDim.x;
    if (end > n) end = n;

    uint32_t acc_bad = 0xFFFFFFFFU, acc_good = 0xFFFFFFFFU;
    for (uint64_t t = end; t > start; --t) {
        uint64_t idx = t - 1;
        if (idx + 1 == end || seg_ids[idx] != seg_ids[idx + 1]) {
            uint32_t s_end = seg_offsets[seg_ids[idx] + 1];
            acc_bad = s_end;
            acc_good = s_end;
        }
        uint8_t f = flags[idx];
        if ((f & CRV_FLAG_THETA) == 0 && (uint32_t)idx < acc_bad) acc_bad = (uint32_t)idx;
        if ((f & CRV_FLAG_ETA) != 0 && (uint32_t)idx < acc_good) acc_good = (uint32_t)idx;
        scan_bad[idx] = acc_bad;
        scan_good[idx] = acc_good;
    }
    spine[blk].first_seg = seg_ids[start];
    spine[blk].last_seg = seg_ids[end - 1];
    spine[blk].carry_bad = 0xFFFFFFFFU;
    spine[blk].carry_good = 0xFFFFFFFFU;
    spine[blk].out_bad = acc_bad;
    spine[blk].out_good = acc_good;
#endif
}

CRV_GLOBAL void k_seg_suffix_min_pass2(uint64_t num_blocks, crv_spine_entry* spine) {
#ifdef __CUDACC__
    if (blockIdx.x != 0 || threadIdx.x != 0 || num_blocks == 0) return;
    uint32_t run_seg = 0xFFFFFFFFU, run_bad = 0xFFFFFFFFU, run_good = 0xFFFFFFFFU;
    for (uint64_t b_rev = num_blocks; b_rev > 0; --b_rev) {
        uint64_t b = b_rev - 1;
        uint32_t fs = spine[b].first_seg;
        uint32_t ls = spine[b].last_seg;
        if (b + 1 < num_blocks && ls == run_seg) {
            spine[b].carry_bad = run_bad;
            spine[b].carry_good = run_good;
        }
        if (fs == ls && b + 1 < num_blocks && ls == run_seg) {
            if (spine[b].out_bad < run_bad) run_bad = spine[b].out_bad;
            if (spine[b].out_good < run_good) run_good = spine[b].out_good;
        } else {
            run_seg = fs;
            run_bad = spine[b].out_bad;
            run_good = spine[b].out_good;
        }
    }
#endif
}

CRV_GLOBAL void k_seg_suffix_min_pass3(
    uint64_t n,
    const uint32_t* seg_ids,
    const crv_spine_entry* spine,
    uint32_t* scan_bad,
    uint32_t* scan_good)
{
#ifdef __CUDACC__
    uint64_t blk = (uint64_t)blockIdx.x;
    uint64_t t = blk * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (t >= n) return;
    crv_spine_entry s = spine[blk];
    if (seg_ids[t] == s.last_seg) {
        if (s.carry_bad < scan_bad[t]) scan_bad[t] = s.carry_bad;
        if (s.carry_good < scan_good[t]) scan_good[t] = s.carry_good;
    }
#endif
}

/* Kernel 3A/3B: Verdict evaluation + direct scatter to `orig_indices`. */
CRV_GLOBAL void k_eval_since_verdict(
    uint64_t n,
    const uint32_t* seg_offsets,
    const uint32_t* seg_ids,
    const uint32_t* orig_indices,
    const uint32_t* lo_bounds,
    const uint32_t* stop_bounds,
    const uint32_t* scan_bad,
    const uint32_t* scan_good,
    uint8_t* out_verdicts)
{
#ifdef __CUDACC__
    uint64_t t = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (t >= n) return;
    uint32_t s_start = seg_offsets[seg_ids[t]];
    uint32_t lo = lo_bounds[t];
    uint32_t stop = stop_bounds[t];
    uint8_t verdict = 0;
    if (s_start <= lo && lo < stop && stop <= (uint32_t)t + 1) {
        uint32_t a = scan_good[stop - 1];
        verdict = (lo < a && scan_bad[t] <= a) ? 1 : 0;
    }
    out_verdicts[orig_indices[t]] = verdict;
#endif
}

CRV_GLOBAL void k_eval_until_verdict(
    uint64_t n,
    const uint32_t* seg_offsets,
    const uint32_t* seg_ids,
    const uint32_t* orig_indices,
    const uint32_t* lo_bounds,
    const uint32_t* stop_bounds,
    const uint32_t* scan_bad,
    const uint32_t* scan_good,
    uint8_t* out_verdicts)
{
#ifdef __CUDACC__
    uint64_t t = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (t >= n) return;
    uint32_t s_end = seg_offsets[seg_ids[t] + 1];
    uint32_t lo = lo_bounds[t];
    uint32_t stop = stop_bounds[t];
    uint8_t verdict = 0;
    if ((uint32_t)t <= lo && lo < stop && stop <= s_end) {
        uint32_t g = scan_good[lo];
        verdict = (g < stop && g <= scan_bad[t]) ? 1 : 0;
    }
    out_verdicts[orig_indices[t]] = verdict;
#endif
}

/* Kernel 4: Multi-window Helly monoid reduction + conditional sorted-exclusion probe. */
CRV_HD crv_helly_bound_gpu crv_max_lower(crv_helly_bound_gpu a, crv_helly_bound_gpu b) {
    if (!a.present) return b;
    if (!b.present) return a;
    int c = crv_i128_cmp(a.val, b.val);
    if (c > 0) return a;
    if (c < 0) return b;
    return (a.strict >= b.strict) ? a : b;
}

CRV_HD crv_helly_bound_gpu crv_min_upper(crv_helly_bound_gpu a, crv_helly_bound_gpu b) {
    if (!a.present) return b;
    if (!b.present) return a;
    int c = crv_i128_cmp(a.val, b.val);
    if (c < 0) return a;
    if (c > 0) return b;
    return (a.strict >= b.strict) ? a : b;
}

CRV_HD crv_helly_monoid_gpu crv_helly_identity(void) {
    crv_helly_monoid_gpu id;
    id.lo.val.lo = 0; id.lo.val.hi = 0; id.lo.present = 0; id.lo.strict = 0;
    for (int i = 0; i < 6; ++i) id.lo._pad[i] = 0;
    id.hi = id.lo;
    id.guard_ok = 1;
    for (int i = 0; i < 7; ++i) id._pad[i] = 0;
    return id;
}

CRV_HD crv_helly_monoid_gpu crv_helly_combine(crv_helly_monoid_gpu a, crv_helly_monoid_gpu b) {
    crv_helly_monoid_gpu out = crv_helly_identity();
    out.lo = crv_max_lower(a.lo, b.lo);
    out.hi = crv_min_upper(a.hi, b.hi);
    out.guard_ok = (uint8_t)((a.guard_ok != 0) && (b.guard_ok != 0));
    return out;
}

CRV_HD int crv_excl_lt(crv_excluded_entry_gpu a, uint32_t seg_id, crv_i128_gpu val, uint32_t ev_idx) {
    if (a.seg_id != seg_id) return a.seg_id < seg_id;
    int c = crv_i128_cmp(a.val, val);
    if (c != 0) return c < 0;
    return a.event_idx < ev_idx;
}

CRV_GLOBAL void k_eval_helly_queries(
    uint64_t num_queries,
    uint64_t num_segments,
    uint64_t num_excl,
    const uint32_t* seg_offsets,
    const uint64_t* tree_offsets,
    const crv_helly_monoid_gpu* tree_nodes,
    const crv_excluded_entry_gpu* excl_sorted,
    const crv_helly_query_gpu* queries,
    uint8_t* out_sat,
    uint8_t* out_scanned,
    unsigned int* err_flag)
{
#ifdef __CUDACC__
    uint64_t qi = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (qi >= num_queries) return;
    crv_helly_query_gpu q = queries[qi];
    if ((uint64_t)q.seg_id >= num_segments || q.query_guard_ok > 1) {
        out_sat[qi] = 0;
        out_scanned[qi] = 0;
        if (err_flag) atomicExch(err_flag, 1U);
        return;
    }
    uint32_t seg_start = seg_offsets[q.seg_id];
    uint32_t seg_end = seg_offsets[q.seg_id + 1];
    if (seg_end < seg_start || (seg_end - seg_start) > (UINT32_MAX / 2U) ||
        q.lo_idx < seg_start || q.lo_idx > q.stop_idx || q.stop_idx > seg_end) {
        out_sat[qi] = 0;
        out_scanned[qi] = 0;
        if (err_flag) atomicExch(err_flag, 1U);
        return;
    }
    uint32_t seg_len = seg_end - seg_start;
    uint64_t tree_base = tree_offsets[q.seg_id];

    crv_helly_monoid_gpu acc = crv_helly_identity();
    acc.guard_ok = (uint8_t)(q.query_guard_ok != 0);
    if (seg_len > 0 && q.lo_idx < q.stop_idx) {
        uint32_t l = (q.lo_idx - seg_start) + seg_len;
        uint32_t r = (q.stop_idx - seg_start) + seg_len;
        while (l < r) {
            if (l & 1U) { acc = crv_helly_combine(acc, tree_nodes[tree_base + l]); l += 1; }
            if (r & 1U) { r -= 1; acc = crv_helly_combine(acc, tree_nodes[tree_base + r]); }
            l >>= 1; r >>= 1;
        }
    }

    if (!acc.guard_ok) {
        out_sat[qi] = 0; out_scanned[qi] = 0; return;
    }
    if (!acc.lo.present || !acc.hi.present) {
        out_sat[qi] = 1; out_scanned[qi] = 0; return;
    }
    int c = crv_i128_cmp(acc.lo.val, acc.hi.val);
    if (c < 0) {
        out_sat[qi] = 1; out_scanned[qi] = 0; return;
    }
    if (c > 0 || acc.lo.strict || acc.hi.strict) {
        out_sat[qi] = 0; out_scanned[qi] = 0; return;
    }

    uint64_t lo = 0, hi = num_excl;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2;
        if (crv_excl_lt(excl_sorted[mid], q.seg_id, acc.lo.val, q.lo_idx)) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    uint8_t hit = 0;
    if (lo < num_excl) {
        crv_excluded_entry_gpu e = excl_sorted[lo];
        if (e.seg_id == q.seg_id && crv_i128_cmp(e.val, acc.lo.val) == 0 && e.event_idx < q.stop_idx) {
            hit = 1;
        }
    }
    out_sat[qi] = hit ? 0 : 1;
    out_scanned[qi] = 1;
#endif
}

/* Host entrypoints ensuring stream cleanup on any allocation/launch error path ([M-11]). */
static inline void crv_zero_phase_timings(crv_cuda_phase_timings_t* out_timings) {
    if (out_timings) {
        out_timings->h2d_ms = 0.0f;
        out_timings->kernel_ms = 0.0f;
        out_timings->d2h_ms = 0.0f;
        out_timings->valid = 0;
        out_timings->_pad[0] = 0;
        out_timings->_pad[1] = 0;
        out_timings->_pad[2] = 0;
    }
}

#ifdef __CUDACC__
#define CRV_CUDA_CHECK(expr) do { if ((expr) != cudaSuccess) { status = CRV_CUDA_ERR_RUNTIME; goto cleanup; } } while (0)

int crv_cuda_is_available(void) {
    int dev_count = 0;
    if (cudaGetDeviceCount(&dev_count) != cudaSuccess || dev_count <= 0) {
        (void)cudaGetLastError();
        return 0;
    }
    return 1;
}

crv_cuda_status_t crv_cuda_device_name(char* out_buf, size_t buf_cap) {
    if (!out_buf || buf_cap == 0) return CRV_CUDA_ERR_INVALID_ARG;
    int dev_count = 0;
    if (cudaGetDeviceCount(&dev_count) != cudaSuccess || dev_count <= 0) {
        (void)cudaGetLastError();
        return CRV_CUDA_ERR_NO_DEVICE;
    }
    cudaDeviceProp prop;
    if (cudaGetDeviceProperties(&prop, 0) != cudaSuccess) {
        (void)cudaGetLastError();
        return CRV_CUDA_ERR_RUNTIME;
    }
    size_t name_len = strlen(prop.name);
    size_t copy_len = (name_len < (buf_cap - 1)) ? name_len : (buf_cap - 1);
    memcpy(out_buf, prop.name, copy_len);
    out_buf[copy_len] = '\0';
    return CRV_CUDA_OK;
}

crv_cuda_status_t crv_cuda_eval_temporal_csr_timed(
    uint64_t n, uint64_t num_segments,
    const uint64_t* h_ts_lo, const int64_t* h_ts_hi, const uint8_t* h_flags,
    const uint32_t* h_seg_offsets, const uint32_t* h_seg_ids, const uint32_t* h_orig_indices,
    crv_interval_gpu interval, int is_until, int use_merge_path, uint8_t* h_out_verdicts,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    if (n == 0) return CRV_CUDA_OK;
    if (!h_ts_lo || !h_ts_hi || !h_flags || !h_seg_offsets || !h_seg_ids || !h_orig_indices || !h_out_verdicts) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (num_segments == 0 || num_segments > (uint64_t)UINT32_MAX || n > (uint64_t)UINT32_MAX) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (h_seg_offsets[0] != 0 || (uint64_t)h_seg_offsets[num_segments] != n) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    for (uint64_t s = 0; s < num_segments; ++s) {
        if (h_seg_offsets[s] > h_seg_offsets[s + 1]) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
    }
    int dev_count = 0;
    if (cudaGetDeviceCount(&dev_count) != cudaSuccess || dev_count <= 0) return CRV_CUDA_ERR_NO_DEVICE;

    crv_cuda_status_t status = CRV_CUDA_OK;
    cudaStream_t stream = NULL;
    cudaEvent_t ev_start = NULL, ev_h2d_end = NULL, ev_kernel_end = NULL, ev_d2h_end = NULL;
    uint64_t *d_lo = NULL; int64_t *d_hi = NULL; uint8_t *d_flags = NULL, *d_out = NULL;
    uint32_t *d_seg_off = NULL, *d_seg_ids = NULL, *d_orig = NULL;
    uint32_t *d_b_lo = NULL, *d_b_stop = NULL, *d_bad = NULL, *d_good = NULL;
    crv_spine_entry *d_spine = NULL;
    const uint64_t bdim = 256;
    const uint64_t grid = (n + bdim - 1) / bdim;

    CRV_CUDA_CHECK(cudaStreamCreate(&stream));
    if (out_timings) {
        CRV_CUDA_CHECK(cudaEventCreate(&ev_start));
        CRV_CUDA_CHECK(cudaEventCreate(&ev_h2d_end));
        CRV_CUDA_CHECK(cudaEventCreate(&ev_kernel_end));
        CRV_CUDA_CHECK(cudaEventCreate(&ev_d2h_end));
    }
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_lo, (size_t)n * sizeof(uint64_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_hi, (size_t)n * sizeof(int64_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_flags, (size_t)n * sizeof(uint8_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_seg_off, (size_t)(num_segments + 1) * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_seg_ids, (size_t)n * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_orig, (size_t)n * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_b_lo, (size_t)n * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_b_stop, (size_t)n * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_bad, (size_t)n * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_good, (size_t)n * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_spine, (size_t)grid * sizeof(crv_spine_entry)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_out, (size_t)n * sizeof(uint8_t)));

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_start, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_lo, h_ts_lo, (size_t)n * sizeof(uint64_t), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_hi, h_ts_hi, (size_t)n * sizeof(int64_t), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_flags, h_flags, (size_t)n * sizeof(uint8_t), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_seg_off, h_seg_offsets, (size_t)(num_segments + 1) * sizeof(uint32_t), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_seg_ids, h_seg_ids, (size_t)n * sizeof(uint32_t), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_orig, h_orig_indices, (size_t)n * sizeof(uint32_t), cudaMemcpyHostToDevice, stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_h2d_end, stream));

    if (!use_merge_path) {
        if (is_until) {
            k_until_bounds_bsearch_csr<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(
                n, d_lo, d_hi, d_seg_off, d_seg_ids, interval, d_b_lo, d_b_stop);
        } else {
            k_since_bounds_bsearch_csr<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(
                n, d_lo, d_hi, d_seg_off, d_seg_ids, interval, d_b_lo, d_b_stop);
        }
        CRV_CUDA_CHECK(cudaGetLastError());
    } else {
        for (uint64_t s = 0; s < num_segments; ++s) {
            uint32_t s_start = h_seg_offsets[s];
            uint32_t m = h_seg_offsets[s + 1] - s_start;
            if (m == 0) continue;
            uint64_t total_diag = (uint64_t)2 * (uint64_t)m;
            uint64_t tiles = (total_diag + bdim - 1) / bdim;
            int k_lo = is_until ? CRV_MP_UNTIL_LO : CRV_MP_SINCE_LO;
            int k_stop = is_until ? CRV_MP_UNTIL_STOP : CRV_MP_SINCE_STOP;
            k_bounds_merge_path_seg<<<(unsigned)tiles, (unsigned)bdim, 0, stream>>>(
                s_start, m, bdim, d_lo, d_hi, interval, k_lo, is_until, d_b_lo);
            CRV_CUDA_CHECK(cudaGetLastError());
            k_bounds_merge_path_seg<<<(unsigned)tiles, (unsigned)bdim, 0, stream>>>(
                s_start, m, bdim, d_lo, d_hi, interval, k_stop, is_until, d_b_stop);
            CRV_CUDA_CHECK(cudaGetLastError());
        }
    }
    if (is_until) {
        k_seg_suffix_min_pass1<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(n, d_flags, d_seg_off, d_seg_ids, d_bad, d_good, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_suffix_min_pass2<<<1, 1, 0, stream>>>(grid, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_suffix_min_pass3<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(n, d_seg_ids, d_spine, d_bad, d_good);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_eval_until_verdict<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(n, d_seg_off, d_seg_ids, d_orig, d_b_lo, d_b_stop, d_bad, d_good, d_out);
    } else {
        k_seg_prefix_max_pass1<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(n, d_flags, d_seg_ids, d_bad, d_good, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_prefix_max_pass2<<<1, 1, 0, stream>>>(grid, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_prefix_max_pass3<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(n, d_seg_ids, d_spine, d_bad, d_good);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_eval_since_verdict<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(n, d_seg_off, d_seg_ids, d_orig, d_b_lo, d_b_stop, d_bad, d_good, d_out);
    }
    CRV_CUDA_CHECK(cudaGetLastError());
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_kernel_end, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_out_verdicts, d_out, (size_t)n * sizeof(uint8_t), cudaMemcpyDeviceToHost, stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_d2h_end, stream));
    CRV_CUDA_CHECK(cudaStreamSynchronize(stream));
    if (out_timings) {
        float h2d_ms = 0.0f, kernel_ms = 0.0f, d2h_ms = 0.0f;
        CRV_CUDA_CHECK(cudaEventElapsedTime(&h2d_ms, ev_start, ev_h2d_end));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&kernel_ms, ev_h2d_end, ev_kernel_end));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&d2h_ms, ev_kernel_end, ev_d2h_end));
        out_timings->h2d_ms = h2d_ms;
        out_timings->kernel_ms = kernel_ms;
        out_timings->d2h_ms = d2h_ms;
        out_timings->valid = 1;
    }

cleanup:
    if (ev_start) cudaEventDestroy(ev_start);
    if (ev_h2d_end) cudaEventDestroy(ev_h2d_end);
    if (ev_kernel_end) cudaEventDestroy(ev_kernel_end);
    if (ev_d2h_end) cudaEventDestroy(ev_d2h_end);
    cudaFree(d_lo); cudaFree(d_hi); cudaFree(d_flags); cudaFree(d_seg_off);
    cudaFree(d_seg_ids); cudaFree(d_orig); cudaFree(d_b_lo); cudaFree(d_b_stop);
    cudaFree(d_bad); cudaFree(d_good); cudaFree(d_spine); cudaFree(d_out);
    if (stream) cudaStreamDestroy(stream);
    (void)cudaGetLastError();
    return status;
}

crv_cuda_status_t crv_cuda_eval_temporal_csr(
    uint64_t n, uint64_t num_segments,
    const uint64_t* h_ts_lo, const int64_t* h_ts_hi, const uint8_t* h_flags,
    const uint32_t* h_seg_offsets, const uint32_t* h_seg_ids, const uint32_t* h_orig_indices,
    crv_interval_gpu interval, int is_until, int use_merge_path, uint8_t* h_out_verdicts)
{
    return crv_cuda_eval_temporal_csr_timed(
        n, num_segments, h_ts_lo, h_ts_hi, h_flags,
        h_seg_offsets, h_seg_ids, h_orig_indices,
        interval, is_until, use_merge_path, h_out_verdicts, NULL);
}

crv_cuda_status_t crv_cuda_eval_helly_csr_timed(
    uint64_t num_events, uint64_t num_segments, uint64_t num_excl, uint64_t num_queries,
    const uint32_t* h_seg_offsets, const crv_helly_monoid_gpu* h_event_monoids,
    const crv_excluded_entry_gpu* h_excluded_sorted, const crv_helly_query_gpu* h_queries,
    uint8_t* h_out_sat, uint8_t* h_out_scanned,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    if (num_queries == 0) return CRV_CUDA_OK;
    if (!h_seg_offsets || !h_queries || !h_out_sat || !h_out_scanned) return CRV_CUDA_ERR_INVALID_ARG;
    if ((num_events > 0 && !h_event_monoids) || (num_excl > 0 && !h_excluded_sorted)) return CRV_CUDA_ERR_INVALID_ARG;
    if (num_segments == 0 || num_segments > (uint64_t)UINT32_MAX || num_events > (uint64_t)UINT32_MAX) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (h_seg_offsets[0] != 0 || (uint64_t)h_seg_offsets[num_segments] != num_events) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    for (uint64_t s = 0; s < num_segments; ++s) {
        uint32_t s0 = h_seg_offsets[s];
        uint32_t s1 = h_seg_offsets[s + 1];
        if (s0 > s1 || (s1 - s0) > (UINT32_MAX / 2U)) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
    }
    for (uint64_t qi = 0; qi < num_queries; ++qi) {
        crv_helly_query_gpu q = h_queries[qi];
        if ((uint64_t)q.seg_id >= num_segments || q.query_guard_ok > 1) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
        uint32_t s0 = h_seg_offsets[q.seg_id];
        uint32_t s1 = h_seg_offsets[q.seg_id + 1];
        if (q.lo_idx < s0 || q.lo_idx > q.stop_idx || q.stop_idx > s1) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
    }
    for (uint64_t ei = 0; ei < num_excl; ++ei) {
        crv_excluded_entry_gpu e = h_excluded_sorted[ei];
        if ((uint64_t)e.seg_id >= num_segments) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
        uint32_t s0 = h_seg_offsets[e.seg_id];
        uint32_t s1 = h_seg_offsets[e.seg_id + 1];
        if (e.event_idx < s0 || e.event_idx >= s1) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
        if (ei > 0) {
            crv_excluded_entry_gpu prev = h_excluded_sorted[ei - 1];
            if (crv_excl_lt(e, prev.seg_id, prev.val, prev.event_idx)) {
                return CRV_CUDA_ERR_INVALID_ARG;
            }
        }
    }
    int dev_count = 0;
    if (cudaGetDeviceCount(&dev_count) != cudaSuccess || dev_count <= 0) {
        (void)cudaGetLastError();
        return CRV_CUDA_ERR_NO_DEVICE;
    }

    crv_cuda_status_t status = CRV_CUDA_OK;
    cudaStream_t stream = NULL;
    cudaEvent_t ev_start = NULL, ev_h2d_end = NULL, ev_kernel_end = NULL, ev_d2h_end = NULL;
    uint32_t *d_seg_off = NULL;
    uint64_t *d_tree_off = NULL;
    crv_helly_monoid_gpu *d_tree = NULL;
    crv_excluded_entry_gpu *d_excl = NULL;
    crv_helly_query_gpu *d_q = NULL;
    uint8_t *d_sat = NULL, *d_scan = NULL;
    unsigned int *d_err = NULL;
    unsigned int h_err = 0;

    /* Host segment-tree prebuild mirrors CpuSimBackend before H2D staging. */
    uint64_t total_nodes = 2 * num_events;
    uint64_t* h_tree_off = (uint64_t*)calloc((size_t)(num_segments + 1), sizeof(uint64_t));
    crv_helly_monoid_gpu* h_tree = (crv_helly_monoid_gpu*)calloc((size_t)(total_nodes ? total_nodes : 1), sizeof(crv_helly_monoid_gpu));
    if (!h_tree_off || !h_tree) { free(h_tree_off); free(h_tree); return CRV_CUDA_ERR_RUNTIME; }
    for (uint64_t s = 0; s < num_segments; ++s) {
        uint32_t s_start = h_seg_offsets[s];
        uint32_t len = h_seg_offsets[s + 1] - s_start;
        uint64_t base = h_tree_off[s];
        h_tree_off[s + 1] = base + 2ULL * (uint64_t)len;
        if (len > 0) h_tree[base] = crv_helly_identity();
        for (uint32_t i = 0; i < len; ++i) h_tree[base + len + i] = h_event_monoids[s_start + i];
        for (uint32_t i = len; i > 1; --i) {
            uint32_t idx = i - 1;
            h_tree[base + idx] = crv_helly_combine(h_tree[base + 2 * idx], h_tree[base + 2 * idx + 1]);
        }
    }

    CRV_CUDA_CHECK(cudaStreamCreate(&stream));
    if (out_timings) {
        CRV_CUDA_CHECK(cudaEventCreate(&ev_start));
        CRV_CUDA_CHECK(cudaEventCreate(&ev_h2d_end));
        CRV_CUDA_CHECK(cudaEventCreate(&ev_kernel_end));
        CRV_CUDA_CHECK(cudaEventCreate(&ev_d2h_end));
    }
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_seg_off, (size_t)(num_segments + 1) * sizeof(uint32_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_tree_off, (size_t)(num_segments + 1) * sizeof(uint64_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_tree, (size_t)(total_nodes ? total_nodes : 1) * sizeof(crv_helly_monoid_gpu)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_excl, (size_t)(num_excl ? num_excl : 1) * sizeof(crv_excluded_entry_gpu)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_q, (size_t)num_queries * sizeof(crv_helly_query_gpu)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_sat, (size_t)num_queries * sizeof(uint8_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_scan, (size_t)num_queries * sizeof(uint8_t)));
    CRV_CUDA_CHECK(cudaMalloc((void**)&d_err, sizeof(unsigned int)));

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_start, stream));
    CRV_CUDA_CHECK(cudaMemsetAsync(d_err, 0, sizeof(unsigned int), stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_seg_off, h_seg_offsets, (size_t)(num_segments + 1) * sizeof(uint32_t), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_tree_off, h_tree_off, (size_t)(num_segments + 1) * sizeof(uint64_t), cudaMemcpyHostToDevice, stream));
    if (total_nodes > 0) CRV_CUDA_CHECK(cudaMemcpyAsync(d_tree, h_tree, (size_t)total_nodes * sizeof(crv_helly_monoid_gpu), cudaMemcpyHostToDevice, stream));
    if (num_excl > 0) CRV_CUDA_CHECK(cudaMemcpyAsync(d_excl, h_excluded_sorted, (size_t)num_excl * sizeof(crv_excluded_entry_gpu), cudaMemcpyHostToDevice, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_q, h_queries, (size_t)num_queries * sizeof(crv_helly_query_gpu), cudaMemcpyHostToDevice, stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_h2d_end, stream));

    {
        const uint64_t bdim = 256;
        const uint64_t grid = (num_queries + bdim - 1) / bdim;
        k_eval_helly_queries<<<(unsigned)grid, (unsigned)bdim, 0, stream>>>(
            num_queries, num_segments, num_excl, d_seg_off, d_tree_off, d_tree, d_excl, d_q, d_sat, d_scan, d_err);
        CRV_CUDA_CHECK(cudaGetLastError());
        if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_kernel_end, stream));
    }
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_out_sat, d_sat, (size_t)num_queries * sizeof(uint8_t), cudaMemcpyDeviceToHost, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_out_scanned, d_scan, (size_t)num_queries * sizeof(uint8_t), cudaMemcpyDeviceToHost, stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(&h_err, d_err, sizeof(unsigned int), cudaMemcpyDeviceToHost, stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ev_d2h_end, stream));
    CRV_CUDA_CHECK(cudaStreamSynchronize(stream));
    if (h_err != 0) {
        status = CRV_CUDA_ERR_INVALID_ARG;
    } else if (out_timings) {
        float h2d_ms = 0.0f, kernel_ms = 0.0f, d2h_ms = 0.0f;
        CRV_CUDA_CHECK(cudaEventElapsedTime(&h2d_ms, ev_start, ev_h2d_end));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&kernel_ms, ev_h2d_end, ev_kernel_end));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&d2h_ms, ev_kernel_end, ev_d2h_end));
        out_timings->h2d_ms = h2d_ms;
        out_timings->kernel_ms = kernel_ms;
        out_timings->d2h_ms = d2h_ms;
        out_timings->valid = 1;
    }

cleanup:
    if (ev_start) cudaEventDestroy(ev_start);
    if (ev_h2d_end) cudaEventDestroy(ev_h2d_end);
    if (ev_kernel_end) cudaEventDestroy(ev_kernel_end);
    if (ev_d2h_end) cudaEventDestroy(ev_d2h_end);
    free(h_tree_off); free(h_tree);
    cudaFree(d_seg_off); cudaFree(d_tree_off); cudaFree(d_tree);
    cudaFree(d_excl); cudaFree(d_q); cudaFree(d_sat); cudaFree(d_scan); cudaFree(d_err);
    if (stream) cudaStreamDestroy(stream);
    (void)cudaGetLastError();
    return status;
}

crv_cuda_status_t crv_cuda_eval_helly_csr(
    uint64_t num_events, uint64_t num_segments, uint64_t num_excl, uint64_t num_queries,
    const uint32_t* h_seg_offsets, const crv_helly_monoid_gpu* h_event_monoids,
    const crv_excluded_entry_gpu* h_excluded_sorted, const crv_helly_query_gpu* h_queries,
    uint8_t* h_out_sat, uint8_t* h_out_scanned)
{
    return crv_cuda_eval_helly_csr_timed(
        num_events, num_segments, num_excl, num_queries,
        h_seg_offsets, h_event_monoids, h_excluded_sorted, h_queries,
        h_out_sat, h_out_scanned, NULL);
}


/* Route 3: certified 1D NRA interval filtering. */
#include <math.h>

static constexpr int MAX_RPN_STACK = 64;
static constexpr int MAX_BISECT_STACK = 64;
static constexpr uint8_t MAX_BISECT_DEPTH = 6;
static constexpr uint8_t NRA_TAIL_MASK = CRV_NRA_TAIL_POS_TRUE | CRV_NRA_TAIL_NEG_TRUE;

enum class IntervalBool3 : uint8_t { CertFalse, Unknown, CertTrue };

struct NraExtInterval {
    double lo;
    double hi;
    bool unknown;
};

__device__ __forceinline__ NraExtInterval nra_interval(double lo, double hi) {
    return {lo, hi, !isfinite(lo) || !isfinite(hi)};
}

__device__ __forceinline__ NraExtInterval nra_add(NraExtInterval a, NraExtInterval b) {
    if (a.unknown || b.unknown) return {0.0, 0.0, true};
#ifdef __CUDA_ARCH__
    return nra_interval(__dadd_rd(a.lo, b.lo), __dadd_ru(a.hi, b.hi));
#else
    return nra_interval(nextafter(a.lo + b.lo, -HUGE_VAL), nextafter(a.hi + b.hi, HUGE_VAL));
#endif
}

[[maybe_unused]] __device__ __forceinline__ NraExtInterval nra_sub(
    NraExtInterval a, NraExtInterval b)
{
    if (a.unknown || b.unknown) return {0.0, 0.0, true};
#ifdef __CUDA_ARCH__
    return nra_interval(__dsub_rd(a.lo, b.hi), __dsub_ru(a.hi, b.lo));
#else
    return nra_interval(nextafter(a.lo - b.hi, -HUGE_VAL), nextafter(a.hi - b.lo, HUGE_VAL));
#endif
}

__device__ __forceinline__ NraExtInterval nra_mul(NraExtInterval a, NraExtInterval b) {
    if (a.unknown || b.unknown) return {0.0, 0.0, true};
    const double lhs[] = {a.lo, a.lo, a.hi, a.hi};
    const double rhs[] = {b.lo, b.hi, b.lo, b.hi};
    double lo = HUGE_VAL, hi = -HUGE_VAL;
    for (int i = 0; i < 4; ++i) {
#ifdef __CUDA_ARCH__
        double down = __dmul_rd(lhs[i], rhs[i]);
        double up = __dmul_ru(lhs[i], rhs[i]);
#else
        double down = nextafter(lhs[i] * rhs[i], -HUGE_VAL);
        double up = nextafter(lhs[i] * rhs[i], HUGE_VAL);
#endif
        if (!isfinite(down) || !isfinite(up)) return {0.0, 0.0, true};
        lo = fmin(lo, down);
        hi = fmax(hi, up);
    }
    return {lo, hi, false};
}

__device__ __forceinline__ IntervalBool3 nra_not(IntervalBool3 value) {
    if (value == IntervalBool3::CertTrue) return IntervalBool3::CertFalse;
    if (value == IntervalBool3::CertFalse) return IntervalBool3::CertTrue;
    return IntervalBool3::Unknown;
}

__device__ __forceinline__ IntervalBool3 nra_and(IntervalBool3 lhs, IntervalBool3 rhs) {
    if (lhs == IntervalBool3::CertFalse || rhs == IntervalBool3::CertFalse) {
        return IntervalBool3::CertFalse;
    }
    if (lhs == IntervalBool3::CertTrue && rhs == IntervalBool3::CertTrue) {
        return IntervalBool3::CertTrue;
    }
    return IntervalBool3::Unknown;
}

__device__ __forceinline__ IntervalBool3 nra_or(IntervalBool3 lhs, IntervalBool3 rhs) {
    if (lhs == IntervalBool3::CertTrue || rhs == IntervalBool3::CertTrue) {
        return IntervalBool3::CertTrue;
    }
    if (lhs == IntervalBool3::CertFalse && rhs == IntervalBool3::CertFalse) {
        return IntervalBool3::CertFalse;
    }
    return IntervalBool3::Unknown;
}

__device__ __forceinline__ bool nra_eval_poly(
    const crv_nra_filter_batch_t& batch, uint32_t poly, NraExtInterval x, NraExtInterval& out)
{
    if (poly >= batch.poly_count) return false;
    const uint32_t start = batch.h_poly_coeff_offsets[poly];
    const uint32_t end = batch.h_poly_coeff_offsets[(uint64_t)poly + 1];
    if (start > end || end > batch.coeff_count) return false;

    out = {0.0, 0.0, false};
    for (uint32_t i = end; i > start;) {
        --i;
        const double lo = batch.h_poly_coeff_lo[i];
        const double hi = batch.h_poly_coeff_hi[i];
        if (!isfinite(lo) || !isfinite(hi) || lo > hi) return false;
        const NraExtInterval c = {lo, hi, false};
        // Initializing with the leading coefficient omits the exact 0*x identity.
        out = i == end - 1 ? c : nra_add(c, nra_mul(x, out));
    }
    return true;
}

__device__ __forceinline__ IntervalBool3 nra_eval_atom(uint8_t op, NraExtInterval value) {
    if (value.unknown) return IntervalBool3::Unknown;
    const double lo = value.lo, hi = value.hi;
    const bool zero = lo == 0.0 && hi == 0.0;
    const bool excludes_zero = hi < 0.0 || lo > 0.0;
    bool certain, impossible;
    switch (op) {
        case CRV_NRA_CMP_EQ: certain = zero; impossible = excludes_zero; break;
        case CRV_NRA_CMP_NE: certain = excludes_zero; impossible = zero; break;
        case CRV_NRA_CMP_LT: certain = hi < 0.0; impossible = lo >= 0.0; break;
        case CRV_NRA_CMP_LE: certain = hi <= 0.0; impossible = lo > 0.0; break;
        case CRV_NRA_CMP_GT: certain = lo > 0.0; impossible = hi <= 0.0; break;
        case CRV_NRA_CMP_GE: certain = lo >= 0.0; impossible = hi < 0.0; break;
        default: return IntervalBool3::Unknown;
    }
    if (certain) return IntervalBool3::CertTrue;
    if (impossible) return IntervalBool3::CertFalse;
    return IntervalBool3::Unknown;
}

struct NraRpnValue {
    uint32_t node;
    IntervalBool3 verdict;
};

// A false return marks a fatal input/stack error independently of Kleene truth.
__device__ __forceinline__ bool nra_eval_rpn(
    const crv_nra_filter_batch_t& batch, uint32_t start, uint32_t end,
    NraExtInterval x, IntervalBool3& out)
{
    NraRpnValue stack[MAX_RPN_STACK];
    int depth = 0;
    for (uint32_t node = start; node < end; ++node) {
        const uint8_t kind = batch.h_node_kinds[node];
        const uint32_t lhs = batch.h_node_lhs_or_poly[node];
        const uint32_t rhs = batch.h_node_rhs[node];
        IntervalBool3 value;
        switch (kind) {
            case CRV_NRA_NODE_GUARD_FALSE: value = IntervalBool3::CertFalse; break;
            case CRV_NRA_NODE_GUARD_TRUE: value = IntervalBool3::CertTrue; break;
            case CRV_NRA_NODE_ATOM: {
                const uint8_t op = batch.h_node_op_or_val[node];
                NraExtInterval interval;
                if (op > CRV_NRA_CMP_GE || !nra_eval_poly(batch, lhs, x, interval)) return false;
                value = nra_eval_atom(op, interval);
                break;
            }
            case CRV_NRA_NODE_NEG:
                if (depth < 1 || stack[depth - 1].node != lhs) return false;
                value = nra_not(stack[--depth].verdict);
                break;
            case CRV_NRA_NODE_CONJ:
            case CRV_NRA_NODE_DISJ: {
                if (depth < 2 || stack[depth - 2].node != lhs || stack[depth - 1].node != rhs) {
                    return false;
                }
                depth -= 2;
                const IntervalBool3 a = stack[depth].verdict, b = stack[depth + 1].verdict;
                value = kind == CRV_NRA_NODE_CONJ ? nra_and(a, b) : nra_or(a, b);
                break;
            }
            default: return false;
        }
        if (depth == MAX_RPN_STACK) return false;
        stack[depth++] = {node - start, value};
    }
    if (depth != 1) return false;
    out = stack[0].verdict;
    return true;
}

struct NraBisectCell {
    double lo;
    double hi;
    uint8_t depth;
};

CRV_GLOBAL void k_filter_nra_windows(crv_nra_filter_batch_t batch, uint8_t* out) {
    const uint64_t fid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (fid >= batch.formula_count) return;
    out[fid] = CRV_NRA_VERDICT_UNKNOWN;
    const uint32_t start = batch.h_formula_node_offsets[fid];
    const uint32_t end = batch.h_formula_node_offsets[fid + 1];
    if (start >= end || end > batch.node_count) return;
    if ((batch.h_tail_true_flags[fid] & NRA_TAIL_MASK) != 0) {
        out[fid] = CRV_NRA_VERDICT_DEFINITE_TRUE;
        return;
    }

    const double b = batch.h_cauchy_bounds[fid];
    const uint32_t grid_cells = batch.grid_cells;
    if (!isfinite(b) || b < 1.0 || grid_cells == 0) return;
    double cur_lo = -b;
    bool all_false = true;
    NraBisectCell work[MAX_BISECT_STACK];
    for (uint32_t k = 0; k < grid_cells; ++k) {
        double cur_hi = b;
        if (k + 1 != grid_cells) {
            const double candidate = ((2.0 * (double)(k + 1) / (double)grid_cells) - 1.0) * b;
            cur_hi = fmax(cur_lo, fmin(candidate, b));
        }
        work[0] = {cur_lo, cur_hi, 0};
        int len = 1;
        while (len > 0) {
            const NraBisectCell cell = work[--len];
            IntervalBool3 verdict;
            if (!nra_eval_rpn(batch, start, end, {cell.lo, cell.hi, false}, verdict)) return;
            if (verdict == IntervalBool3::CertTrue) {
                out[fid] = CRV_NRA_VERDICT_DEFINITE_TRUE;
                return;
            }
            if (verdict == IntervalBool3::Unknown) {
                const double mid = cell.lo * 0.5 + cell.hi * 0.5;
                if (cell.depth < MAX_BISECT_DEPTH && cell.lo < mid && mid < cell.hi) {
                    if (len + 2 > MAX_BISECT_STACK) return;
                    const uint8_t depth = cell.depth + 1;
                    work[len++] = {mid, cell.hi, depth};
                    work[len++] = {cell.lo, mid, depth};
                } else {
                    all_false = false;
                }
            }
        }
        cur_lo = cur_hi;
    }
    if (all_false) out[fid] = CRV_NRA_VERDICT_DEFINITE_FALSE;
}

static bool nra_valid_offsets(const uint32_t* offsets, uint64_t rows, uint64_t total) {
    if (!offsets || offsets[0] != 0 || offsets[rows] != total) return false;
    for (uint64_t i = 0; i < rows; ++i) {
        if (offsets[i] > offsets[i + 1]) return false;
    }
    return true;
}

static crv_cuda_status_t nra_validate_batch(const crv_nra_filter_batch_t* batch, const uint8_t* out) {
    if (!batch || batch->grid_cells == 0) return CRV_CUDA_ERR_INVALID_ARG;
    const uint64_t formulas = batch->formula_count, nodes = batch->node_count;
    const uint64_t polys = batch->poly_count, coeffs = batch->coeff_count;
    if (formulas > UINT32_MAX || nodes > UINT32_MAX || polys > UINT32_MAX || coeffs > UINT32_MAX ||
        (formulas && (!out || !batch->h_tail_true_flags || !batch->h_cauchy_bounds)) ||
        (nodes && (!batch->h_node_kinds || !batch->h_node_op_or_val ||
                   !batch->h_node_lhs_or_poly || !batch->h_node_rhs)) ||
        (coeffs && (!batch->h_poly_coeff_lo || !batch->h_poly_coeff_hi)) ||
        !nra_valid_offsets(batch->h_formula_node_offsets, formulas, nodes) ||
        !nra_valid_offsets(batch->h_poly_coeff_offsets, polys, coeffs)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    for (uint64_t i = 0; i < coeffs; ++i) {
        const double lo = batch->h_poly_coeff_lo[i], hi = batch->h_poly_coeff_hi[i];
        if (!isfinite(lo) || !isfinite(hi) || lo > hi) return CRV_CUDA_ERR_INVALID_ARG;
    }
    uint32_t largest = 0;
    for (uint64_t fid = 0; fid < formulas; ++fid) {
        const double b = batch->h_cauchy_bounds[fid];
        const uint32_t count = batch->h_formula_node_offsets[fid + 1] -
                               batch->h_formula_node_offsets[fid];
        if (!isfinite(b) || b < 1.0 || (batch->h_tail_true_flags[fid] & ~NRA_TAIL_MASK) || count == 0) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
        if (count > largest) largest = count;
    }
    if (formulas == 0) return CRV_CUDA_OK;
    uint32_t* roots = static_cast<uint32_t*>(malloc((size_t)largest * sizeof(uint32_t)));
    if (!roots) return CRV_CUDA_ERR_RUNTIME;
    crv_cuda_status_t status = CRV_CUDA_ERR_INVALID_ARG;
    for (uint64_t fid = 0; fid < formulas; ++fid) {
        const uint32_t start = batch->h_formula_node_offsets[fid];
        const uint32_t end = batch->h_formula_node_offsets[fid + 1];
        size_t depth = 0;
        for (uint32_t node = start; node < end; ++node) {
            const uint32_t lhs = batch->h_node_lhs_or_poly[node], rhs = batch->h_node_rhs[node];
            switch (batch->h_node_kinds[node]) {
                case CRV_NRA_NODE_GUARD_FALSE:
                case CRV_NRA_NODE_GUARD_TRUE:
                    break;
                case CRV_NRA_NODE_ATOM:
                    if (lhs >= polys || batch->h_node_op_or_val[node] > CRV_NRA_CMP_GE) goto cleanup;
                    break;
                case CRV_NRA_NODE_NEG:
                    if (depth < 1 || roots[--depth] != lhs) goto cleanup;
                    break;
                case CRV_NRA_NODE_CONJ:
                case CRV_NRA_NODE_DISJ:
                    if (depth < 2 || roots[depth - 2] != lhs || roots[depth - 1] != rhs) goto cleanup;
                    depth -= 2;
                    break;
                default: goto cleanup;
            }
            roots[depth++] = node - start;
        }
        if (depth != 1) goto cleanup;
    }
    status = CRV_CUDA_OK;

cleanup:
    free(roots);
    return status;
}

template <typename T>
static cudaError_t nra_alloc(const T*& dst, size_t count) {
    if (!count) return cudaSuccess;
    void* ptr = nullptr;
    cudaError_t status = cudaMalloc(&ptr, count * sizeof(T));
    if (status == cudaSuccess) dst = static_cast<T*>(ptr);
    return status;
}

template <typename T>
static cudaError_t nra_copy(
    const T* dst, const T* src, size_t count, cudaStream_t stream)
{
    if (!count) return cudaSuccess;
    return cudaMemcpyAsync(const_cast<T*>(dst), src, count * sizeof(T), cudaMemcpyHostToDevice, stream);
}

crv_cuda_status_t crv_cuda_filter_nra_csr_timed(
    const crv_nra_filter_batch_t* batch, uint8_t* h_out_verdicts,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    crv_cuda_status_t status = nra_validate_batch(batch, h_out_verdicts);
    if (status != CRV_CUDA_OK) return status;
    if (!crv_cuda_is_available()) return CRV_CUDA_ERR_NO_DEVICE;
    if (batch->formula_count == 0) return CRV_CUDA_OK;

    const size_t formulas = batch->formula_count, nodes = batch->node_count;
    const size_t polys = batch->poly_count, coeffs = batch->coeff_count;
    const unsigned int threads = 128;
    const unsigned int blocks = (unsigned int)((formulas + threads - 1) / threads);
    cudaStream_t stream = nullptr;
    cudaEvent_t events[4] = {};
    crv_cuda_phase_timings_t timings = {};
    crv_nra_filter_batch_t dev = {};
    const uint8_t* d_out = nullptr;
    dev.formula_count = formulas;
    dev.node_count = nodes;
    dev.poly_count = polys;
    dev.coeff_count = coeffs;
    dev.grid_cells = batch->grid_cells;

    CRV_CUDA_CHECK(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
    if (out_timings) {
        for (auto& event : events) CRV_CUDA_CHECK(cudaEventCreate(&event));
    }
#define CRV_NRA_ALLOC(field, count) CRV_CUDA_CHECK(nra_alloc(dev.field, count))
    CRV_NRA_ALLOC(h_formula_node_offsets, formulas + 1);
    CRV_NRA_ALLOC(h_node_kinds, nodes);
    CRV_NRA_ALLOC(h_node_op_or_val, nodes);
    CRV_NRA_ALLOC(h_node_lhs_or_poly, nodes);
    CRV_NRA_ALLOC(h_node_rhs, nodes);
    CRV_NRA_ALLOC(h_poly_coeff_offsets, polys + 1);
    CRV_NRA_ALLOC(h_poly_coeff_lo, coeffs);
    CRV_NRA_ALLOC(h_poly_coeff_hi, coeffs);
    CRV_NRA_ALLOC(h_cauchy_bounds, formulas);
    CRV_NRA_ALLOC(h_tail_true_flags, formulas);
#undef CRV_NRA_ALLOC
    CRV_CUDA_CHECK(nra_alloc(d_out, formulas));

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(events[0], stream));
#define CRV_NRA_COPY(field, count) CRV_CUDA_CHECK(nra_copy(dev.field, batch->field, count, stream))
    CRV_NRA_COPY(h_formula_node_offsets, formulas + 1);
    CRV_NRA_COPY(h_node_kinds, nodes);
    CRV_NRA_COPY(h_node_op_or_val, nodes);
    CRV_NRA_COPY(h_node_lhs_or_poly, nodes);
    CRV_NRA_COPY(h_node_rhs, nodes);
    CRV_NRA_COPY(h_poly_coeff_offsets, polys + 1);
    CRV_NRA_COPY(h_poly_coeff_lo, coeffs);
    CRV_NRA_COPY(h_poly_coeff_hi, coeffs);
    CRV_NRA_COPY(h_cauchy_bounds, formulas);
    CRV_NRA_COPY(h_tail_true_flags, formulas);
#undef CRV_NRA_COPY
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(events[1], stream));
    k_filter_nra_windows<<<blocks, threads, 0, stream>>>(dev, const_cast<uint8_t*>(d_out));
    CRV_CUDA_CHECK(cudaGetLastError());
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(events[2], stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_out_verdicts, d_out, formulas, cudaMemcpyDeviceToHost, stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(events[3], stream));
    CRV_CUDA_CHECK(cudaStreamSynchronize(stream));
    if (out_timings) {
        CRV_CUDA_CHECK(cudaEventElapsedTime(&timings.h2d_ms, events[0], events[1]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&timings.kernel_ms, events[1], events[2]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&timings.d2h_ms, events[2], events[3]));
        timings.valid = 1;
        *out_timings = timings;
    }

cleanup:
    if (stream && status != CRV_CUDA_OK) (void)cudaStreamSynchronize(stream);
    for (auto event : events) {
        if (event) cudaEventDestroy(event);
    }
    const void* allocated[] = {
        dev.h_formula_node_offsets, dev.h_node_kinds, dev.h_node_op_or_val,
        dev.h_node_lhs_or_poly, dev.h_node_rhs, dev.h_poly_coeff_offsets,
        dev.h_poly_coeff_lo, dev.h_poly_coeff_hi, dev.h_cauchy_bounds, dev.h_tail_true_flags, d_out,
    };
    for (const void* ptr : allocated) {
        if (ptr) cudaFree(const_cast<void*>(ptr));
    }
    if (stream) cudaStreamDestroy(stream);
    (void)cudaGetLastError();
    return status;
}

crv_cuda_status_t crv_cuda_filter_nra_csr(
    const crv_nra_filter_batch_t* batch, uint8_t* h_out_verdicts)
{
    return crv_cuda_filter_nra_csr_timed(batch, h_out_verdicts, nullptr);
}
#else
int crv_cuda_is_available(void) {
    return 0;
}

crv_cuda_status_t crv_cuda_device_name(char* out_buf, size_t buf_cap) {
    (void)out_buf;
    (void)buf_cap;
    return CRV_CUDA_ERR_NO_DEVICE;
}

crv_cuda_status_t crv_cuda_eval_temporal_csr_timed(
    uint64_t, uint64_t, const uint64_t*, const int64_t*, const uint8_t*,
    const uint32_t*, const uint32_t*, const uint32_t*,
    crv_interval_gpu, int, int, uint8_t*,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    return CRV_CUDA_ERR_NO_DEVICE;
}

crv_cuda_status_t crv_cuda_eval_temporal_csr(
    uint64_t, uint64_t, const uint64_t*, const int64_t*, const uint8_t*,
    const uint32_t*, const uint32_t*, const uint32_t*,
    crv_interval_gpu, int, int, uint8_t*)
{
    return CRV_CUDA_ERR_NO_DEVICE;
}

crv_cuda_status_t crv_cuda_eval_helly_csr_timed(
    uint64_t, uint64_t, uint64_t, uint64_t, const uint32_t*,
    const crv_helly_monoid_gpu*, const crv_excluded_entry_gpu*,
    const crv_helly_query_gpu*, uint8_t*, uint8_t*,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    return CRV_CUDA_ERR_NO_DEVICE;
}

crv_cuda_status_t crv_cuda_eval_helly_csr(
    uint64_t, uint64_t, uint64_t, uint64_t, const uint32_t*,
    const crv_helly_monoid_gpu*, const crv_excluded_entry_gpu*,
    const crv_helly_query_gpu*, uint8_t*, uint8_t*)
{
    return CRV_CUDA_ERR_NO_DEVICE;
}


crv_cuda_status_t crv_cuda_filter_nra_csr_timed(
    const crv_nra_filter_batch_t*, uint8_t*, crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    return CRV_CUDA_ERR_NO_DEVICE;
}

crv_cuda_status_t crv_cuda_filter_nra_csr(const crv_nra_filter_batch_t*, uint8_t*) {
    return CRV_CUDA_ERR_NO_DEVICE;
}
#endif
