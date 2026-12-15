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

CRV_HD uint32_t crv_mp_bsearch_rank_hd(
    const crv_i128_gpu* a_slice,
    uint32_t a_len,
    crv_i128_gpu b_ts,
    crv_interval_gpu iv,
    int kind)
{
    uint32_t l = 0U, r = a_len;
    while (l < r) {
        uint32_t mid = l + (r - l) / 2U;
        if (crv_mp_pred(kind, a_slice[mid], b_ts, iv)) {
            l = mid + 1U;
        } else {
            r = mid;
        }
    }
    return l;
}

CRV_HD uint32_t crv_mp_bsearch_rank_soa_hd(
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    uint32_t a_base,
    uint32_t a_len,
    crv_i128_gpu b_ts,
    crv_interval_gpu iv,
    int kind)
{
    uint32_t l = 0U, r = a_len;
    while (l < r) {
        uint32_t mid = l + (r - l) / 2U;
        if (crv_mp_pred(kind, crv_load_ts(ts_lo, ts_hi, a_base + mid), b_ts, iv)) {
            l = mid + 1U;
        } else {
            r = mid;
        }
    }
    return l;
}

CRV_HD int crv_mp_tile_locate_hd(
    uint64_t tile_id,
    uint64_t num_segments,
    const uint64_t* tile_seg_off,
    uint32_t* out_seg_id,
    uint64_t* out_local_tile)
{
    if (!tile_seg_off || !out_seg_id || !out_local_tile || num_segments == 0ULL) {
        return 0;
    }
    uint64_t total_tiles = tile_seg_off[num_segments];
    if (tile_id >= total_tiles) {
        return 0;
    }
    uint64_t lo = 0ULL;
    uint64_t hi = num_segments + 1ULL;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2ULL;
        if (tile_seg_off[mid] <= tile_id) {
            lo = mid + 1ULL;
        } else {
            hi = mid;
        }
    }
    if (lo == 0ULL) {
        return 0;
    }
    uint64_t seg = lo - 1ULL;
    if (seg >= num_segments || tile_id < tile_seg_off[seg] || tile_id >= tile_seg_off[seg + 1ULL]) {
        return 0;
    }
    *out_seg_id = (uint32_t)seg;
    *out_local_tile = tile_id - tile_seg_off[seg];
    return 1;
}

/* Kernel 1C (B3): 1D fused multi-tenant CSR MergePath locating `(seg_id, local_tile)` via `upper_bound - 1`. */
CRV_GLOBAL void k_bounds_merge_path_csr_fused(
    uint64_t num_segments,
    uint64_t tile_size,
    const uint64_t* tile_seg_off,
    const uint32_t* seg_offsets,
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    crv_interval_gpu iv,
    int kind,
    int is_until,
    uint32_t* out_bounds)
{
#ifdef __CUDACC__
    __shared__ uint32_t sh_s_start;
    __shared__ uint32_t sh_m;
    __shared__ uint32_t sh_a0;
    __shared__ uint32_t sh_b0;
    __shared__ uint32_t sh_a1;
    __shared__ uint32_t sh_b1;
    __shared__ uint64_t sh_d0;
    __shared__ crv_i128_gpu sh_a[256];

    uint64_t total_tiles = tile_seg_off[num_segments];
    for (uint64_t tile_id = (uint64_t)blockIdx.x; tile_id < total_tiles; tile_id += (uint64_t)gridDim.x) {
        if (threadIdx.x == 0U) {
            uint32_t seg_id = 0U;
            uint64_t local_tile = 0ULL;
            if (crv_mp_tile_locate_hd(tile_id, num_segments, tile_seg_off, &seg_id, &local_tile)) {
                uint32_t s_start = seg_offsets[seg_id];
                uint32_t s_end = seg_offsets[seg_id + 1U];
                uint32_t m = s_end - s_start;
                uint64_t total_diag = 2ULL * (uint64_t)m;
                uint64_t d0 = local_tile * tile_size;
                uint64_t d1 = d0 + tile_size;
                if (d1 > total_diag) d1 = total_diag;
                sh_s_start = s_start;
                sh_m = m;
                sh_d0 = d0;
                if (m > 0U && d0 < total_diag) {
                    crv_diag_cut(d0, s_start, m, ts_lo, ts_hi, iv, kind, &sh_a0, &sh_b0);
                    if (blockDim.x == 1U) {
                        crv_diag_cut(d1, s_start, m, ts_lo, ts_hi, iv, kind, &sh_a1, &sh_b1);
                    }
                } else {
                    sh_a0 = 0U; sh_b0 = 0U; sh_a1 = 0U; sh_b1 = 0U;
                }
            } else {
                sh_s_start = 0U; sh_m = 0U; sh_d0 = 0ULL;
                sh_a0 = 0U; sh_b0 = 0U; sh_a1 = 0U; sh_b1 = 0U;
            }
        }
        __syncthreads();

        uint32_t m = sh_m;
        uint32_t s_start = sh_s_start;
        uint64_t total_diag = 2ULL * (uint64_t)m;
        if (m == 0U || sh_d0 >= total_diag) {
            __syncthreads();
            continue;
        }

        if (blockDim.x > 1U && threadIdx.x == 1U) {
            uint64_t d1 = sh_d0 + tile_size;
            if (d1 > total_diag) d1 = total_diag;
            crv_diag_cut(d1, s_start, m, ts_lo, ts_hi, iv, kind, &sh_a1, &sh_b1);
        }
        __syncthreads();

        uint32_t a0 = sh_a0;
        uint32_t b0 = sh_b0;
        uint32_t a1 = sh_a1;
        uint32_t b1 = sh_b1;
        uint32_t len_a = (a1 >= a0) ? (a1 - a0) : 0U;
        uint32_t len_b = (b1 >= b0) ? (b1 - b0) : 0U;

        for (uint32_t i = threadIdx.x; i < len_a; i += blockDim.x) {
            sh_a[i] = crv_load_ts(ts_lo, ts_hi, s_start + a0 + i);
        }
        __syncthreads();

        for (uint32_t j = threadIdx.x; j < len_b; j += blockDim.x) {
            uint32_t b = b0 + j;
            crv_i128_gpu b_ts = crv_load_ts(ts_lo, ts_hi, s_start + b);
            uint32_t k = crv_mp_bsearch_rank_hd(sh_a, len_a, b_ts, iv, kind);
            uint32_t a = a0 + k;
            uint32_t clamped = is_until ? (a > b ? a : b) : (a <= b ? a : b + 1U);
            out_bounds[s_start + b] = s_start + clamped;
        }
        __syncthreads();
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

CRV_HD int crv_helly_event_locate_hd(
    uint64_t event_idx,
    uint64_t num_segments,
    const uint32_t* seg_offsets,
    uint32_t* out_seg_id,
    uint32_t* out_local_idx,
    uint32_t* out_seg_len)
{
    if (!seg_offsets || !out_seg_id || !out_local_idx || !out_seg_len || num_segments == 0ULL) {
        return 0;
    }
    uint64_t total_events = (uint64_t)seg_offsets[num_segments];
    if (event_idx >= total_events) {
        return 0;
    }
    uint64_t lo = 0ULL;
    uint64_t hi = num_segments + 1ULL;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2ULL;
        if ((uint64_t)seg_offsets[mid] <= event_idx) {
            lo = mid + 1ULL;
        } else {
            hi = mid;
        }
    }
    if (lo == 0ULL) {
        return 0;
    }
    uint64_t seg = lo - 1ULL;
    if (seg >= num_segments) {
        return 0;
    }
    uint32_t s_start = seg_offsets[seg];
    uint32_t s_end = seg_offsets[seg + 1ULL];
    if (s_end < s_start || event_idx < (uint64_t)s_start || event_idx >= (uint64_t)s_end) {
        return 0;
    }
    *out_seg_id = (uint32_t)seg;
    *out_local_idx = (uint32_t)(event_idx - (uint64_t)s_start);
    *out_seg_len = s_end - s_start;
    return 1;
}

CRV_HD int crv_helly_level_locate_hd(
    uint64_t tid,
    uint64_t num_long_segs,
    const uint64_t* level_off,
    const uint32_t* long_segs,
    uint32_t level_start,
    uint32_t* out_seg_id,
    uint32_t* out_node_idx)
{
    if (!level_off || !out_seg_id || !out_node_idx || num_long_segs == 0ULL) {
        return 0;
    }
    uint64_t total_nodes = level_off[num_long_segs];
    if (tid >= total_nodes) {
        return 0;
    }
    uint64_t lo = 0ULL;
    uint64_t hi = num_long_segs + 1ULL;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2ULL;
        if (level_off[mid] <= tid) {
            lo = mid + 1ULL;
        } else {
            hi = mid;
        }
    }
    if (lo == 0ULL) {
        return 0;
    }
    uint64_t idx = lo - 1ULL;
    if (idx >= num_long_segs || tid < level_off[idx] || tid >= level_off[idx + 1ULL]) {
        return 0;
    }
    uint64_t local_off = tid - level_off[idx];
    uint64_t node_idx = (uint64_t)level_start + local_off;
    if (node_idx > (uint64_t)UINT32_MAX) {
        return 0;
    }
    *out_seg_id = long_segs ? long_segs[idx] : (uint32_t)idx;
    *out_node_idx = (uint32_t)node_idx;
    return 1;
}

/* B1: Single-launch shared-memory bottom-up tree builder for short segments (1 <= L_s <= 256). */
CRV_GLOBAL void k_helly_build_short_segs(
    uint64_t num_short_segs,
    const uint32_t* short_segs,
    const uint32_t* seg_offsets,
    const crv_helly_monoid_gpu* event_monoids,
    crv_helly_monoid_gpu* tree_nodes)
{
#ifdef __CUDACC__
    __shared__ crv_helly_monoid_gpu smem[512];
    uint32_t tid = (uint32_t)threadIdx.x;
    for (uint64_t si = (uint64_t)blockIdx.x; si < num_short_segs; si += (uint64_t)gridDim.x) {
        uint32_t seg_id = short_segs[si];
        uint32_t seg_start = seg_offsets[seg_id];
        uint32_t seg_end = seg_offsets[seg_id + 1U];
        uint32_t len = seg_end - seg_start;
        if (len == 0U || len > 256U) {
            continue;
        }
        uint64_t tree_base = 2ULL * (uint64_t)seg_start;
        if (tid < len) {
            crv_helly_monoid_gpu m = event_monoids[seg_start + tid];
            smem[len + tid] = m;
            tree_nodes[tree_base + (uint64_t)len + (uint64_t)tid] = m;
        }
        if (tid == 0U) {
            tree_nodes[tree_base] = crv_helly_identity();
        }
        __syncthreads();

        for (uint32_t level_start = 128U; level_start >= 1U; level_start >>= 1U) {
            uint32_t idx = level_start + tid;
            if (tid < level_start && idx < len) {
                smem[idx] = crv_helly_combine(smem[2U * idx], smem[2U * idx + 1U]);
            }
            __syncthreads();
        }

        if (tid >= 1U && tid < len) {
            tree_nodes[tree_base + (uint64_t)tid] = smem[tid];
        }
        __syncthreads();
    }
#endif
}

/* B1: Scatter leaves `[base + L_s .. base + 2*L_s)` for long segments (`L_s > 256`). */
CRV_GLOBAL void k_helly_scatter_leaves(
    uint64_t num_events,
    uint64_t num_segments,
    const uint32_t* seg_offsets,
    const crv_helly_monoid_gpu* event_monoids,
    crv_helly_monoid_gpu* tree_nodes)
{
#ifdef __CUDACC__
    uint64_t ev = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (ev >= num_events) return;
    uint32_t seg_id = 0U;
    uint32_t local_idx = 0U;
    uint32_t seg_len = 0U;
    if (!crv_helly_event_locate_hd(ev, num_segments, seg_offsets, &seg_id, &local_idx, &seg_len)) {
        return;
    }
    if (seg_len <= 256U) return;
    uint64_t tree_base = 2ULL * (uint64_t)seg_offsets[seg_id];
    if (local_idx == 0U) {
        tree_nodes[tree_base] = crv_helly_identity();
    }
    tree_nodes[tree_base + (uint64_t)seg_len + (uint64_t)local_idx] = event_monoids[ev];
#endif
}

/* B1: Level-by-level 1D CSR tree node combine for long segments (`L_s > 256`). */
CRV_GLOBAL void k_helly_build_tree_level(
    uint64_t total_nodes_in_level,
    uint64_t num_long_segs,
    const uint64_t* level_off,
    const uint32_t* long_segs,
    const uint32_t* seg_offsets,
    uint32_t level_start,
    crv_helly_monoid_gpu* tree_nodes)
{
#ifdef __CUDACC__
    uint64_t tid = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    if (tid >= total_nodes_in_level) return;
    uint32_t seg_id = 0U;
    uint32_t node_idx = 0U;
    if (!crv_helly_level_locate_hd(tid, num_long_segs, level_off, long_segs, level_start, &seg_id, &node_idx)) {
        return;
    }
    uint64_t tree_base = 2ULL * (uint64_t)seg_offsets[seg_id];
    uint64_t c0 = tree_base + 2ULL * (uint64_t)node_idx;
    tree_nodes[tree_base + (uint64_t)node_idx] = crv_helly_combine(tree_nodes[c0], tree_nodes[c0 + 1ULL]);
#endif
}

CRV_GLOBAL void k_eval_helly_queries(
    uint64_t num_queries,
    uint64_t num_segments,
    uint64_t num_excl,
    const uint32_t* seg_offsets,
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
    uint64_t tree_base = 2ULL * (uint64_t)seg_offsets[q.seg_id];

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

/* Host-callable C++17 index mapping and workspace high-water-mark planning helpers. */
int crv_helly_event_locate(
    uint64_t event_idx,
    uint64_t num_segments,
    const uint32_t* seg_offsets,
    uint32_t* out_seg_id,
    uint32_t* out_local_idx,
    uint32_t* out_seg_len)
{
    return crv_helly_event_locate_hd(
        event_idx, num_segments, seg_offsets, out_seg_id, out_local_idx, out_seg_len);
}

uint64_t crv_helly_build_level_offsets(
    uint64_t num_long_segs,
    const uint32_t* long_segs,
    const uint32_t* seg_offsets,
    uint32_t level_start,
    uint64_t* out_level_off)
{
    if (!out_level_off) return 0ULL;
    out_level_off[0] = 0ULL;
    if (num_long_segs == 0ULL || !seg_offsets || level_start == 0U) {
        return 0ULL;
    }
    uint64_t level_end = 2ULL * (uint64_t)level_start;
    uint64_t acc = 0ULL;
    for (uint64_t j = 0ULL; j < num_long_segs; ++j) {
        uint32_t seg_id = long_segs ? long_segs[j] : (uint32_t)j;
        uint32_t s0 = seg_offsets[seg_id];
        uint32_t s1 = seg_offsets[seg_id + 1U];
        uint32_t len = (s1 >= s0) ? (s1 - s0) : 0U;
        uint64_t hi = ((uint64_t)len < level_end) ? (uint64_t)len : level_end;
        uint64_t cnt = (hi > (uint64_t)level_start) ? (hi - (uint64_t)level_start) : 0ULL;
        acc += cnt;
        out_level_off[j + 1ULL] = acc;
    }
    return acc;
}

int crv_helly_level_locate(
    uint64_t tid,
    uint64_t num_long_segs,
    const uint64_t* level_off,
    const uint32_t* long_segs,
    uint32_t level_start,
    uint32_t* out_seg_id,
    uint32_t* out_node_idx)
{
    return crv_helly_level_locate_hd(
        tid, num_long_segs, level_off, long_segs, level_start, out_seg_id, out_node_idx);
}

uint64_t crv_mp_build_tile_offsets(
    uint64_t num_segments,
    const uint32_t* seg_offsets,
    uint64_t tile_size,
    uint64_t* out_tile_seg_off)
{
    if (!out_tile_seg_off) return 0ULL;
    out_tile_seg_off[0] = 0ULL;
    if (num_segments == 0ULL || !seg_offsets || tile_size == 0ULL) {
        return 0ULL;
    }
    uint64_t acc = 0ULL;
    for (uint64_t s = 0ULL; s < num_segments; ++s) {
        uint32_t s0 = seg_offsets[s];
        uint32_t s1 = seg_offsets[s + 1U];
        uint32_t m = (s1 >= s0) ? (s1 - s0) : 0U;
        uint64_t two_m = 2ULL * (uint64_t)m;
        uint64_t tiles = (m == 0U) ? 0ULL : ((two_m - 1ULL) / tile_size + 1ULL);
        acc += tiles;
        out_tile_seg_off[s + 1ULL] = acc;
    }
    return acc;
}

int crv_mp_tile_locate(
    uint64_t tile_id,
    uint64_t num_segments,
    const uint64_t* tile_seg_off,
    uint32_t* out_seg_id,
    uint64_t* out_local_tile)
{
    return crv_mp_tile_locate_hd(tile_id, num_segments, tile_seg_off, out_seg_id, out_local_tile);
}

int crv_mp_eval_tile_host(
    uint32_t s_start,
    uint32_t m,
    uint64_t tile_id,
    uint64_t tile_size,
    const uint64_t* ts_lo,
    const int64_t* ts_hi,
    crv_interval_gpu iv,
    int kind,
    int is_until,
    uint32_t* out_bounds)
{
    if (m == 0U) return 1;
    if (!ts_lo || !ts_hi || !out_bounds || tile_size == 0ULL) return 0;
    uint64_t total_diag = 2ULL * (uint64_t)m;
    uint64_t d0 = tile_id * tile_size;
    if (d0 >= total_diag) return 0;
    uint64_t d1 = d0 + tile_size;
    if (d1 > total_diag) d1 = total_diag;
    uint32_t a0 = 0U, b0 = 0U, a1 = 0U, b1 = 0U;
    crv_diag_cut(d0, s_start, m, ts_lo, ts_hi, iv, kind, &a0, &b0);
    crv_diag_cut(d1, s_start, m, ts_lo, ts_hi, iv, kind, &a1, &b1);
    uint32_t len_a = (a1 >= a0) ? (a1 - a0) : 0U;
    for (uint32_t b = b0; b < b1; ++b) {
        crv_i128_gpu b_ts = crv_load_ts(ts_lo, ts_hi, s_start + b);
        uint32_t k = crv_mp_bsearch_rank_soa_hd(ts_lo, ts_hi, s_start + a0, len_a, b_ts, iv, kind);
        uint32_t a = a0 + k;
        uint32_t clamped = is_until ? (a > b ? a : b) : (a <= b ? a : b + 1U);
        out_bounds[s_start + b] = s_start + clamped;
    }
    return 1;
}

int crv_ws_next_capacity(size_t cur_cap, size_t needed_bytes, size_t* out_cap) {
    if (!out_cap) return 0;
    if (needed_bytes == 0U) {
        *out_cap = cur_cap;
        return 1;
    }
    if (needed_bytes > SIZE_MAX - 4095U) {
        return 0;
    }
    size_t aligned = (needed_bytes + 4095U) & ~(size_t)4095U;
    if (aligned <= cur_cap) {
        *out_cap = cur_cap;
        return 1;
    }
    size_t doubled = (cur_cap > SIZE_MAX / 2U) ? SIZE_MAX : (cur_cap * 2U);
    if (doubled > SIZE_MAX - 4095U) {
        doubled = SIZE_MAX & ~(size_t)4095U;
    } else {
        doubled = (doubled + 4095U) & ~(size_t)4095U;
    }
    *out_cap = (doubled > aligned) ? doubled : aligned;
    return 1;
}

size_t crv_ws_select_shrink_victim(
    size_t num_slots,
    const size_t* slot_caps,
    size_t soft_cap_bytes,
    size_t* out_total_bytes)
{
    size_t total = 0U;
    size_t max_cap = 0U;
    size_t victim = SIZE_MAX;
    if (slot_caps) {
        for (size_t i = 0U; i < num_slots; ++i) {
            size_t c = slot_caps[i];
            if (total > SIZE_MAX - c) {
                total = SIZE_MAX;
            } else {
                total += c;
            }
            if (c > max_cap) {
                max_cap = c;
                victim = i;
            }
        }
    }
    if (out_total_bytes) {
        *out_total_bytes = total;
    }
    if (total <= soft_cap_bytes || max_cap == 0U) {
        return SIZE_MAX;
    }
    return victim;
}

#ifdef __CUDACC__
#define CRV_CUDA_CHECK(expr) do { if ((expr) != cudaSuccess) { status = CRV_CUDA_ERR_RUNTIME; goto cleanup; } } while (0)

enum {
    CRV_WS_SLOT_H2D = 0,
    CRV_WS_SLOT_D2H = 1,
    CRV_WS_SLOT_SCRATCH = 2,
    CRV_WS_NUM_SLOTS = 3
};

struct crv_ws_dev_slot {
    void* ptr;
    size_t cap;
};

struct crv_cuda_workspace {
    cudaStream_t stream;
    cudaEvent_t events[4];
    crv_ws_dev_slot dev_slots[CRV_WS_NUM_SLOTS];
    void* pinned_ptr;
    size_t pinned_cap;
};

static inline bool crv_checked_add_size(size_t a, size_t b, size_t* out) {
    if (a > SIZE_MAX - b) return false;
    *out = a + b;
    return true;
}

static inline bool crv_checked_mul_size(size_t a, size_t b, size_t* out) {
    if (a != 0U && b > SIZE_MAX / a) return false;
    *out = a * b;
    return true;
}

static inline bool crv_pack_reserve(size_t* cursor, size_t count, size_t elem_size, size_t* out_off) {
    size_t aligned = 0U;
    if (!crv_checked_add_size(*cursor, 255U, &aligned)) return false;
    aligned &= ~(size_t)255U;
    *out_off = aligned;
    size_t bytes = 0U;
    if (!crv_checked_mul_size(count, elem_size, &bytes)) return false;
    if (!crv_checked_add_size(aligned, bytes, cursor)) return false;
    return true;
}

static inline uint32_t crv_floor_log2_u32(uint32_t v) {
    uint32_t r = 0U;
    while (v > 1U) {
        v >>= 1U;
        ++r;
    }
    return r;
}

static crv_cuda_status_t crv_ws_ensure_dev_slot(
    crv_cuda_workspace_t* ws,
    int slot_idx,
    size_t needed_bytes,
    void** out_ptr)
{
    if (needed_bytes == 0U) {
        *out_ptr = nullptr;
        return CRV_CUDA_OK;
    }
    crv_ws_dev_slot* slot = &ws->dev_slots[slot_idx];
    if (needed_bytes > SIZE_MAX - 4095U) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    size_t aligned = (needed_bytes + 4095U) & ~(size_t)4095U;
    if (aligned <= slot->cap && slot->ptr != nullptr) {
        *out_ptr = slot->ptr;
        return CRV_CUDA_OK;
    }
    size_t next_cap = 0U;
    if (!crv_ws_next_capacity(slot->cap, needed_bytes, &next_cap)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (slot->ptr) {
        (void)cudaFree(slot->ptr);
        slot->ptr = nullptr;
        slot->cap = 0U;
    }
    void* new_ptr = nullptr;
    cudaError_t err = cudaMalloc(&new_ptr, next_cap);
    if (err != cudaSuccess && next_cap > aligned) {
        (void)cudaGetLastError();
        next_cap = aligned;
        err = cudaMalloc(&new_ptr, next_cap);
    }
    if (err != cudaSuccess || !new_ptr) {
        (void)cudaGetLastError();
        *out_ptr = nullptr;
        return CRV_CUDA_ERR_RUNTIME;
    }
    slot->ptr = new_ptr;
    slot->cap = next_cap;
    *out_ptr = new_ptr;
    return CRV_CUDA_OK;
}

static crv_cuda_status_t crv_ws_ensure_pinned(
    crv_cuda_workspace_t* ws,
    size_t needed_bytes,
    void** out_ptr)
{
    if (needed_bytes == 0U) {
        *out_ptr = nullptr;
        return CRV_CUDA_OK;
    }
    if (needed_bytes > SIZE_MAX - 4095U) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    size_t aligned = (needed_bytes + 4095U) & ~(size_t)4095U;
    if (aligned <= ws->pinned_cap && ws->pinned_ptr != nullptr) {
        *out_ptr = ws->pinned_ptr;
        return CRV_CUDA_OK;
    }
    size_t next_cap = 0U;
    if (!crv_ws_next_capacity(ws->pinned_cap, needed_bytes, &next_cap)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (ws->pinned_ptr) {
        (void)cudaFreeHost(ws->pinned_ptr);
        ws->pinned_ptr = nullptr;
        ws->pinned_cap = 0U;
    }
    void* new_ptr = nullptr;
    cudaError_t err = cudaHostAlloc(&new_ptr, next_cap, cudaHostAllocDefault);
    if (err != cudaSuccess && next_cap > aligned) {
        (void)cudaGetLastError();
        next_cap = aligned;
        err = cudaHostAlloc(&new_ptr, next_cap, cudaHostAllocDefault);
    }
    if (err != cudaSuccess || !new_ptr) {
        (void)cudaGetLastError();
        *out_ptr = nullptr;
        return CRV_CUDA_ERR_RUNTIME;
    }
    ws->pinned_ptr = new_ptr;
    ws->pinned_cap = next_cap;
    *out_ptr = new_ptr;
    return CRV_CUDA_OK;
}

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

crv_cuda_status_t crv_cuda_workspace_create(crv_cuda_workspace_t** out_ws) {
    if (!out_ws) return CRV_CUDA_ERR_INVALID_ARG;
    *out_ws = nullptr;
    if (!crv_cuda_is_available()) return CRV_CUDA_ERR_NO_DEVICE;
    crv_cuda_workspace_t* ws = (crv_cuda_workspace_t*)calloc(1, sizeof(crv_cuda_workspace_t));
    if (!ws) return CRV_CUDA_ERR_RUNTIME;
    if (cudaStreamCreateWithFlags(&ws->stream, cudaStreamNonBlocking) != cudaSuccess) {
        (void)cudaGetLastError();
        crv_cuda_workspace_destroy(ws);
        return CRV_CUDA_ERR_RUNTIME;
    }
    for (int i = 0; i < 4; ++i) {
        if (cudaEventCreate(&ws->events[i]) != cudaSuccess) {
            (void)cudaGetLastError();
            crv_cuda_workspace_destroy(ws);
            return CRV_CUDA_ERR_RUNTIME;
        }
    }
    *out_ws = ws;
    return CRV_CUDA_OK;
}

void crv_cuda_workspace_destroy(crv_cuda_workspace_t* ws) {
    if (!ws) return;
    if (ws->stream) {
        (void)cudaStreamSynchronize(ws->stream);
    }
    for (int i = 0; i < CRV_WS_NUM_SLOTS; ++i) {
        if (ws->dev_slots[i].ptr) {
            (void)cudaFree(ws->dev_slots[i].ptr);
            ws->dev_slots[i].ptr = nullptr;
            ws->dev_slots[i].cap = 0U;
        }
    }
    if (ws->pinned_ptr) {
        (void)cudaFreeHost(ws->pinned_ptr);
        ws->pinned_ptr = nullptr;
        ws->pinned_cap = 0U;
    }
    for (int i = 0; i < 4; ++i) {
        if (ws->events[i]) {
            (void)cudaEventDestroy(ws->events[i]);
            ws->events[i] = nullptr;
        }
    }
    if (ws->stream) {
        (void)cudaStreamDestroy(ws->stream);
        ws->stream = nullptr;
    }
    (void)cudaGetLastError();
    free(ws);
}

crv_cuda_status_t crv_cuda_workspace_shrink_to_fit(
    crv_cuda_workspace_t* ws,
    size_t soft_cap_bytes)
{
    if (!ws) return CRV_CUDA_ERR_INVALID_ARG;
    size_t caps[CRV_WS_NUM_SLOTS + 1];
    for (int i = 0; i < CRV_WS_NUM_SLOTS; ++i) {
        caps[i] = ws->dev_slots[i].cap;
    }
    caps[CRV_WS_NUM_SLOTS] = ws->pinned_cap;
    size_t victim = crv_ws_select_shrink_victim(CRV_WS_NUM_SLOTS + 1, caps, soft_cap_bytes, nullptr);
    if (victim == SIZE_MAX) {
        return CRV_CUDA_OK;
    }
    if (ws->stream) {
        (void)cudaStreamSynchronize(ws->stream);
    }
    while (victim != SIZE_MAX) {
        if (victim < (size_t)CRV_WS_NUM_SLOTS) {
            if (ws->dev_slots[victim].ptr) {
                (void)cudaFree(ws->dev_slots[victim].ptr);
                ws->dev_slots[victim].ptr = nullptr;
            }
            ws->dev_slots[victim].cap = 0U;
        } else {
            if (ws->pinned_ptr) {
                (void)cudaFreeHost(ws->pinned_ptr);
                ws->pinned_ptr = nullptr;
            }
            ws->pinned_cap = 0U;
        }
        caps[victim] = 0U;
        victim = crv_ws_select_shrink_victim(CRV_WS_NUM_SLOTS + 1, caps, soft_cap_bytes, nullptr);
    }
    (void)cudaGetLastError();
    return CRV_CUDA_OK;
}

static crv_cuda_status_t crv_validate_temporal_args(
    uint64_t n, uint64_t num_segments,
    const uint64_t* h_ts_lo, const int64_t* h_ts_hi, const uint8_t* h_flags,
    const uint32_t* h_seg_offsets, const uint32_t* h_seg_ids, const uint32_t* h_orig_indices,
    const uint8_t* h_out_verdicts, int check_monotone)
{
    if (!h_ts_lo || !h_ts_hi || !h_flags || !h_seg_offsets || !h_seg_ids || !h_orig_indices || !h_out_verdicts) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (num_segments == 0 || num_segments > (uint64_t)UINT32_MAX || n > (uint64_t)UINT32_MAX) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (h_seg_offsets[0] != 0 || (uint64_t)h_seg_offsets[num_segments] != n) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (check_monotone) {
        for (uint64_t s = 0; s < num_segments; ++s) {
            if (h_seg_offsets[s] > h_seg_offsets[s + 1]) {
                return CRV_CUDA_ERR_INVALID_ARG;
            }
        }
    }
    return CRV_CUDA_OK;
}

crv_cuda_status_t crv_cuda_eval_temporal_csr_ws(
    crv_cuda_workspace_t* ws,
    uint64_t n, uint64_t num_segments,
    const uint64_t* h_ts_lo, const int64_t* h_ts_hi, const uint8_t* h_flags,
    const uint32_t* h_seg_offsets, const uint32_t* h_seg_ids, const uint32_t* h_orig_indices,
    crv_interval_gpu interval, int is_until, int use_merge_path, uint8_t* h_out_verdicts,
    int prevalidated, crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    if (!ws) return CRV_CUDA_ERR_INVALID_ARG;
    if (n == 0) return CRV_CUDA_OK;
    crv_cuda_status_t status = crv_validate_temporal_args(
        n, num_segments, h_ts_lo, h_ts_hi, h_flags, h_seg_offsets, h_seg_ids,
        h_orig_indices, h_out_verdicts, !prevalidated);
    if (status != CRV_CUDA_OK) return status;

    const uint64_t bdim = 256ULL;
    const uint64_t grid = (n + bdim - 1ULL) / bdim;

    size_t h2d_bytes = 0U, d2h_bytes = 0U, scratch_bytes = 0U;
    size_t off_lo = 0U, off_hi = 0U, off_flags = 0U, off_seg_off = 0U;
    size_t off_seg_ids = 0U, off_orig = 0U, off_tile_seg_off = 0U;
    size_t off_out = 0U;
    size_t off_b_lo = 0U, off_b_stop = 0U, off_bad = 0U, off_good = 0U, off_spine = 0U;

    if (!crv_pack_reserve(&h2d_bytes, (size_t)n, sizeof(uint64_t), &off_lo) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)n, sizeof(int64_t), &off_hi) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)n, sizeof(uint8_t), &off_flags) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)(num_segments + 1ULL), sizeof(uint32_t), &off_seg_off) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)n, sizeof(uint32_t), &off_seg_ids) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)n, sizeof(uint32_t), &off_orig)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (use_merge_path) {
        if (!crv_pack_reserve(&h2d_bytes, (size_t)(num_segments + 1ULL), sizeof(uint64_t), &off_tile_seg_off)) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
    }
    if (!crv_pack_reserve(&d2h_bytes, (size_t)n, sizeof(uint8_t), &off_out)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (!crv_pack_reserve(&scratch_bytes, (size_t)n, sizeof(uint32_t), &off_b_lo) ||
        !crv_pack_reserve(&scratch_bytes, (size_t)n, sizeof(uint32_t), &off_b_stop) ||
        !crv_pack_reserve(&scratch_bytes, (size_t)n, sizeof(uint32_t), &off_bad) ||
        !crv_pack_reserve(&scratch_bytes, (size_t)n, sizeof(uint32_t), &off_good) ||
        !crv_pack_reserve(&scratch_bytes, (size_t)grid, sizeof(crv_spine_entry), &off_spine)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }

    size_t pinned_needed = (h2d_bytes > d2h_bytes) ? h2d_bytes : d2h_bytes;
    void *h_pinned_raw = nullptr, *d_h2d_raw = nullptr, *d_d2h_raw = nullptr, *d_scratch_raw = nullptr;
    status = crv_ws_ensure_pinned(ws, pinned_needed, &h_pinned_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_H2D, h2d_bytes, &d_h2d_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_D2H, d2h_bytes, &d_d2h_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_SCRATCH, scratch_bytes, &d_scratch_raw);
    if (status != CRV_CUDA_OK) return status;

    uint8_t* h_pinned = (uint8_t*)h_pinned_raw;
    uint8_t* d_h2d = (uint8_t*)d_h2d_raw;
    uint8_t* d_d2h = (uint8_t*)d_d2h_raw;
    uint8_t* d_scratch = (uint8_t*)d_scratch_raw;

    memcpy(h_pinned + off_lo, h_ts_lo, (size_t)n * sizeof(uint64_t));
    memcpy(h_pinned + off_hi, h_ts_hi, (size_t)n * sizeof(int64_t));
    memcpy(h_pinned + off_flags, h_flags, (size_t)n * sizeof(uint8_t));
    memcpy(h_pinned + off_seg_off, h_seg_offsets, (size_t)(num_segments + 1ULL) * sizeof(uint32_t));
    memcpy(h_pinned + off_seg_ids, h_seg_ids, (size_t)n * sizeof(uint32_t));
    memcpy(h_pinned + off_orig, h_orig_indices, (size_t)n * sizeof(uint32_t));

    uint64_t total_tiles = 0ULL;
    if (use_merge_path) {
        for (uint64_t s = 0ULL; s < num_segments; ++s) {
            if (h_seg_offsets[s] > h_seg_offsets[s + 1ULL]) {
                return CRV_CUDA_ERR_INVALID_ARG;
            }
        }
        total_tiles = crv_mp_build_tile_offsets(
            num_segments, h_seg_offsets, bdim, (uint64_t*)(h_pinned + off_tile_seg_off));
    }

    uint64_t* d_lo = (uint64_t*)(d_h2d + off_lo);
    int64_t* d_hi = (int64_t*)(d_h2d + off_hi);
    uint8_t* d_flags = (uint8_t*)(d_h2d + off_flags);
    uint32_t* d_seg_off = (uint32_t*)(d_h2d + off_seg_off);
    uint32_t* d_seg_ids = (uint32_t*)(d_h2d + off_seg_ids);
    uint32_t* d_orig = (uint32_t*)(d_h2d + off_orig);
    uint64_t* d_tile_seg_off = use_merge_path ? (uint64_t*)(d_h2d + off_tile_seg_off) : nullptr;
    uint8_t* d_out = (uint8_t*)(d_d2h + off_out);
    uint32_t* d_b_lo = (uint32_t*)(d_scratch + off_b_lo);
    uint32_t* d_b_stop = (uint32_t*)(d_scratch + off_b_stop);
    uint32_t* d_bad = (uint32_t*)(d_scratch + off_bad);
    uint32_t* d_good = (uint32_t*)(d_scratch + off_good);
    crv_spine_entry* d_spine = (crv_spine_entry*)(d_scratch + off_spine);

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[0], ws->stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_h2d, h_pinned, h2d_bytes, cudaMemcpyHostToDevice, ws->stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[1], ws->stream));

    if (!use_merge_path) {
        if (is_until) {
            k_until_bounds_bsearch_csr<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(
                n, d_lo, d_hi, d_seg_off, d_seg_ids, interval, d_b_lo, d_b_stop);
        } else {
            k_since_bounds_bsearch_csr<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(
                n, d_lo, d_hi, d_seg_off, d_seg_ids, interval, d_b_lo, d_b_stop);
        }
        CRV_CUDA_CHECK(cudaGetLastError());
    } else if (total_tiles > 0ULL) {
        uint64_t grid_tiles = (total_tiles < 2147483647ULL) ? total_tiles : 2147483647ULL;
        int k_lo = is_until ? CRV_MP_UNTIL_LO : CRV_MP_SINCE_LO;
        int k_stop = is_until ? CRV_MP_UNTIL_STOP : CRV_MP_SINCE_STOP;
        k_bounds_merge_path_csr_fused<<<(unsigned)grid_tiles, (unsigned)bdim, 0, ws->stream>>>(
            num_segments, bdim, d_tile_seg_off, d_seg_off, d_lo, d_hi, interval, k_lo, is_until, d_b_lo);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_bounds_merge_path_csr_fused<<<(unsigned)grid_tiles, (unsigned)bdim, 0, ws->stream>>>(
            num_segments, bdim, d_tile_seg_off, d_seg_off, d_lo, d_hi, interval, k_stop, is_until, d_b_stop);
        CRV_CUDA_CHECK(cudaGetLastError());
    }

    if (is_until) {
        k_seg_suffix_min_pass1<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(n, d_flags, d_seg_off, d_seg_ids, d_bad, d_good, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_suffix_min_pass2<<<1, 1, 0, ws->stream>>>(grid, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_suffix_min_pass3<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(n, d_seg_ids, d_spine, d_bad, d_good);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_eval_until_verdict<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(n, d_seg_off, d_seg_ids, d_orig, d_b_lo, d_b_stop, d_bad, d_good, d_out);
    } else {
        k_seg_prefix_max_pass1<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(n, d_flags, d_seg_ids, d_bad, d_good, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_prefix_max_pass2<<<1, 1, 0, ws->stream>>>(grid, d_spine);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_seg_prefix_max_pass3<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(n, d_seg_ids, d_spine, d_bad, d_good);
        CRV_CUDA_CHECK(cudaGetLastError());
        k_eval_since_verdict<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(n, d_seg_off, d_seg_ids, d_orig, d_b_lo, d_b_stop, d_bad, d_good, d_out);
    }
    CRV_CUDA_CHECK(cudaGetLastError());
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[2], ws->stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_pinned, d_d2h, d2h_bytes, cudaMemcpyDeviceToHost, ws->stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[3], ws->stream));
    CRV_CUDA_CHECK(cudaStreamSynchronize(ws->stream));
    memcpy(h_out_verdicts, h_pinned + off_out, (size_t)n * sizeof(uint8_t));

    if (out_timings) {
        float h2d_ms = 0.0f, kernel_ms = 0.0f, d2h_ms = 0.0f;
        CRV_CUDA_CHECK(cudaEventElapsedTime(&h2d_ms, ws->events[0], ws->events[1]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&kernel_ms, ws->events[1], ws->events[2]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&d2h_ms, ws->events[2], ws->events[3]));
        out_timings->h2d_ms = h2d_ms;
        out_timings->kernel_ms = kernel_ms;
        out_timings->d2h_ms = d2h_ms;
        out_timings->valid = 1;
    }

cleanup:
    if (status != CRV_CUDA_OK && ws->stream) {
        (void)cudaStreamSynchronize(ws->stream);
    }
    (void)cudaGetLastError();
    return status;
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
    crv_cuda_status_t status = crv_validate_temporal_args(
        n, num_segments, h_ts_lo, h_ts_hi, h_flags, h_seg_offsets, h_seg_ids,
        h_orig_indices, h_out_verdicts, 1);
    if (status != CRV_CUDA_OK) return status;
    if (!crv_cuda_is_available()) return CRV_CUDA_ERR_NO_DEVICE;

    crv_cuda_workspace_t* ws = nullptr;
    status = crv_cuda_workspace_create(&ws);
    if (status != CRV_CUDA_OK) return status;
    status = crv_cuda_eval_temporal_csr_ws(
        ws, n, num_segments, h_ts_lo, h_ts_hi, h_flags,
        h_seg_offsets, h_seg_ids, h_orig_indices,
        interval, is_until, use_merge_path, h_out_verdicts, 1, out_timings);
    crv_cuda_workspace_destroy(ws);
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

static crv_cuda_status_t crv_validate_helly_args(
    uint64_t num_events, uint64_t num_segments, uint64_t num_excl, uint64_t num_queries,
    const uint32_t* h_seg_offsets, const crv_helly_monoid_gpu* h_event_monoids,
    const crv_excluded_entry_gpu* h_excluded_sorted, const crv_helly_query_gpu* h_queries,
    const uint8_t* h_out_sat, const uint8_t* h_out_scanned, int full_validate)
{
    if (!h_seg_offsets || !h_queries || !h_out_sat || !h_out_scanned) return CRV_CUDA_ERR_INVALID_ARG;
    if ((num_events > 0 && !h_event_monoids) || (num_excl > 0 && !h_excluded_sorted)) return CRV_CUDA_ERR_INVALID_ARG;
    if (num_segments == 0 || num_segments > (uint64_t)UINT32_MAX || num_events > (uint64_t)UINT32_MAX) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (h_seg_offsets[0] != 0 || (uint64_t)h_seg_offsets[num_segments] != num_events) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (!full_validate) return CRV_CUDA_OK;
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
    return CRV_CUDA_OK;
}

crv_cuda_status_t crv_cuda_eval_helly_csr_ws(
    crv_cuda_workspace_t* ws,
    uint64_t num_events, uint64_t num_segments, uint64_t num_excl, uint64_t num_queries,
    const uint32_t* h_seg_offsets, const crv_helly_monoid_gpu* h_event_monoids,
    const crv_excluded_entry_gpu* h_excluded_sorted, const crv_helly_query_gpu* h_queries,
    uint8_t* h_out_sat, uint8_t* h_out_scanned,
    int prevalidated, crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    if (!ws) return CRV_CUDA_ERR_INVALID_ARG;
    if (num_queries == 0) return CRV_CUDA_OK;
    crv_cuda_status_t status = crv_validate_helly_args(
        num_events, num_segments, num_excl, num_queries,
        h_seg_offsets, h_event_monoids, h_excluded_sorted, h_queries,
        h_out_sat, h_out_scanned, !prevalidated);
    if (status != CRV_CUDA_OK) return status;

    uint64_t num_short_segs = 0ULL;
    uint64_t num_long_segs = 0ULL;
    uint32_t max_long_len = 0U;
    if (num_events > 0ULL) {
        for (uint64_t s = 0ULL; s < num_segments; ++s) {
            uint32_t s0 = h_seg_offsets[s];
            uint32_t s1 = h_seg_offsets[s + 1ULL];
            if (s1 < s0 || (s1 - s0) > (UINT32_MAX / 2U)) {
                return CRV_CUDA_ERR_INVALID_ARG;
            }
            uint32_t len = s1 - s0;
            if (len == 0U) continue;
            if (len <= 256U) {
                ++num_short_segs;
            } else {
                ++num_long_segs;
                if (len > max_long_len) max_long_len = len;
            }
        }
    }

    uint32_t b_max = 0U;
    uint32_t num_levels = 0U;
    if (num_long_segs > 0ULL) {
        b_max = crv_floor_log2_u32(max_long_len - 1U);
        num_levels = b_max + 1U;
        if (num_levels > 32U) return CRV_CUDA_ERR_INVALID_ARG;
    }

    size_t h2d_bytes = 0U, d2h_bytes = 0U, scratch_bytes = 0U;
    size_t off_seg_off = 0U, off_ev = 0U, off_excl = 0U, off_q = 0U;
    size_t off_short = 0U, off_long = 0U, off_all_lvl = 0U;
    size_t off_sat = 0U, off_scan = 0U, off_err = 0U;
    size_t off_tree = 0U;

    size_t all_lvl_u64 = 0U;
    if (!crv_checked_mul_size((size_t)num_levels, (size_t)(num_long_segs + 1ULL), &all_lvl_u64)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (!crv_pack_reserve(&h2d_bytes, (size_t)(num_segments + 1ULL), sizeof(uint32_t), &off_seg_off) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)num_events, sizeof(crv_helly_monoid_gpu), &off_ev) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)num_excl, sizeof(crv_excluded_entry_gpu), &off_excl) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)num_queries, sizeof(crv_helly_query_gpu), &off_q) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)num_short_segs, sizeof(uint32_t), &off_short) ||
        !crv_pack_reserve(&h2d_bytes, (size_t)num_long_segs, sizeof(uint32_t), &off_long) ||
        !crv_pack_reserve(&h2d_bytes, (num_long_segs > 0ULL ? all_lvl_u64 : 0U), sizeof(uint64_t), &off_all_lvl)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    if (!crv_pack_reserve(&d2h_bytes, (size_t)num_queries, sizeof(uint8_t), &off_sat) ||
        !crv_pack_reserve(&d2h_bytes, (size_t)num_queries, sizeof(uint8_t), &off_scan) ||
        !crv_pack_reserve(&d2h_bytes, 1U, sizeof(unsigned int), &off_err)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }
    uint64_t total_nodes = (num_events > 0ULL) ? (2ULL * num_events) : 0ULL;
    if (!crv_pack_reserve(&scratch_bytes, (size_t)total_nodes, sizeof(crv_helly_monoid_gpu), &off_tree)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }

    size_t pinned_needed = (h2d_bytes > d2h_bytes) ? h2d_bytes : d2h_bytes;
    void *h_pinned_raw = nullptr, *d_h2d_raw = nullptr, *d_d2h_raw = nullptr, *d_scratch_raw = nullptr;
    status = crv_ws_ensure_pinned(ws, pinned_needed, &h_pinned_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_H2D, h2d_bytes, &d_h2d_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_D2H, d2h_bytes, &d_d2h_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_SCRATCH, scratch_bytes, &d_scratch_raw);
    if (status != CRV_CUDA_OK) return status;

    uint8_t* h_pinned = (uint8_t*)h_pinned_raw;
    uint8_t* d_h2d = (uint8_t*)d_h2d_raw;
    uint8_t* d_d2h = (uint8_t*)d_d2h_raw;
    uint8_t* d_scratch = (uint8_t*)d_scratch_raw;

    memcpy(h_pinned + off_seg_off, h_seg_offsets, (size_t)(num_segments + 1ULL) * sizeof(uint32_t));
    if (num_events > 0ULL) {
        memcpy(h_pinned + off_ev, h_event_monoids, (size_t)num_events * sizeof(crv_helly_monoid_gpu));
    }
    if (num_excl > 0ULL) {
        memcpy(h_pinned + off_excl, h_excluded_sorted, (size_t)num_excl * sizeof(crv_excluded_entry_gpu));
    }
    memcpy(h_pinned + off_q, h_queries, (size_t)num_queries * sizeof(crv_helly_query_gpu));

    uint64_t level_totals[32] = {};
    if (num_events > 0ULL) {
        uint32_t* h_short = (num_short_segs > 0ULL) ? (uint32_t*)(h_pinned + off_short) : nullptr;
        uint32_t* h_long = (num_long_segs > 0ULL) ? (uint32_t*)(h_pinned + off_long) : nullptr;
        uint64_t s_idx = 0ULL, l_idx = 0ULL;
        for (uint64_t s = 0ULL; s < num_segments; ++s) {
            uint32_t len = h_seg_offsets[s + 1ULL] - h_seg_offsets[s];
            if (len == 0U) continue;
            if (len <= 256U) {
                h_short[s_idx++] = (uint32_t)s;
            } else {
                h_long[l_idx++] = (uint32_t)s;
            }
        }
        if (num_long_segs > 0ULL) {
            uint64_t* h_all_lvl = (uint64_t*)(h_pinned + off_all_lvl);
            size_t stride = (size_t)(num_long_segs + 1ULL);
            for (uint32_t lvl = 0U; lvl < num_levels; ++lvl) {
                uint32_t b = b_max - lvl;
                uint32_t level_start = (uint32_t)(1U << b);
                uint64_t* lvl_ptr = h_all_lvl + (size_t)lvl * stride;
                level_totals[lvl] = crv_helly_build_level_offsets(
                    num_long_segs, h_long, h_seg_offsets, level_start, lvl_ptr);
            }
        }
    }

    uint32_t* d_seg_off = (uint32_t*)(d_h2d + off_seg_off);
    crv_helly_monoid_gpu* d_ev = (num_events > 0ULL) ? (crv_helly_monoid_gpu*)(d_h2d + off_ev) : nullptr;
    crv_excluded_entry_gpu* d_excl = (num_excl > 0ULL) ? (crv_excluded_entry_gpu*)(d_h2d + off_excl) : nullptr;
    crv_helly_query_gpu* d_q = (crv_helly_query_gpu*)(d_h2d + off_q);
    uint32_t* d_short = (num_short_segs > 0ULL) ? (uint32_t*)(d_h2d + off_short) : nullptr;
    uint32_t* d_long = (num_long_segs > 0ULL) ? (uint32_t*)(d_h2d + off_long) : nullptr;
    uint64_t* d_all_lvl = (num_long_segs > 0ULL) ? (uint64_t*)(d_h2d + off_all_lvl) : nullptr;
    crv_helly_monoid_gpu* d_tree = (total_nodes > 0ULL) ? (crv_helly_monoid_gpu*)(d_scratch + off_tree) : nullptr;
    uint8_t* d_sat = (uint8_t*)(d_d2h + off_sat);
    uint8_t* d_scan = (uint8_t*)(d_d2h + off_scan);
    unsigned int* d_err = (unsigned int*)(d_d2h + off_err);
    unsigned int h_err = 0U;

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[0], ws->stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_h2d, h_pinned, h2d_bytes, cudaMemcpyHostToDevice, ws->stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[1], ws->stream));

    CRV_CUDA_CHECK(cudaMemsetAsync(d_err, 0, sizeof(unsigned int), ws->stream));
    if (num_events > 0ULL) {
        if (num_short_segs > 0ULL) {
            uint64_t grid_short = (num_short_segs < 2147483647ULL) ? num_short_segs : 2147483647ULL;
            k_helly_build_short_segs<<<(unsigned)grid_short, 256, 0, ws->stream>>>(
                num_short_segs, d_short, d_seg_off, d_ev, d_tree);
            CRV_CUDA_CHECK(cudaGetLastError());
        }
        if (num_long_segs > 0ULL) {
            uint64_t grid_ev = (num_events + 255ULL) / 256ULL;
            k_helly_scatter_leaves<<<(unsigned)grid_ev, 256, 0, ws->stream>>>(
                num_events, num_segments, d_seg_off, d_ev, d_tree);
            CRV_CUDA_CHECK(cudaGetLastError());
            size_t stride = (size_t)(num_long_segs + 1ULL);
            for (uint32_t lvl = 0U; lvl < num_levels; ++lvl) {
                uint64_t m_b = level_totals[lvl];
                if (m_b == 0ULL) continue;
                uint32_t b = b_max - lvl;
                uint32_t level_start = (uint32_t)(1U << b);
                const uint64_t* d_lvl_off = d_all_lvl + (size_t)lvl * stride;
                uint64_t grid_lvl = (m_b + 255ULL) / 256ULL;
                k_helly_build_tree_level<<<(unsigned)grid_lvl, 256, 0, ws->stream>>>(
                    m_b, num_long_segs, d_lvl_off, d_long, d_seg_off, level_start, d_tree);
                CRV_CUDA_CHECK(cudaGetLastError());
            }
        }
    }

    {
        const uint64_t bdim = 256ULL;
        const uint64_t grid = (num_queries + bdim - 1ULL) / bdim;
        k_eval_helly_queries<<<(unsigned)grid, (unsigned)bdim, 0, ws->stream>>>(
            num_queries, num_segments, num_excl, d_seg_off, d_tree, d_excl, d_q, d_sat, d_scan, d_err);
        CRV_CUDA_CHECK(cudaGetLastError());
    }

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[2], ws->stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_pinned, d_d2h, d2h_bytes, cudaMemcpyDeviceToHost, ws->stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[3], ws->stream));
    CRV_CUDA_CHECK(cudaStreamSynchronize(ws->stream));

    memcpy(&h_err, h_pinned + off_err, sizeof(unsigned int));
    if (h_err != 0U) {
        status = CRV_CUDA_ERR_INVALID_ARG;
        goto cleanup;
    }
    memcpy(h_out_sat, h_pinned + off_sat, (size_t)num_queries * sizeof(uint8_t));
    memcpy(h_out_scanned, h_pinned + off_scan, (size_t)num_queries * sizeof(uint8_t));

    if (out_timings) {
        float h2d_ms = 0.0f, kernel_ms = 0.0f, d2h_ms = 0.0f;
        CRV_CUDA_CHECK(cudaEventElapsedTime(&h2d_ms, ws->events[0], ws->events[1]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&kernel_ms, ws->events[1], ws->events[2]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&d2h_ms, ws->events[2], ws->events[3]));
        out_timings->h2d_ms = h2d_ms;
        out_timings->kernel_ms = kernel_ms;
        out_timings->d2h_ms = d2h_ms;
        out_timings->valid = 1;
    }

cleanup:
    if (status != CRV_CUDA_OK && ws->stream) {
        (void)cudaStreamSynchronize(ws->stream);
    }
    (void)cudaGetLastError();
    return status;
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
    crv_cuda_status_t status = crv_validate_helly_args(
        num_events, num_segments, num_excl, num_queries,
        h_seg_offsets, h_event_monoids, h_excluded_sorted, h_queries,
        h_out_sat, h_out_scanned, 1);
    if (status != CRV_CUDA_OK) return status;
    if (!crv_cuda_is_available()) return CRV_CUDA_ERR_NO_DEVICE;

    crv_cuda_workspace_t* ws = nullptr;
    status = crv_cuda_workspace_create(&ws);
    if (status != CRV_CUDA_OK) return status;
    status = crv_cuda_eval_helly_csr_ws(
        ws, num_events, num_segments, num_excl, num_queries,
        h_seg_offsets, h_event_monoids, h_excluded_sorted, h_queries,
        h_out_sat, h_out_scanned, 1, out_timings);
    crv_cuda_workspace_destroy(ws);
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

crv_cuda_status_t crv_cuda_filter_nra_csr_ws(
    crv_cuda_workspace_t* ws,
    const crv_nra_filter_batch_t* batch,
    uint8_t* h_out_verdicts,
    int prevalidated,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
    if (!ws) return CRV_CUDA_ERR_INVALID_ARG;
    crv_cuda_status_t status = CRV_CUDA_OK;
    if (!prevalidated) {
        status = nra_validate_batch(batch, h_out_verdicts);
        if (status != CRV_CUDA_OK) return status;
    } else {
        if (!batch || batch->grid_cells == 0U) return CRV_CUDA_ERR_INVALID_ARG;
        const uint64_t f = batch->formula_count, n = batch->node_count;
        const uint64_t p = batch->poly_count, c = batch->coeff_count;
        if (f > UINT32_MAX || n > UINT32_MAX || p > UINT32_MAX || c > UINT32_MAX ||
            !batch->h_formula_node_offsets || !batch->h_poly_coeff_offsets ||
            (f && (!h_out_verdicts || !batch->h_tail_true_flags || !batch->h_cauchy_bounds)) ||
            (n && (!batch->h_node_kinds || !batch->h_node_op_or_val ||
                   !batch->h_node_lhs_or_poly || !batch->h_node_rhs)) ||
            (c && (!batch->h_poly_coeff_lo || !batch->h_poly_coeff_hi))) {
            return CRV_CUDA_ERR_INVALID_ARG;
        }
    }
    if (batch->formula_count == 0ULL) return CRV_CUDA_OK;

    const size_t formulas = (size_t)batch->formula_count;
    const size_t nodes = (size_t)batch->node_count;
    const size_t polys = (size_t)batch->poly_count;
    const size_t coeffs = (size_t)batch->coeff_count;

    size_t h2d_bytes = 0U, d2h_bytes = 0U;
    size_t off_f_off = 0U, off_n_kind = 0U, off_n_op = 0U, off_n_lhs = 0U, off_n_rhs = 0U;
    size_t off_p_off = 0U, off_c_lo = 0U, off_c_hi = 0U, off_cauchy = 0U, off_tail = 0U;
    size_t off_out = 0U;

    if (!crv_pack_reserve(&h2d_bytes, formulas + 1U, sizeof(uint32_t), &off_f_off) ||
        !crv_pack_reserve(&h2d_bytes, nodes, sizeof(uint8_t), &off_n_kind) ||
        !crv_pack_reserve(&h2d_bytes, nodes, sizeof(uint8_t), &off_n_op) ||
        !crv_pack_reserve(&h2d_bytes, nodes, sizeof(uint32_t), &off_n_lhs) ||
        !crv_pack_reserve(&h2d_bytes, nodes, sizeof(uint32_t), &off_n_rhs) ||
        !crv_pack_reserve(&h2d_bytes, polys + 1U, sizeof(uint32_t), &off_p_off) ||
        !crv_pack_reserve(&h2d_bytes, coeffs, sizeof(double), &off_c_lo) ||
        !crv_pack_reserve(&h2d_bytes, coeffs, sizeof(double), &off_c_hi) ||
        !crv_pack_reserve(&h2d_bytes, formulas, sizeof(double), &off_cauchy) ||
        !crv_pack_reserve(&h2d_bytes, formulas, sizeof(uint8_t), &off_tail) ||
        !crv_pack_reserve(&d2h_bytes, formulas, sizeof(uint8_t), &off_out)) {
        return CRV_CUDA_ERR_INVALID_ARG;
    }

    size_t pinned_needed = (h2d_bytes > d2h_bytes) ? h2d_bytes : d2h_bytes;
    void *h_pinned_raw = nullptr, *d_h2d_raw = nullptr, *d_d2h_raw = nullptr;
    status = crv_ws_ensure_pinned(ws, pinned_needed, &h_pinned_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_H2D, h2d_bytes, &d_h2d_raw);
    if (status != CRV_CUDA_OK) return status;
    status = crv_ws_ensure_dev_slot(ws, CRV_WS_SLOT_D2H, d2h_bytes, &d_d2h_raw);
    if (status != CRV_CUDA_OK) return status;

    uint8_t* h_pinned = (uint8_t*)h_pinned_raw;
    uint8_t* d_h2d = (uint8_t*)d_h2d_raw;
    uint8_t* d_d2h = (uint8_t*)d_d2h_raw;

    memcpy(h_pinned + off_f_off, batch->h_formula_node_offsets, (formulas + 1U) * sizeof(uint32_t));
    if (nodes) {
        memcpy(h_pinned + off_n_kind, batch->h_node_kinds, nodes * sizeof(uint8_t));
        memcpy(h_pinned + off_n_op, batch->h_node_op_or_val, nodes * sizeof(uint8_t));
        memcpy(h_pinned + off_n_lhs, batch->h_node_lhs_or_poly, nodes * sizeof(uint32_t));
        memcpy(h_pinned + off_n_rhs, batch->h_node_rhs, nodes * sizeof(uint32_t));
    }
    memcpy(h_pinned + off_p_off, batch->h_poly_coeff_offsets, (polys + 1U) * sizeof(uint32_t));
    if (coeffs) {
        memcpy(h_pinned + off_c_lo, batch->h_poly_coeff_lo, coeffs * sizeof(double));
        memcpy(h_pinned + off_c_hi, batch->h_poly_coeff_hi, coeffs * sizeof(double));
    }
    memcpy(h_pinned + off_cauchy, batch->h_cauchy_bounds, formulas * sizeof(double));
    memcpy(h_pinned + off_tail, batch->h_tail_true_flags, formulas * sizeof(uint8_t));

    crv_nra_filter_batch_t dev = {};
    dev.formula_count = formulas;
    dev.node_count = nodes;
    dev.poly_count = polys;
    dev.coeff_count = coeffs;
    dev.grid_cells = batch->grid_cells;
    dev.h_formula_node_offsets = (const uint32_t*)(d_h2d + off_f_off);
    dev.h_node_kinds = nodes ? (const uint8_t*)(d_h2d + off_n_kind) : nullptr;
    dev.h_node_op_or_val = nodes ? (const uint8_t*)(d_h2d + off_n_op) : nullptr;
    dev.h_node_lhs_or_poly = nodes ? (const uint32_t*)(d_h2d + off_n_lhs) : nullptr;
    dev.h_node_rhs = nodes ? (const uint32_t*)(d_h2d + off_n_rhs) : nullptr;
    dev.h_poly_coeff_offsets = (const uint32_t*)(d_h2d + off_p_off);
    dev.h_poly_coeff_lo = coeffs ? (const double*)(d_h2d + off_c_lo) : nullptr;
    dev.h_poly_coeff_hi = coeffs ? (const double*)(d_h2d + off_c_hi) : nullptr;
    dev.h_cauchy_bounds = (const double*)(d_h2d + off_cauchy);
    dev.h_tail_true_flags = (const uint8_t*)(d_h2d + off_tail);
    uint8_t* d_out = (uint8_t*)(d_d2h + off_out);

    const unsigned int threads = 128U;
    const unsigned int blocks = (unsigned int)((formulas + threads - 1U) / threads);

    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[0], ws->stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(d_h2d, h_pinned, h2d_bytes, cudaMemcpyHostToDevice, ws->stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[1], ws->stream));
    k_filter_nra_windows<<<blocks, threads, 0, ws->stream>>>(dev, d_out);
    CRV_CUDA_CHECK(cudaGetLastError());
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[2], ws->stream));
    CRV_CUDA_CHECK(cudaMemcpyAsync(h_pinned, d_d2h, d2h_bytes, cudaMemcpyDeviceToHost, ws->stream));
    if (out_timings) CRV_CUDA_CHECK(cudaEventRecord(ws->events[3], ws->stream));
    CRV_CUDA_CHECK(cudaStreamSynchronize(ws->stream));
    memcpy(h_out_verdicts, h_pinned + off_out, formulas * sizeof(uint8_t));

    if (out_timings) {
        crv_cuda_phase_timings_t timings = {};
        CRV_CUDA_CHECK(cudaEventElapsedTime(&timings.h2d_ms, ws->events[0], ws->events[1]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&timings.kernel_ms, ws->events[1], ws->events[2]));
        CRV_CUDA_CHECK(cudaEventElapsedTime(&timings.d2h_ms, ws->events[2], ws->events[3]));
        timings.valid = 1;
        *out_timings = timings;
    }

cleanup:
    if (status != CRV_CUDA_OK && ws->stream) {
        (void)cudaStreamSynchronize(ws->stream);
    }
    (void)cudaGetLastError();
    return status;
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

    crv_cuda_workspace_t* ws = nullptr;
    status = crv_cuda_workspace_create(&ws);
    if (status != CRV_CUDA_OK) return status;
    status = crv_cuda_filter_nra_csr_ws(ws, batch, h_out_verdicts, 1, out_timings);
    crv_cuda_workspace_destroy(ws);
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

crv_cuda_status_t crv_cuda_workspace_create(crv_cuda_workspace_t** out_ws) {
    if (!out_ws) return CRV_CUDA_ERR_INVALID_ARG;
    *out_ws = nullptr;
    return CRV_CUDA_ERR_NO_DEVICE;
}

void crv_cuda_workspace_destroy(crv_cuda_workspace_t* ws) {
    (void)ws;
}

crv_cuda_status_t crv_cuda_workspace_shrink_to_fit(
    crv_cuda_workspace_t* ws,
    size_t soft_cap_bytes)
{
    (void)soft_cap_bytes;
    return ws ? CRV_CUDA_ERR_NO_DEVICE : CRV_CUDA_ERR_INVALID_ARG;
}

crv_cuda_status_t crv_cuda_eval_temporal_csr_ws(
    crv_cuda_workspace_t*, uint64_t, uint64_t, const uint64_t*, const int64_t*, const uint8_t*,
    const uint32_t*, const uint32_t*, const uint32_t*,
    crv_interval_gpu, int, int, uint8_t*, int,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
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

crv_cuda_status_t crv_cuda_eval_helly_csr_ws(
    crv_cuda_workspace_t*, uint64_t, uint64_t, uint64_t, uint64_t, const uint32_t*,
    const crv_helly_monoid_gpu*, const crv_excluded_entry_gpu*,
    const crv_helly_query_gpu*, uint8_t*, uint8_t*, int,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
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

crv_cuda_status_t crv_cuda_filter_nra_csr_ws(
    crv_cuda_workspace_t*, const crv_nra_filter_batch_t*, uint8_t*, int,
    crv_cuda_phase_timings_t* out_timings)
{
    crv_zero_phase_timings(out_timings);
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
