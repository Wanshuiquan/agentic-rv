#ifndef CRV_CUDA_ABI_H
#define CRV_CUDA_ABI_H

/*
 * Offset-locked C11/CUDA ABI definitions matching `crates/crv-cuda/src/types.rs`.
 * Every struct uses explicit 64-bit / 32-bit / 8-bit fields so Rust and NVCC share
 * identical layout without compiler-dependent 16-byte `__int128` alignment.
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct crv_i128_gpu {
    uint64_t lo;
    int64_t hi;
} crv_i128_gpu;

typedef struct crv_u128_gpu {
    uint64_t lo;
    uint64_t hi;
} crv_u128_gpu;

typedef struct crv_interval_gpu {
    crv_u128_gpu left;
    crv_u128_gpu right;
    uint8_t has_right;
    uint8_t left_open;
    uint8_t right_open;
    uint8_t _pad[5];
} crv_interval_gpu;

typedef struct crv_helly_bound_gpu {
    crv_i128_gpu val;
    uint8_t present;
    uint8_t strict;
    uint8_t _pad[6];
} crv_helly_bound_gpu;

typedef struct crv_helly_monoid_gpu {
    crv_helly_bound_gpu lo;
    crv_helly_bound_gpu hi;
    uint8_t guard_ok;
    uint8_t _pad[7];
} crv_helly_monoid_gpu;

typedef struct crv_helly_query_gpu {
    uint32_t seg_id;
    uint32_t lo_idx;
    uint32_t stop_idx;
    uint8_t query_guard_ok;
    uint8_t _pad[3];
} crv_helly_query_gpu;

typedef struct crv_excluded_entry_gpu {
    crv_i128_gpu val;
    uint32_t seg_id;
    uint32_t event_idx;
} crv_excluded_entry_gpu;

typedef struct crv_cuda_phase_timings {
    float h2d_ms;
    float kernel_ms;
    float d2h_ms;
    uint8_t valid;
    uint8_t _pad[3];
} crv_cuda_phase_timings_t;

#if defined(__cplusplus)
#define CRV_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#define CRV_ALIGNOF(T) alignof(T)
#else
#define CRV_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#define CRV_ALIGNOF(T) _Alignof(T)
#endif

CRV_STATIC_ASSERT(sizeof(crv_i128_gpu) == 16 && CRV_ALIGNOF(crv_i128_gpu) == 8, "crv_i128_gpu ABI");
CRV_STATIC_ASSERT(offsetof(crv_i128_gpu, lo) == 0 && offsetof(crv_i128_gpu, hi) == 8, "crv_i128_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_u128_gpu) == 16 && CRV_ALIGNOF(crv_u128_gpu) == 8, "crv_u128_gpu ABI");
CRV_STATIC_ASSERT(offsetof(crv_u128_gpu, lo) == 0 && offsetof(crv_u128_gpu, hi) == 8, "crv_u128_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_interval_gpu) == 40 && CRV_ALIGNOF(crv_interval_gpu) == 8, "crv_interval_gpu ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_interval_gpu, left) == 0 && offsetof(crv_interval_gpu, right) == 16 &&
    offsetof(crv_interval_gpu, has_right) == 32 && offsetof(crv_interval_gpu, left_open) == 33 &&
    offsetof(crv_interval_gpu, right_open) == 34 && offsetof(crv_interval_gpu, _pad) == 35,
    "crv_interval_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_helly_bound_gpu) == 24 && CRV_ALIGNOF(crv_helly_bound_gpu) == 8, "crv_helly_bound_gpu ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_helly_bound_gpu, val) == 0 && offsetof(crv_helly_bound_gpu, present) == 16 &&
    offsetof(crv_helly_bound_gpu, strict) == 17 && offsetof(crv_helly_bound_gpu, _pad) == 18,
    "crv_helly_bound_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_helly_monoid_gpu) == 56 && CRV_ALIGNOF(crv_helly_monoid_gpu) == 8, "crv_helly_monoid_gpu ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_helly_monoid_gpu, lo) == 0 && offsetof(crv_helly_monoid_gpu, hi) == 24 &&
    offsetof(crv_helly_monoid_gpu, guard_ok) == 48 && offsetof(crv_helly_monoid_gpu, _pad) == 49,
    "crv_helly_monoid_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_helly_query_gpu) == 16 && CRV_ALIGNOF(crv_helly_query_gpu) == 4, "crv_helly_query_gpu ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_helly_query_gpu, seg_id) == 0 && offsetof(crv_helly_query_gpu, lo_idx) == 4 &&
    offsetof(crv_helly_query_gpu, stop_idx) == 8 && offsetof(crv_helly_query_gpu, query_guard_ok) == 12 &&
    offsetof(crv_helly_query_gpu, _pad) == 13,
    "crv_helly_query_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_excluded_entry_gpu) == 24 && CRV_ALIGNOF(crv_excluded_entry_gpu) == 8, "crv_excluded_entry_gpu ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_excluded_entry_gpu, val) == 0 && offsetof(crv_excluded_entry_gpu, seg_id) == 16 &&
    offsetof(crv_excluded_entry_gpu, event_idx) == 20,
    "crv_excluded_entry_gpu offsets");

CRV_STATIC_ASSERT(sizeof(crv_cuda_phase_timings_t) == 16 && CRV_ALIGNOF(crv_cuda_phase_timings_t) == 4, "crv_cuda_phase_timings_t ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_cuda_phase_timings_t, h2d_ms) == 0 &&
    offsetof(crv_cuda_phase_timings_t, kernel_ms) == 4 &&
    offsetof(crv_cuda_phase_timings_t, d2h_ms) == 8 &&
    offsetof(crv_cuda_phase_timings_t, valid) == 12 &&
    offsetof(crv_cuda_phase_timings_t, _pad) == 13,
    "crv_cuda_phase_timings_t offsets");

#define CRV_FLAG_THETA ((uint8_t)0x01)
#define CRV_FLAG_ETA   ((uint8_t)0x02)

typedef enum crv_cuda_status_t {
    CRV_CUDA_OK = 0,
    CRV_CUDA_ERR_INVALID_ARG = 1,
    CRV_CUDA_ERR_NO_DEVICE = 2,
    CRV_CUDA_ERR_RUNTIME = 3
} crv_cuda_status_t;

/* Host-callable C ABI entrypoints (implemented in crv_kernels.cu). */
int crv_cuda_is_available(void);

crv_cuda_status_t crv_cuda_device_name(char* out_buf, size_t buf_cap);

crv_cuda_status_t crv_cuda_eval_temporal_csr(
    uint64_t n,
    uint64_t num_segments,
    const uint64_t* h_ts_lo,
    const int64_t* h_ts_hi,
    const uint8_t* h_flags,
    const uint32_t* h_seg_offsets,
    const uint32_t* h_seg_ids,
    const uint32_t* h_orig_indices,
    crv_interval_gpu interval,
    int is_until,
    int use_merge_path,
    uint8_t* h_out_verdicts);

crv_cuda_status_t crv_cuda_eval_temporal_csr_timed(
    uint64_t n,
    uint64_t num_segments,
    const uint64_t* h_ts_lo,
    const int64_t* h_ts_hi,
    const uint8_t* h_flags,
    const uint32_t* h_seg_offsets,
    const uint32_t* h_seg_ids,
    const uint32_t* h_orig_indices,
    crv_interval_gpu interval,
    int is_until,
    int use_merge_path,
    uint8_t* h_out_verdicts,
    crv_cuda_phase_timings_t* out_timings);

crv_cuda_status_t crv_cuda_eval_helly_csr(
    uint64_t num_events,
    uint64_t num_segments,
    uint64_t num_excl,
    uint64_t num_queries,
    const uint32_t* h_seg_offsets,
    const crv_helly_monoid_gpu* h_event_monoids,
    const crv_excluded_entry_gpu* h_excluded_sorted,
    const crv_helly_query_gpu* h_queries,
    uint8_t* h_out_sat,
    uint8_t* h_out_scanned);

crv_cuda_status_t crv_cuda_eval_helly_csr_timed(
    uint64_t num_events,
    uint64_t num_segments,
    uint64_t num_excl,
    uint64_t num_queries,
    const uint32_t* h_seg_offsets,
    const crv_helly_monoid_gpu* h_event_monoids,
    const crv_excluded_entry_gpu* h_excluded_sorted,
    const crv_helly_query_gpu* h_queries,
    uint8_t* h_out_sat,
    uint8_t* h_out_scanned,
    crv_cuda_phase_timings_t* out_timings);

#ifdef __cplusplus
}
#endif

#endif /* CRV_CUDA_ABI_H */
