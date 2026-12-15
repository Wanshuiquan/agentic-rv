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

/* Route 3: Certified 1D NRA Interval Filtering CSR C ABI (aligns with `crv-cuda/src/nra_filter.rs`). */

#define CRV_NRA_NODE_GUARD_FALSE ((uint8_t)0)
#define CRV_NRA_NODE_GUARD_TRUE  ((uint8_t)1)
#define CRV_NRA_NODE_ATOM        ((uint8_t)2)
#define CRV_NRA_NODE_NEG         ((uint8_t)3)
#define CRV_NRA_NODE_CONJ        ((uint8_t)4)
#define CRV_NRA_NODE_DISJ        ((uint8_t)5)

#define CRV_NRA_CMP_EQ ((uint8_t)0)
#define CRV_NRA_CMP_NE ((uint8_t)1)
#define CRV_NRA_CMP_LT ((uint8_t)2)
#define CRV_NRA_CMP_LE ((uint8_t)3)
#define CRV_NRA_CMP_GT ((uint8_t)4)
#define CRV_NRA_CMP_GE ((uint8_t)5)

#define CRV_NRA_TAIL_POS_TRUE ((uint8_t)0x01)
#define CRV_NRA_TAIL_NEG_TRUE ((uint8_t)0x02)

typedef enum crv_nra_filter_verdict {
    CRV_NRA_VERDICT_DEFINITE_FALSE = 0,
    CRV_NRA_VERDICT_UNKNOWN = 1,
    CRV_NRA_VERDICT_DEFINITE_TRUE = 2
} crv_nra_filter_verdict_t;

typedef struct crv_nra_filter_batch {
    uint64_t formula_count;
    uint64_t node_count;
    uint64_t poly_count;
    uint64_t coeff_count;
    const uint32_t* h_formula_node_offsets; /* length = formula_count + 1 */
    const uint8_t* h_node_kinds;            /* length = node_count */
    const uint8_t* h_node_op_or_val;        /* length = node_count */
    const uint32_t* h_node_lhs_or_poly;     /* length = node_count */
    const uint32_t* h_node_rhs;             /* length = node_count */
    const uint32_t* h_poly_coeff_offsets;   /* length = poly_count + 1 */
    const double* h_poly_coeff_lo;          /* length = coeff_count */
    const double* h_poly_coeff_hi;          /* length = coeff_count */
    const double* h_cauchy_bounds;          /* length = formula_count */
    const uint8_t* h_tail_true_flags;       /* length = formula_count */
    uint32_t grid_cells;
    uint8_t _pad[4];
} crv_nra_filter_batch_t;

CRV_STATIC_ASSERT(sizeof(double) == 8 && CRV_ALIGNOF(double) == 8, "IEEE-754 double ABI");
CRV_STATIC_ASSERT(sizeof(void*) == 8 && CRV_ALIGNOF(void*) == 8, "64-bit pointer ABI");
CRV_STATIC_ASSERT(sizeof(crv_nra_filter_batch_t) == 120 && CRV_ALIGNOF(crv_nra_filter_batch_t) == 8, "crv_nra_filter_batch_t ABI");
CRV_STATIC_ASSERT(
    offsetof(crv_nra_filter_batch_t, formula_count) == 0 &&
    offsetof(crv_nra_filter_batch_t, node_count) == 8 &&
    offsetof(crv_nra_filter_batch_t, poly_count) == 16 &&
    offsetof(crv_nra_filter_batch_t, coeff_count) == 24 &&
    offsetof(crv_nra_filter_batch_t, h_formula_node_offsets) == 32 &&
    offsetof(crv_nra_filter_batch_t, h_node_kinds) == 40 &&
    offsetof(crv_nra_filter_batch_t, h_node_op_or_val) == 48 &&
    offsetof(crv_nra_filter_batch_t, h_node_lhs_or_poly) == 56 &&
    offsetof(crv_nra_filter_batch_t, h_node_rhs) == 64 &&
    offsetof(crv_nra_filter_batch_t, h_poly_coeff_offsets) == 72 &&
    offsetof(crv_nra_filter_batch_t, h_poly_coeff_lo) == 80 &&
    offsetof(crv_nra_filter_batch_t, h_poly_coeff_hi) == 88 &&
    offsetof(crv_nra_filter_batch_t, h_cauchy_bounds) == 96 &&
    offsetof(crv_nra_filter_batch_t, h_tail_true_flags) == 104 &&
    offsetof(crv_nra_filter_batch_t, grid_cells) == 112 &&
    offsetof(crv_nra_filter_batch_t, _pad) == 116,
    "crv_nra_filter_batch_t offsets");

crv_cuda_status_t crv_cuda_filter_nra_csr(
    const crv_nra_filter_batch_t* batch,
    uint8_t* h_out_verdicts);

crv_cuda_status_t crv_cuda_filter_nra_csr_timed(
    const crv_nra_filter_batch_t* batch,
    uint8_t* h_out_verdicts,
    crv_cuda_phase_timings_t* out_timings);

/* B4: Persistent high-water-mark workspace and pinned staging C ABI. */
typedef struct crv_cuda_workspace crv_cuda_workspace_t;

crv_cuda_status_t crv_cuda_workspace_create(crv_cuda_workspace_t** out_ws);

void crv_cuda_workspace_destroy(crv_cuda_workspace_t* ws);

crv_cuda_status_t crv_cuda_workspace_shrink_to_fit(
    crv_cuda_workspace_t* ws,
    size_t soft_cap_bytes);

crv_cuda_status_t crv_cuda_eval_temporal_csr_ws(
    crv_cuda_workspace_t* ws,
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
    int prevalidated,
    crv_cuda_phase_timings_t* out_timings);

crv_cuda_status_t crv_cuda_eval_helly_csr_ws(
    crv_cuda_workspace_t* ws,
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
    int prevalidated,
    crv_cuda_phase_timings_t* out_timings);

crv_cuda_status_t crv_cuda_filter_nra_csr_ws(
    crv_cuda_workspace_t* ws,
    const crv_nra_filter_batch_t* batch,
    uint8_t* h_out_verdicts,
    int prevalidated,
    crv_cuda_phase_timings_t* out_timings);

/* Host-callable C++17 index mapping and workspace high-water-mark planning helpers. */
int crv_helly_event_locate(
    uint64_t event_idx,
    uint64_t num_segments,
    const uint32_t* seg_offsets,
    uint32_t* out_seg_id,
    uint32_t* out_local_idx,
    uint32_t* out_seg_len);

uint64_t crv_helly_build_level_offsets(
    uint64_t num_long_segs,
    const uint32_t* long_segs,
    const uint32_t* seg_offsets,
    uint32_t level_start,
    uint64_t* out_level_off);

int crv_helly_level_locate(
    uint64_t tid,
    uint64_t num_long_segs,
    const uint64_t* level_off,
    const uint32_t* long_segs,
    uint32_t level_start,
    uint32_t* out_seg_id,
    uint32_t* out_node_idx);

uint64_t crv_mp_build_tile_offsets(
    uint64_t num_segments,
    const uint32_t* seg_offsets,
    uint64_t tile_size,
    uint64_t* out_tile_seg_off);

int crv_mp_tile_locate(
    uint64_t tile_id,
    uint64_t num_segments,
    const uint64_t* tile_seg_off,
    uint32_t* out_seg_id,
    uint64_t* out_local_tile);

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
    uint32_t* out_bounds);

int crv_ws_next_capacity(
    size_t cur_cap,
    size_t needed_bytes,
    size_t* out_cap);

size_t crv_ws_select_shrink_victim(
    size_t num_slots,
    const size_t* slot_caps,
    size_t soft_cap_bytes,
    size_t* out_total_bytes);

#ifdef __cplusplus
}
#endif

#endif /* CRV_CUDA_ABI_H */
