# Trusted Boundary Manifest (`crv-rust/`)

Every `#[verifier::external_type_specification]` and `#[verifier::external_body]` item in `crv-rust/` is explicitly enumerated here per `[M-16]` and `algorithm/03-lean-and-verus-verification-roadmap.md` (`[m-3]` audit granularity: exact symbol-by-symbol listing with zero wildcards, separated cleanly from unannotated pure-Rust helpers outside `verus!` and `verify = false` crates). Zero `assume_specification` items are used so unconditional `#![forbid(unsafe_code)]` holds strictly under both `cargo test` and `cargo verus verify`.

All pure specification and core decision routines (`ExactRat::{from_i64, from_i128, zero, one}`, `ExactInt::{zero, one, from_i64, from_i128, from_usize, abs_int}`, `Interval`, `IndexedTrace::{try_new, global_idx, is_strict_mono, slice_trace}`, `LowerBound`/`UpperBound`, `sign_split_bound`, `helly_decide`, `build_sample_points`, `floor_div_pos`, `ceil_div_pos`, `lia_sign_split_bound`, `lia_helly_decide_with_probe`, `lia_helly_decide`, `build_lia_sample_points`, `prefix_max_seq`, `WindowBuffer::evict_verified`, `SingleAnchor::step_pure`, `clamp_i128_to_i64`, `arith_saturate_i64`, `sum_clamp_i64`) run directly inside natively Verus-verified `exec` bodies compiled identically under `cargo test` and `cargo verus verify`.

---

## 1. External Type Specifications (`#[verifier::external_type_specification]`, 18 items)

Of the 18 external type specifications below, 16 also carry `#[verifier::external_body]` (opaque Rust types abstracted by ghost specs) and 2 (`ExSnapshot`, `ExHellyContribution`) expose transparent fields to Verus specs/execs.

| Rust Item | Crate / Module | Opaque (`external_body`)? | Underlying Type & Audited Invariant |
|---|---|---|---|
| `ExBigRat` | `crv_core::num` | Yes | Wraps `num_rational::BigRational` (denominator strictly positive). |
| `ExBigIntVal` | `crv_core::int_num` | Yes | Wraps `num_bigint::BigInt` for arbitrary-precision Presburger arithmetic. |
| `ExSnapshot` | `crv_core::trace` | No | Finite per-timepoint relation tuple store; read-only in Verus ghost model. |
| `ExExecutableQuery` | `crv_core::compiler` | Yes | Compiled CTRA query plan AST. |
| `ExCoreFormula` | `crv_core::compiler` | Yes | Two-sided Extended MFOLTL formula AST. |
| `ExLiaExecutableQuery` | `crv_core::lia_compiler` | Yes | Compiled LIA query plan AST. |
| `ExIntFormula` | `crv_core::lia_compiler` | Yes | Two-sided Extended MFOLTL-LIA formula AST over `ℤ`. |
| `ExIntIndexedTrace` | `crv_core::lia_compiler` | Yes | Non-empty monotone trace with integer relation snapshots (`IntSnapshot`). |
| `ExQueueVec<T>` | `crv_parallel::online` | Yes | `std::collections::VecDeque<T>` FIFO buffer, abstracted as `Seq<T>`. |
| `ExExclCountsMap` | `crv_parallel::online` | Yes | `std::collections::BTreeMap<ExactRat, usize>` multiplicity table backing `HellyDeque::excl_counts`. |
| `ExHellyContribution` | `crv_parallel::online` | No | Event contribution record (`guard_ok`, `lowers`, `uppers`, `excluded`) for `HellyDeque`. |
| `ExDogwoodValue` | `crv_dogwood::value` | Yes | Dogwood typed runtime value enum (`Env = Vec<(String, DogwoodValue)>`). |
| `ExSafeFragment` | `crv_dogwood::compiler` | Yes | Certified Dogwood safe-fragment AST certificate. |
| `ExBoolPlan` | `crv_dogwood::compiler` | Yes | Compiled Boolean evaluation plan for Dogwood safe fragments. |
| `ExRowsPlan` | `crv_dogwood::compiler` | Yes | Compiled relational binding evaluation plan for Dogwood safe fragments. |
| `ExDogwoodEvent` | `crv_dogwood::compiler` | Yes | Timestamped Dogwood event record (`ts`, `identity`, `fields`). |
| `ExDogwoodFormula` | `crv_dogwood::compiler` | Yes | Surface Dogwood AST formula read by safe-fragment contracts. |
| `ExTemporalAdapter` | `crv_dogwood::adapter` | Yes | Stateful pre-mutation `try_observe` / `evaluate` engine adapter. |

---

## 2. `#[verifier::external_body]` Functions (56 functions)

### `crv-core` (33 functions)

| Qualified Function | Module | Audited Contract / Reason |
|---|---|---|
| `crv_core::num::ExactRat::clone_rat` | `num.rs` | Exact value-preserving clone across `Small` / `Big`. |
| `crv_core::num::ExactRat::new` | `num.rs` | Reduces `num / den` (`den != 0`) into normalized `i128` `Small` or `BigRational` `Big`. |
| `crv_core::num::ExactRat::is_zero` | `num.rs` | Tests `view_rat() == 0`. |
| `crv_core::num::ExactRat::is_positive` | `num.rs` | Tests `view_rat() > 0`. |
| `crv_core::num::ExactRat::neg` | `num.rs` | Exact negation with `i128::MIN` promotion to `Big`. |
| `crv_core::num::ExactRat::add` | `num.rs` | Exact addition with overflow promotion to `Big`. |
| `crv_core::num::ExactRat::sub` | `num.rs` | Exact subtraction with overflow promotion to `Big`. |
| `crv_core::num::ExactRat::mul` | `num.rs` | Exact multiplication with overflow promotion to `Big`. |
| `crv_core::num::ExactRat::div_checked` | `num.rs` | Exact division returning `None` iff `rhs == 0`, preserving quotient otherwise. |
| `crv_core::num::ExactRat::lt_rat` | `num.rs` | Exact rational `<` comparison (`BigInt` / `BigRational` fallback on `i128` product overflow). |
| `crv_core::num::ExactRat::le_rat` | `num.rs` | Exact rational `<=` comparison. |
| `crv_core::num::ExactRat::eq_rat` | `num.rs` | Exact rational `==` comparison. |
| `crv_core::int_num::ExactInt::clone_int` | `int_num.rs` | Exact value-preserving clone across `Small` / `Big`. |
| `crv_core::int_num::ExactInt::is_zero` | `int_num.rs` | Tests `view_int() == 0`. |
| `crv_core::int_num::ExactInt::is_positive` | `int_num.rs` | Tests `view_int() > 0`. |
| `crv_core::int_num::ExactInt::is_negative` | `int_num.rs` | Tests `view_int() < 0`. |
| `crv_core::int_num::ExactInt::neg` | `int_num.rs` | Exact negation with `i128::MIN` promotion to `Big`. |
| `crv_core::int_num::ExactInt::add` | `int_num.rs` | Exact integer addition with overflow promotion to `Big`. |
| `crv_core::int_num::ExactInt::sub` | `int_num.rs` | Exact integer subtraction with overflow promotion to `Big`. |
| `crv_core::int_num::ExactInt::mul` | `int_num.rs` | Exact integer multiplication with overflow promotion to `Big`. |
| `crv_core::int_num::ExactInt::div_rem_euclid_pos` | `int_num.rs` | Euclidean quotient `q` and remainder `r` for `d > 0` (`self == d * q + r`, `0 <= r < d`). |
| `crv_core::int_num::ExactInt::lt_int` | `int_num.rs` | Exact integer `<` comparison across `Small` / `Big`. |
| `crv_core::int_num::ExactInt::le_int` | `int_num.rs` | Exact integer `<=` comparison across `Small` / `Big`. |
| `crv_core::int_num::ExactInt::eq_int` | `int_num.rs` | Exact integer `==` comparison across `Small` / `Big`. |
| `crv_core::int_num::ExactInt::try_to_usize` | `int_num.rs` | Exact `usize` narrowing (`Some(v)` iff `0 <= view_int() <= usize::MAX`). |
| `crv_core::rqc::sort_and_dedup_roots` | `rqc.rs` | Sorts & deduplicates normalized finite bounds before verified `build_sample_points` (`CRV.samplePointsQ`). |
| `crv_core::lia_rqc::sort_and_dedup_ints` | `lia_rqc.rs` | Sorts & deduplicates integer cut points before verified `build_lia_sample_points` (`CRV.buildLiaSamples`). |
| `crv_core::trace::clone_snapshot` | `trace.rs` | Clones a `Snapshot` tuple store. |
| `crv_core::trace::IndexedTrace::active_domain_values` | `trace.rs` | Collects sorted unique domain constants from visible window snapshots. |
| `crv_core::compiler::compile_lra` | `compiler.rs` | Compiles `CoreFormula` into `CTRAPlan` matching `CRV.compileLRA_sound`. |
| `crv_core::compiler::eval_plan` | `compiler.rs` | Evaluates compiled `CTRAPlan` against `IndexedTrace` at `anchor` matching `eval_plan_spec` (linked to `eval_lra_spec` by `compile_lra`'s postcondition). |
| `crv_core::lia_compiler::compile_lia` | `lia_compiler.rs` | Compiles `IntFormula` into `LiaCTRAPlan` matching `CRV.compileLIA_sound`. |
| `crv_core::lia_compiler::eval_lia_plan` | `lia_compiler.rs` | Evaluates compiled `LiaCTRAPlan` against `IntIndexedTrace` at `anchor` matching `eval_lia_plan_spec` (linked to `eval_lia_spec` by `compile_lia`'s postcondition). |

### `crv-parallel` (21 functions)

| Qualified Function | Module | Audited Contract / Reason |
|---|---|---|
| `crv_parallel::scan_tree::par_join` | `scan_tree.rs` | Fork-join wrapper over `rayon::join` returning `(a(), b())` matching sequential specification. |
| `crv_parallel::scan_tree::prefix_max_scan` | `scan_tree.rs` | Two-pass parallel chunked inclusive prefix-max scan (calls verified `prefix_max_seq` on leaf chunks). |
| `crv_parallel::offline::parallel_since` | `offline.rs` | Offline parallel `Since` (`ScanMode::MergeRank`) matching `since_spec`. |
| `crv_parallel::offline::parallel_until` | `offline.rs` | Offline parallel `Until` (`ScanMode::MergeRank` time-reversed `parallel_since`) matching `until_spec`. |
| `crv_parallel::online::qv_rat_empty` | `online.rs` | Constructs empty `QueueVec<ExactRat>`. |
| `crv_parallel::online::qv_rat_push` | `online.rs` | Pushes `ExactRat` to back of `QueueVec`. |
| `crv_parallel::online::qv_rat_front` | `online.rs` | Clones front element of `QueueVec`. |
| `crv_parallel::online::qv_rat_pop_front` | `online.rs` | Pops front element of `QueueVec`. |
| `crv_parallel::online::qv_rat_clear` | `online.rs` | Clears `QueueVec` to empty `Seq`. |
| `crv_parallel::online::qv_rat_len` | `online.rs` | Returns `QueueVec` length. |
| `crv_parallel::online::qv_lower_empty` | `online.rs` | Constructs empty `QueueVec<(ExactRat, LowerBound)>`. |
| `crv_parallel::online::qv_upper_empty` | `online.rs` | Constructs empty `QueueVec<(ExactRat, UpperBound)>`. |
| `crv_parallel::online::qv_pair_empty` | `online.rs` | Constructs empty `QueueVec<(ExactRat, ExactRat)>`. |
| `crv_parallel::online::SinceQueue::step_pure` | `online.rs` | Persistent online `SinceQueue` transition matching `since_spec` (`CrvBlock4/SinceQueue.lean`). |
| `crv_parallel::online::excl_map_new` | `online.rs` | Constructs empty `ExclCountsMap`. |
| `crv_parallel::online::excl_map_inc` | `online.rs` | Increments reference count in `ExclCountsMap`. |
| `crv_parallel::online::excl_map_dec` | `online.rs` | Decrements / prunes reference count in `ExclCountsMap`. |
| `crv_parallel::online::excl_map_has_pos` | `online.rs` | Checks whether a key has positive multiplicity in `ExclCountsMap`. |
| `crv_parallel::online::helly_step_impl` | `online.rs` | Incremental sliding-window `HellyDeque` step helper (`std::collections::VecDeque` + `BTreeMap`). |
| `crv_parallel::online::HellyDeque::step_pure` | `online.rs` | Persistent sliding-window `HellyDeque` transition matching `helly_window_spec` (`CrvBlock4/HellyDeque.lean`). |
| `crv_parallel::online::vec_usize_drop_prefix` | `online.rs` | Drops first `k` elements of `Vec<usize>` via `Vec::drain(..k)` for `WindowBuffer::evict_verified`. |

### `crv-dogwood` (2 functions)

| Qualified Function | Module | Audited Contract / Reason |
|---|---|---|
| `crv_dogwood::compiler::to_core_plan` | `compiler.rs` | Lowers certified `SafeFragment` into `(BoolPlan, RowsPlan)` matching `dogwood_bool_spec` (`CrvBlock1/DogwoodBridge.lean`). |
| `crv_dogwood::compiler::eval_checked_bool` | `compiler.rs` | Evaluates `BoolPlan` with checked overflow audit (`Some(v)` agrees with `plan_bool_spec`). |

---

## 3. Unannotated Pure-Rust Code Outside `verus!` & Unverified Crates (`verify = false`)

The components below live outside `verus! { ... }` blocks (or in crates configured with `[package.metadata.verus] verify = false`) and carry no `#[verifier::external_body]` assumptions in the Verus proof context; they are covered by unit, integration, differential, and Z3 SMT oracle tests instead:

| Component / Crate | Verus Status | Verification Coverage & Role |
|---|---|---|
| `crv_core::int_num::{ExactInt::from_bigint, ExactInt::to_bigint, ExactInt::cmp_int, ExactInt::to_smtlib_int, gcd_usize, lcm_checked_usize}` | Outside `verus!` (`crv-core` helpers) | Arbitrary-precision Presburger integer conversions, ordering, SMT-LIB rendering, and overflow-checked period arithmetic tested against Z3 `(set-logic LIA)` in `tests/z3_lia_differential.rs`. |
| `crv_core::compiler::{ConstAffineExpr, ConstAffineAtom, QFLinearFormula::{symbolic_elim_1, symbolic_elim_many}, or_all, and_all, ParametricMatrix, instantiate_rel, QueryPlan, ExecutableQuery}` | Outside `verus!` (`crv-core` helpers) | One-sided NNF Loos–Weispfenning LRA virtual substitution (`-∞`, `exact(b)`, `after(b)`, zero pairwise midpoints), current-binder conjunction spine factoring, balanced boolean reductions, and two-sided temporal slice instantiation; cross-checked via open-parameter Z3 `(then qe smt)` XOR equivalence and hand-oracle temporal nested-projection tests in `tests/z3_differential.rs`. |
| `crv_core::lia_rqc::{LinearIntAtom1D, CongrIntAtom1D, BoolLIA, LiaConjBounds, tiered_lia_decide_1}` | Outside `verus!` (`crv-core` helpers) | 1D LIA tier-1/2/3 dispatcher orchestrating verified `lia_sign_split_bound`, `lia_helly_decide_with_probe`, and `build_lia_sample_points`, cross-checked across 260+ Z3 LIA cases in `tests/z3_lia_differential.rs`. |
| `crv_core::lia_compiler::{IntPoly, IntArithAtom, IntSnapshot, IntIndexedTrace, IntFormula, ConstIntAffineExpr, ConstIntAtom, QFIntFormula::{symbolic_elim_1, symbolic_elim_many}, ParametricLiaMatrix, LiaQueryPlan, LiaCTRAPlan}` | Outside `verus!` (`crv-core` helpers) | Multi-quantifier Presburger symbolic elimination, two-sided temporal LIA scope tightening & slice compilation, tested across 50+ nested QE & temporal LIA tests in `tests/z3_lia_differential.rs`. |
| `crv_parallel::offline::{merge_ranks, compute_bounds_merge, compute_bounds_bsearch, parallel_since_with_mode, parallel_until_with_mode}` | Outside `verus!` (`crv-parallel` helpers) | Direct witness enumeration & online/offline parity differential tests (`crv-parallel/tests/`). |
| `crv_parallel::online::{SinceQueue::step_in_place, HellyDeque::step_in_place, HellyDeque::queue_lens}` | Outside `verus!` (`crv-parallel::online`) | Mutating in-place online step helpers matching `step_pure` state & verdict equality via `crv-parallel/tests/` parity tests. |
| `crv_parallel::partition::parallel_partitioned_temporal` | Outside `verus!` (`crv-parallel::partition`) | Key-sliced multi-tenant parallel evaluation tested against per-partition sequential/direct semantics. |
| `crv_dogwood::eval::{eval_bool, eval_rows, eval_bool_with_audit, eval_rows_with_audit}` | Outside `verus!` (`crv-dogwood::eval`) | Dual-mode Boolean vs relational row-set differential tests (`eval_bool <-> !eval_rows.is_empty()`). |
| `crv_dogwood::compiler::{certify_safe_fragment, eval_checked_rows}` | Outside `verus!` (`crv-dogwood::compiler`) | Safe-fragment static well-typedness / row-flow checks & overflow audit tests. |
| `crv_dogwood::adapter::TemporalAdapter` | Outside `verus!` (`crv-dogwood::adapter`) | Atomic `try_observe` rejection without history mutation, cross-partition isolation, and end-to-end evaluation tests. |
| `crv_dogwood::upstream::DogwoodTemporalEngine` | Outside `verus!` (`#[cfg(feature = "dogwood-upstream")]`) | Integration tests against upstream `dogwood_language::Authorizer`. |
| `crv-cuda` (`crates/crv-cuda` + `cuda/{crv_cuda_abi.h,crv_kernels.cu}`) | Crate `verify = false` (`#![forbid(unsafe_code)]`) | Tiled `CpuSimBackend` (`BinarySearch` & shift-free `MergePath`), multi-window Helly evaluator, C11/C++17 ABI offset/syntax checks, 350+ randomized temporal & 160+ Helly differential/Z3 LRA tests. |
| `crv-cuda-ffi` (`crates/crv-cuda-ffi`, `#![deny(unsafe_op_in_unsafe_fn)]`) | Crate `verify = false` (**sole `unsafe`-exempted crate**) | In-process C ABI bridge linking `crv_kernels.cu` via `build.rs` (auto `nvcc` + `libcudart` or C++17 host stub when `nvcc` is absent). Exposes `CudaHardwareBackend` implementing `GpuTemporalBackend`. |
| `crv-cli` (`crates/crv-cli`) | Crate `verify = false` (`#![forbid(unsafe_code)]`) | Prototype `crv` CLI binary (`check-policy`, `eval-core`, `eval-temporal` incl. `cuda-hw-*`, `eval-dogwood`) with strict `--partition` & JSON/JSONL CLI integration tests. |
| `crv-bench` (`crates/crv-bench`) | Crate `verify = false` (`#![forbid(unsafe_code)]`) | Reproducible benchmark harness & multi-oracle runner (`plan/experiment.md`, `benchmarks/run_benchmarks.py`, optional `CudaHardwareBackend` hardware sweep in `claim3`). |

---

## 4. Exempted In-Process CUDA C ABI Boundary (`crv-cuda-ffi`)

Per user approval, `crates/crv-cuda-ffi` is the **sole** crate in `crv-rust/` exempted from `#![forbid(unsafe_code)]`. All other crates remain 100% Safe Rust. `crates/crv-cuda-ffi/src/lib.rs` compiles-asserts every ABI struct's size, alignment, and field offset against `crv_cuda_abi.h` and wraps strictly these 4 `extern "C"` declarations:

| C ABI Symbol | Rust Caller Wrapper | Safety Invariant Enforced at Call Site |
|---|---|---|
| `crv_cuda_is_available` | `cuda_hardware_available()` | Takes no pointers; invoked only when `cfg!(crv_nvcc_linked)`. |
| `crv_cuda_device_name` | `cuda_device_name()` | Passes stack buffer `[0u8; 256]` + `buf.len()`; C callee always NUL-terminates within `buf_cap`. |
| `crv_cuda_eval_temporal_csr` | `CudaHardwareBackend::launch_segmented_temporal` | Passes pre-validated `CsrTraceBatch` non-empty slice pointers of equal length `n`, `seg_offsets` of length `num_segments + 1`, and writable `out` of length `n`. |
| `crv_cuda_eval_helly_csr` | `CudaHardwareBackend::launch_helly_queries` | Passes pre-validated `MarshaledHellyBatch` slice pointers (`null()` iff element count is 0) and writable `out_sat` / `out_scanned` of length `num_queries`. |
