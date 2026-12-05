# Trusted Boundary Manifest (`crv-rust/`)

Every `#[verifier::external_body]` and `#[verifier::external_type_specification]` in `crv-rust/` is explicitly enumerated here per `[M-16]` and `algorithm/03-lean-and-verus-verification-roadmap.md`. Zero `assume_specification` items are used so `#![forbid(unsafe_code)]` holds strictly under both `cargo test` and `cargo verus verify`. All pure specification/decision structures (`Interval`, `IndexedTrace::is_strict_mono`, `IndexedTrace::slice_trace`, `LowerBound`/`UpperBound`, `helly_decide`, `SingleAnchor::step_pure`, etc.) run directly inside Verus-checked `exec` bodies compiled identically by `cargo test` and `cargo verus verify`.

## 1. External Type Specifications (`#[verifier::external_type_specification]`)

| Rust Item | Crate / Module | Underlying Type & Assumption |
|---|---|---|
| `ExBigRat` | `crv_core::num` | Wraps `num_rational::BigRational` (denominator strictly positive). |
| `ExSnapshot` | `crv_core::trace` | Finite per-timepoint relation tuple store; read-only in Verus ghost model. |
| `ExExecutableQuery` | `crv_core::compiler` | AST of compiled CTRA query plans. |
| `ExCoreFormula` | `crv_core::compiler` | Two-sided Extended MFOLTL formula AST. |
| `ExQueueVec<T>` | `crv_parallel::online` | FIFO double-ended queue backed by `std::collections::VecDeque<T>`, abstracted as `Seq<T>`. |
| `ExExclCountsMap`, `ExHellyContribution` | `crv_parallel::online` | `std::collections::BTreeMap<ExactRat, usize>` multiplicity table backing `HellyDeque::excl_counts` and contribution input record. |
| `ExDogwoodValue` | `crv_dogwood::value` | Dogwood typed runtime value enum (`Env = Vec<(String, DogwoodValue)>`). |
| `ExSafeFragment`, `ExBoolPlan`, `ExRowsPlan`, `ExDogwoodEvent`, `ExDogwoodFormula` | `crv_dogwood::compiler` | Dogwood safe-fragment certificate, lowered dual plans, event record, and formula AST read by Verus contracts. |
| `ExTemporalAdapter` | `crv_dogwood::adapter` | Complete lifecycle backend implementing Dogwood `TemporalEngine` contracts. |

## 2. `#[verifier::external_body]` Functions

| Function | Crate / Module | Reason & Audited Property |
|---|---|---|
| `ExactRat::{clone_rat, from_i64, from_i128, new, zero, one, is_zero, is_positive, neg, add, sub, mul, div_checked, lt_rat, le_rat, eq_rat}` | `crv_core::num` | Exact `ExactRat` cloning and normalized `i128` checked arithmetic with overflow promotion to `BigRational`; verified against `BigRational` & Z3 `Real`. |
| `clone_snapshot`, `IndexedTrace::{from_parts, global_idx, active_domain_values}` | `crv_core::trace` | `Snapshot` cloning, slice/vector constructor, and domain extraction. |
| `sort_and_dedup_roots`, `build_sample_points` | `crv_core::rqc` | `slice::sort` + midpoint sampling (`[r - 1, r, (r+r')/2, r']`); verified against Z3 & Lean `samplePointsQ` properties. |
| `compile_lra`, `eval_plan` | `crv_core::compiler` | Recursive Box-allocated AST compilation & evaluation; mirrors `CRV.compileLRA_sound`. |
| `par_join`, `prefix_max_scan` | `crv_parallel::scan_tree` | Fork-join parallelism via `rayon::join` with sequential specification matching `ScanTree.lean`. |
| `parallel_since`, `parallel_until` | `crv_parallel::offline` | Calls `compute_bounds_merge` (with checked `i128` fast path + `ExactRat` fallback) and `prefix_max_scan` via Rayon. |
| `qv_rat_*`, `qv_{lower,upper,pair}_empty`, `excl_map_*`, `SinceQueue::step_pure`, `helly_step_impl`, `HellyDeque::step_pure`, `buf_evict_impl`, `WindowBuffer::evict` | `crv_parallel::online` | `VecDeque` / `BTreeMap` operations with sequential Verus queue specs (`CrvBlock4/{SinceQueue,HellyDeque}.lean`). |
| `eval_bool`, `eval_rows`, `to_core_plan`, `eval_checked_bool`, `TemporalAdapter::*` | `crv_dogwood::*` | Dogwood dual-mode AST/row evaluator and `TemporalEngine` lifecycle (`CrvBlock1/DogwoodBridge.lean`). |
| `DogwoodTemporalEngine` | `crv_dogwood::upstream` | Thin adapter implementing upstream `dogwood_language::TemporalEngine` (`#[cfg(feature = "dogwood-upstream")]`). |
