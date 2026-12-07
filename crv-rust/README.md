# `crv-rust`: Verus-Annotated Parallel Runtime Verification Prototype

7-crate Rust workspace combining Verus (`vstd = "=0.0.0-2026-09-20-0158"`) specifications, preconditions (`requires`), postconditions (`ensures`), invariants (`invariant`), and proof lemmas (`proof fn`) extracted from [`formalization/crv-lean/`](../formalization/crv-lean) with a CUDA/C ABI portability layer, an exempted in-process `crv-cuda-ffi` driver crate, a benchmark runner, and a CLI prototype.

All six core/parallel/dogwood/CUDA-marshal/CLI/bench crates enforce unconditional `#![forbid(unsafe_code)]`; only the thin [`crv-cuda-ffi`](crates/crv-cuda-ffi) glue crate is exempted (with `#![deny(unsafe_op_in_unsafe_fn)]`) to invoke the C ABI symbols compiled from `crv_kernels.cu`.

## Crate Layout

| Crate | Verus (`verify`) | Purpose | Contract / Design Source |
|---|---|---|---|
| [`crv-core`](crates/crv-core) | `true` | Exact `i128` + `BigRational` / `BigInt` arithmetic (`ExactRat`, `ExactInt`), rational intervals, two-sided `IndexedTrace` / `IntIndexedTrace`, 3-tier LRA & LIA RQC (`sign_split_bound`, `helly_decide`, `build_sample_points`, `lia_sign_split_bound`, `lia_helly_decide_with_probe`, `build_lia_sample_points`), and `compile_lra` / `eval_plan` / `compile_lia` / `eval_lia_plan`. | `CrvBase`, `CrvBlock1`–`CrvBlock3`, `CrvBlock5` |
| [`crv-parallel`](crates/crv-parallel) | `true` | Offline C2 rank-merge (`O(n)` work, `O(log n)` span) & C1 binary-search dual scans (`parallel_since`, `parallel_until`), two-pass parallel `prefix_max_scan`, `SinceQueue`, `SingleAnchor`, 4-part `HellyDeque`, `WindowBuffer`, and key-sliced `PartitionedTrace`. | `CrvBlock4`, `CrvBlock1/HorizonLocality` |
| [`crv-dogwood`](crates/crv-dogwood) | `true` | Dual-mode Dogwood evaluator (`eval_bool` vs `eval_rows`), 4-digit Cedar decimals, `SafeFragment` certification, `TemporalAdapter` pre-mutation `try_observe` validator + active partition slicing, and optional upstream `dogwood_language::TemporalEngine` bridge. | `CrvBlock1/DogwoodBridge`, `dogwood-language` |
| [`crv-cuda`](crates/crv-cuda) | `false` | Exact `I128Gpu`/`U128Gpu` common-denominator CSR marshaling, `crv_cuda_abi.h` + `crv_kernels.cu` kernels (C1 binary search, shift-free MergePath, 3-pass segmented scan, multi-window Helly), tiled `CpuSimBackend`, and validated `AdaptiveDispatcher` fallback. | [`algorithm/05-cuda-backend-architecture.md`](../algorithm/05-cuda-backend-architecture.md) |
| [`crv-cuda-ffi`](crates/crv-cuda-ffi) | `false` (`unsafe` exempted) | Thin in-process C ABI wrapper linking `crv_kernels.cu` (via `nvcc` + `libcudart` when available, or C++17 host stub locally), implementing `CudaHardwareBackend` for `GpuTemporalBackend`. | [`algorithm/05-cuda-backend-architecture.md`](../algorithm/05-cuda-backend-architecture.md) |
| [`crv-cli`](crates/crv-cli) | `false` | Prototype v0.1 CLI binary `crv` (`check-policy`, `eval-core`, `eval-temporal` incl. `cuda-sim-*` & `cuda-hw-*`, `eval-dogwood`) with isolated `--partition` tenant evaluation. | `crv-core`, `crv-parallel`, `crv-cuda`, `crv-cuda-ffi`, `crv-dogwood` |
| [`crv-bench`](crates/crv-bench) | `false` | Reproducible benchmark harness (`claim1-2`, `claim3`, `claim4`, `dogwood-compare`) comparing CPU, `CpuSimBackend`, and optional live `CudaHardwareBackend`. | `plan/experiment.md` |

See [`LEAN_CONTRACT_MAP.md`](LEAN_CONTRACT_MAP.md) for theorem-to-contract traceability and [`TRUSTED.md`](TRUSTED.md) for the exact per-symbol boundary audit (`18` `#[verifier::external_type_specification]` items and `56` `#[verifier::external_body]` functions).

## Verification & Testing

### 1. Verus Formal Verification (`cargo-verus`)
`crv-core`, `crv-parallel`, and `crv-dogwood` configure `[package.metadata.verus] verify = true` and `vstd = "=0.0.0-2026-09-20-0158"` (matching Verus release `0.2026.09.20.aef82ed`):
```bash
export PATH="$(pwd)/../dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH"
cargo verus verify
```
Verified with 0 errors across the three Verus-checked crates (`crv-core`: 155 verified, `crv-parallel`: 25 verified, `crv-dogwood`: 3 verified).

### 2. Workspace Unit, Differential & Z3 SMT Oracle Tests (`cargo test --workspace`)
```bash
export PATH="$HOME/.cargo/bin:$PATH"
cd /home/heyang-li/research/Rv/crv-rust
cargo test --workspace
```
Runs unit and integration suites across all 7 workspace crates, including:
- `/usr/bin/z3 -in` differential oracle verification across LRA Tier 1/2/3 (`tests/z3_differential.rs`), 300+ LIA Tier 1/2/3 & nested Presburger QE (`tests/z3_lia_differential.rs`), and 160+ randomized multi-segment Helly queries (`crv-cuda`).
- Offline/online parallel differential checks (`crv-parallel`), 350+ randomized single/partitioned/empty-segment/extreme-`i128` CUDA simulator differential checks (`crv-cuda`, checking both `GpuBoundsMode::BinarySearch` and `GpuBoundsMode::MergePath` stage buffers across `block_dim` in `{3, 7, 32}`), and in-process FFI parity contracts (`crv-cuda-ffi`, automatically enforcing live `nvcc` + GPU parity when `CRV_REQUIRE_NVCC=1 CRV_REQUIRE_CUDA_HW=1`).
- Dogwood dual-mode / atomic rejection checks (`crv-dogwood`) and `crv` CLI end-to-end JSON/JSONL & `--partition` isolation tests (`crv-cli`).

### 3. CUDA ABI Header, Host Stub & Live GPU FFI Verification
```bash
gcc -std=c11 -fsyntax-only -Wall -Wextra crates/crv-cuda/cuda/crv_cuda_abi.h
g++ -std=c++17 -fsyntax-only -Wall -I crates/crv-cuda/cuda -x c++ crates/crv-cuda/cuda/crv_kernels.cu
# On a CUDA host / Colab GPU VM with nvcc:
CRV_REQUIRE_NVCC=1 CRV_REQUIRE_CUDA_HW=1 cargo test --release -p crv-cuda-ffi -p crv-cuda -p crv-cli
```

### 4. Optional Upstream Dogwood `Authorizer` Feature (`rustc >= 1.95`)
`crates/crv-dogwood` provides the `dogwood-upstream` feature wiring `DogwoodTemporalEngine` to `../dogwood/dogwood-language` (uses Rust `if let` match guards stabilized in `rustc >= 1.95`):
```bash
cargo test -p crv-dogwood --features dogwood-upstream
```
