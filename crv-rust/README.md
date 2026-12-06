# `crv-rust`: Verus-Annotated Parallel Runtime Verification Prototype

5-crate Rust workspace combining Verus (`vstd = "=0.0.0-2026-09-20-0158"`) specifications, preconditions (`requires`), postconditions (`ensures`), invariants (`invariant`), and proof lemmas (`proof fn`) extracted from [`formalization/crv-lean/`](../formalization/crv-lean) with a CUDA/C ABI portability layer and a CLI prototype.

All five workspace crates enforce unconditional `#![forbid(unsafe_code)]`.

## Crate Layout

| Crate | Verus (`verify`) | Purpose | Contract / Design Source |
|---|---|---|---|
| [`crv-core`](crates/crv-core) | `true` | Exact `i128` + `BigRational` arithmetic (`ExactRat`), rational intervals, two-sided `IndexedTrace` + `slice_trace`, 3-tier RQC (`sign_split_bound`, `helly_decide`, `build_sample_points`), and `compile_lra` / `eval_plan`. | `CrvBase`, `CrvBlock1`, `CrvBlock2`, `CrvBlock3` |
| [`crv-parallel`](crates/crv-parallel) | `true` | Offline C2 rank-merge (`O(n)` work, `O(log n)` span) & C1 binary-search dual scans (`parallel_since`, `parallel_until`), two-pass parallel `prefix_max_scan`, `SinceQueue`, `SingleAnchor`, 4-part `HellyDeque`, `WindowBuffer`, and key-sliced `PartitionedTrace`. | `CrvBlock4`, `CrvBlock1/HorizonLocality` |
| [`crv-dogwood`](crates/crv-dogwood) | `true` | Dual-mode Dogwood evaluator (`eval_bool` vs `eval_rows`), 4-digit Cedar decimals, `SafeFragment` certification, `TemporalAdapter` pre-mutation `try_observe` validator + active partition slicing, and optional upstream `dogwood_language::TemporalEngine` bridge. | `CrvBlock1/DogwoodBridge`, `dogwood-language` |
| [`crv-cuda`](crates/crv-cuda) | `false` | Exact `I128Gpu`/`U128Gpu` common-denominator CSR marshaling, `crv_cuda_abi.h` + `crv_kernels.cu` kernels (C1 binary search, shift-free MergePath, 3-pass segmented scan, multi-window Helly), tiled `CpuSimBackend`, and validated `AdaptiveDispatcher` fallback. | [`algorithm/05-cuda-backend-architecture.md`](../algorithm/05-cuda-backend-architecture.md) |
| [`crv-cli`](crates/crv-cli) | `false` | Prototype v0.1 CLI binary `crv` (`check-policy`, `eval-core`, `eval-temporal`, `eval-dogwood`) supporting offline/online/`cuda-sim-bsearch`/`cuda-sim-merge` temporal engines and isolated `--partition` tenant evaluation. | `crv-core`, `crv-parallel`, `crv-cuda`, `crv-dogwood` |

See [`LEAN_CONTRACT_MAP.md`](LEAN_CONTRACT_MAP.md) for theorem-to-contract traceability and [`TRUSTED.md`](TRUSTED.md) for the exact per-symbol boundary audit (`14` `#[verifier::external_type_specification]` items and `40` `#[verifier::external_body]` functions).

## Verification & Testing

### 1. Verus Formal Verification (`cargo-verus`)
`crv-core`, `crv-parallel`, and `crv-dogwood` configure `[package.metadata.verus] verify = true` and `vstd = "=0.0.0-2026-09-20-0158"` (matching Verus release `0.2026.09.20.aef82ed`):
```bash
export PATH="$(pwd)/../dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH"
cargo verus verify
```
Verified with 0 errors across the three Verus-checked crates (`crv-core`: 94 verified, `crv-parallel`: 25 verified, `crv-dogwood`: 3 verified).

### 2. Workspace Unit, Differential & Z3 SMT Oracle Tests (`cargo test --workspace`)
```bash
export PATH="$HOME/.cargo/bin:$PATH"
cd /home/heyang-li/research/Rv/crv-rust
cargo test --workspace
```
Runs unit and integration suites across all 5 crates, including:
- `/usr/bin/z3 -in` differential oracle verification across Tier 1/2/3 RQC cases (`crv-core`) and 160+ randomized multi-segment Helly queries (`crv-cuda`).
- Offline/online parallel differential checks (`crv-parallel`) and 350+ randomized single/partitioned/empty-segment/extreme-`i128` CUDA simulator differential checks (`crv-cuda`, checking both `GpuBoundsMode::BinarySearch` and `GpuBoundsMode::MergePath` stage buffers across `block_dim` in `{3, 7, 32}`).
- Dogwood dual-mode / atomic rejection checks (`crv-dogwood`) and `crv` CLI end-to-end JSON/JSONL & `--partition` isolation tests (`crv-cli`).

### 3. CUDA ABI Header & Kernel Host Syntax Checks (No Local `nvcc` Required)
```bash
gcc -std=c11 -fsyntax-only -Wall -Wextra crates/crv-cuda/cuda/crv_cuda_abi.h
g++ -std=c++17 -fsyntax-only -Wall -I crates/crv-cuda/cuda -x c++ crates/crv-cuda/cuda/crv_kernels.cu
```

### 4. Optional Upstream Dogwood `Authorizer` Feature (`rustc >= 1.95`)
`crates/crv-dogwood` provides the `dogwood-upstream` feature wiring `DogwoodTemporalEngine` to `../dogwood/dogwood-language` (uses Rust `if let` match guards stabilized in `rustc >= 1.95`):
```bash
cargo test -p crv-dogwood --features dogwood-upstream
```
