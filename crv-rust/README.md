# `crv-rust`: Verus-Annotated Parallel Runtime Verification Prototype

Decoupled 3-crate Rust prototype with Verus (`vstd = "=0.0.0-2026-09-20-0158"`) specifications, preconditions (`requires`), postconditions (`ensures`), invariants (`invariant`), and proof lemmas (`proof fn`) extracted from the proven Lean 4 formalization in [`formalization/crv-lean/`](../formalization/crv-lean).

All three library crates enforce `#![forbid(unsafe_code)]`.

## Crate Layout

| Crate | Purpose | Source of Contracts |
|---|---|---|
| [`crv-core`](crates/crv-core) | Exact `i128` + `BigRational` arithmetic (`ExactRat`), rational intervals, two-sided `IndexedTrace` + `slice_trace`, 3-tier RQC (`sign_split_bound`, `helly_decide`, `build_sample_points`), and `compile_lra` / `eval_plan`. | `CrvBase`, `CrvBlock1`, `CrvBlock2`, `CrvBlock3` |
| [`crv-parallel`](crates/crv-parallel) | Offline C2 rank-merge (`O(n)` work, `O(log n)` span) & C1 binary-search dual scans (`parallel_since`, `parallel_until`, with checked `i128` fast path), `SinceQueue`, `SingleAnchor`, 4-part `HellyDeque`, `WindowBuffer`, and key-sliced `PartitionedTrace`. | `CrvBlock4`, `CrvBlock1/HorizonLocality` |
| [`crv-dogwood`](crates/crv-dogwood) | Dual-mode Dogwood evaluator (`eval_bool` vs `eval_rows`), 4-digit Cedar decimals, `SafeFragment` certification, `TemporalAdapter` pre-mutation `try_observe` validator, and optional upstream `dogwood_language::TemporalEngine` bridge. | `CrvBlock1/DogwoodBridge`, `dogwood-language` |

See [`LEAN_CONTRACT_MAP.md`](LEAN_CONTRACT_MAP.md) for theorem-to-contract traceability and [`TRUSTED.md`](TRUSTED.md) for every audited `#[verifier::external_*]` boundary.

## Verification & Testing

### Standalone Workspace & Z3 Differential Oracle (`rustc >= 1.95`, `rustc 1.100.1`, `/usr/bin/z3`)
```bash
export PATH="$HOME/.cargo/bin:$PATH"
cd /home/heyang-li/research/Rv/crv-rust
cargo test --workspace
```
Runs 15 integration tests including `/usr/bin/z3 -in` differential oracle verification across 200+ Tier 1/2/3 RQC cases, `[M-1]` nested constant-coefficient elimination, `[m-1]` relational instantiation, offline/online parallel parity, and Dogwood dual-mode checks.

### Verus Formal Verification (`cargo-verus`)
`Cargo.toml` files configure `[package.metadata.verus] verify = true` and `vstd = "=0.0.0-2026-09-20-0158"` (matching Verus release `0.2026.09.20.aef82ed`):
```bash
export PATH="$(pwd)/../dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH"
cargo verus verify
```
Verified with 0 errors across all three crates (`crv-core`: 77 verified, `crv-parallel`: 14 verified, `crv-dogwood`: 3 verified).

### Optional Upstream Dogwood `Authorizer` Feature
`crates/crv-dogwood` provides the `dogwood-upstream` feature wiring `DogwoodTemporalEngine` to `../dogwood/dogwood-language`. Because upstream `dogwood-language` (`1.2.1`) uses Rust `if let` match guards (`E0658`, stabilized in `rustc >= 1.95`), enabling `--features dogwood-upstream` requires `rustc >= 1.95`:
```bash
cargo test -p crv-dogwood --features dogwood-upstream
```
