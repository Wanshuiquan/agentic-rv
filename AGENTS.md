# Repository Agent Guide (`agentic-rv`)

This repository contains the algorithm specification, Lean 4 formalization, and Verus-annotated Rust prototype for parallel and online runtime verification of **two-sided Extended MFOLTL** via **Window-Local Restricted Quantifier Collapse (RQC)**.

## Directory Structure

| Path | Tracked in Git | Role & Contents |
|---|---|---|
| `algorithm/` | Yes | Natural-language specifications (`00`–`09`) covering the Dogwood bridge, window-local RQC, $O(n)$/$O(\log n)$ parallel dual scan, online `SinceQueue`/`SingleAnchor`/`HellyDeque`, and review resolution (`gpt-6.2-astra`). |
| `formalization/formalization-final/` | Yes (`.lake/` ignored) | Baseline theoretical Lean 4 formalization (`v4.36.0`) including `EventSequence.lean`, `Logic.lean`, `Proof.lean`, `Extensions/`, `FinalAudit.lean`, `SOURCE-MANIFEST.sha256`, `verify_sources.sh`, and `validation/*.log`. |
| `formalization/crv-lean/` | Yes (`.lake/` ignored) | Complete Phase 2 Lean 4 formalization (`CrvBase`, `CrvBlock1`–`CrvBlock6`, `CrvAudit`) proving soundness and work/span/amortized complexity bounds across 10,504 audited declarations (`[propext, Classical.choice, Quot.sound]` only). |
| `formalization/formalization-try/` | Yes (`.lake/` ignored) | Archived earlier formalization iterations retained read-only for provenance. |
| `crv-rust/` | Yes (`target/` ignored) | Workspace of 8 Rust crates (`crv-core`, `crv-parallel`, `crv-dogwood`, `crv-cuda`, `crv-cli`, `crv-bench`, `crv-smt-baseline`, plus exempted FFI crate `crv-cuda-ffi`) with Verus contracts (`vstd`), `#![forbid(unsafe_code)]` across all 7 non-FFI crates, Z3 differential tests, `LEAN_CONTRACT_MAP.md`, and `TRUSTED.md`. |
| `plan/`, `reference/`, `task/` | Yes | Original project roadmap notes, reference papers (`ara-proposal.pdf`, `fmt.pdf`), and task prompt. |
| `dependency/` | **No** (`.gitignore`) | Local Verus binary toolchain downloads (`verus-0.2026.09.20-x86-linux`, archives). |
| `dogwood/` | **No** (`.gitignore`) | Independent upstream Dogwood reference clone (`0fd0c6c7c7d630b879dd90debfd8ac571c56ae47`, `dogwood/.git`). Used optionally via `crv-dogwood --features dogwood-upstream`. |
| `overleaf/` | **No** (`.gitignore`) | Overleaf paper workspace with its own independent `.git` remote (`git.overleaf.com`). Keep untracked in the top-level repo so Overleaf sync remains intact. |

---

## Strict Integrity & Non-Modification Rules

1. **Read-Only Reference Baselines**:
   - **Never modify** any `.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, or `verify_sources.sh` in `formalization/formalization-final/` or `formalization/formalization-try/`.
   - **Never modify** `dogwood/`. Inside `overleaf/`, strictly preserve `overleaf/.git` and keep only CAV LNCS LaTeX sources (`.tex`, `references.bib`, and compiled `main.pdf` — never place `.md` files or LaTeX build intermediates in `overleaf/`); put natural-language paper summaries under `algorithm/cav-paper/`.
2. **Shared Lean Dependency Cache**:
   - All three Lake projects share one precompiled package cache at `formalization/.lake/packages`, referenced via relative symlinks `../../.lake/packages` inside each project's `.lake/packages`. Do not duplicate `mathlib` across subprojects or modify shared `.lake/packages`.
3. **Rust + Verus Single-Body Rule (`[M-16]`)**:
   - Do **not** fork `exec` logic behind `#[cfg(verus_keep_ghost)]`; `cargo test` and `cargo verus verify` must execute the exact same `exec` implementation.
   - Keep `#![forbid(unsafe_code)]` enabled across all 7 non-FFI crates in `crv-rust/` (`crv-core`, `crv-parallel`, `crv-dogwood`, `crv-cuda`, `crv-cli`, `crv-bench`, `crv-smt-baseline`); only the thin `crv-cuda-ffi` C ABI bridge crate is exempted (with `#![deny(unsafe_op_in_unsafe_fn)]`) and must contain no business logic.
   - Document every `#[verifier::external_body]` and `#[verifier::external_type_specification]` in `crv-rust/TRUSTED.md` (avoid `assume_specification`, which expands to `unsafe` under `#![forbid(unsafe_code)]`).
4. **Validation Logs Policy**:
   - Do **not** add a blanket `*.log` rule to `.gitignore`: `formalization/formalization-final/validation/*.log` are audited evidence files referenced by `formalization/formalization-final/VALIDATION.md`.

---

## Standard Verification Commands

### 1. Lean 4 Formalization & Integrity Audit
```bash
export PATH="$HOME/.elan/bin:$PATH"
cd formalization/formalization-final
./verify_sources.sh
UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build

cd ../crv-lean
UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build
```

### 2. Rust Workspace & Z3 Differential Oracle
```bash
export PATH="$HOME/.cargo/bin:$PATH"
cd crv-rust
cargo test --workspace
```

### 3. Upstream Dogwood `Authorizer` Integration Tests (`rustc >= 1.95`)
```bash
export PATH="$HOME/.cargo/bin:$PATH"
cd crv-rust
cargo test -p crv-dogwood --features dogwood-upstream
```

### 4. Verus SMT Verification (`x86_64` Linux)
```bash
export PATH="$(pwd)/dependency/verus-0.2026.09.20-x86-linux:$HOME/.cargo/bin:$PATH"
cd crv-rust
cargo verus verify
```
