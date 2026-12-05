# Final Lean formalization package

This directory is a self-contained source package for the completed normalized
uniform TC⁰ development.  It contains the transitive local Lean import closure
of `Extensions.UniformTC0.UniformCompletion`, together with the foundational
`EventSequence.lean`, `Logic.lean`, and `Proof.lean` files requested for the
core definitions and proof.  The 597 retained proof/definition files are copied byte-for-byte from
`formalization`; generated `.olean` and `.c` files, the original `Attempts`
tree, and unrelated experimental routes are excluded.

The package preserves the six closed theorem statements in
`Extensions/UniformTC0/UniformCompletion.lean`:

* `normalizedNRABinaryUniformTC0`
* `normalizedFOBinaryUniformTC0`
* `normalizedLIABinaryUniformTC0`
* `normalizedNRAStandardUniformTC0`
* `normalizedFOStandardUniformTC0`
* `normalizedLIAStandardUniformTC0`

The theorem scope is unchanged: NRA and real first-order formulas use the
normalized encoding with unrestricted real witnesses, while LIA is the
separate all-integer embedded extension.  The concrete arithmetic, database,
legality, raw-query validation, and standard finite-control machine modules
are included through the import closure.  This package does not claim a
conversion theorem for the former raw event-stream encoding or an executable
formula-level quantifier-elimination compiler.

`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` pin the Lean and
standard dependency versions.  The local TauCeti source and its license are
included under `third_party/TauCeti`; the Lean sources under `TauCeti/` are
included only when reached by the final theorem dependency closure.  The
`SOURCE-MANIFEST.sha256` file records hashes of every selected Lean source and
configuration/license file so that the package can be checked against its
source snapshot without relying on the original checkout.


## Build and verify

```sh
cd formalization-final
./verify_sources.sh
UV_USE_IO_URING=0 LEAN_NUM_THREADS=2 lake build
```

`FinalAudit.lean` is an added verification module and a default Lake target.
It imports every retained local Lean module and audits their transitive axiom
dependencies, including the vendored TauCeti declarations. It permits only
`propext`, `Classical.choice`, and `Quot.sound`, and prints the six final theorem
types and their axioms. The build configuration was extended to enable this
audit; the original proof/definition files were not edited.

The project has no import, path dependency, or symlink to `../formalization`.
Self-contained means the full local proof dependency closure is present; Lean
and Mathlib remain explicit, version-pinned standard dependencies. This checkout
contains independent copies of the external dependency cache under `.lake`,
not links to the original project. A fresh checkout can restore dependencies
with `lake exe cache get` using the committed dependency lockfile, then run
the command above. No original project `.olean` was used to validate this copy.

Historical comments in retained foundational files describe their own earlier
scope. The authoritative completed endpoints are in `UniformCompletion.lean`;
see `VALIDATION.md` for the final build, migration and audit results.
