# Vendored Tau Ceti real-algebraic core

The source files under `formalization/TauCeti/` are the exact transitive Tau Ceti import closure of:

- `TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex`
- `TauCeti.Geometry.RealAlgebraic.SignDetermination.Recursive`

Upstream repository: https://github.com/TauCetiProject/TauCeti

Upstream commit: `e3c5465904ab6c33cee204316cb510223c3cb5ea`

The closure contains 78 Lean modules (16,771 source lines). It supplies the signed-subresultant Sturm--Tarski identity and Ben-Or--Kozen--Reif sign determination used by the RQC formalization. Each source file retains its upstream copyright and Apache-2.0 header. The complete upstream license is copied in `LICENSE` beside this file.

## Compatibility change

Exactly one upstream proof was adjusted for the mathlib revision pinned by this project (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean 4.36.0). In `TauCeti/Geometry/RealAlgebraic/SignDetermination/Adapted.lean`, the newer helper rewrite

```lean
rw [← hliN.rank_matrix, ← Matrix.finrank_span_range_row, hspanN,
  Matrix.finrank_span_range_row]
```

was replaced by the equivalent API available at this pin:

```lean
rw [← hliN.rank_matrix, N.rank_eq_finrank_span_row, hspanN,
  ← M.rank_eq_finrank_span_row]
```

There are no other source changes. The two closure roots were compiled successfully against the pinned project toolchain and mathlib before vendoring.
