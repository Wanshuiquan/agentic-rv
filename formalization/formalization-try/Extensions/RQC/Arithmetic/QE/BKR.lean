module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Recursive

@[expose] public section

/-!
# Finite query support for BKR sign determination

Although the recursive BKR procedure chooses adapted query rows from earlier
counts, every query polynomial is a product of the original family with
exponents in `{0,1,2}`.  Hence the output depends only on the fixed finite
table of all such full queries.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial
open TauCeti.SignDetermination
open scoped BigOperators Matrix

noncomputable section

variable {R : Type*} [CommSemiring R]

/-- Two query oracles that agree on all `3^n` products used by BKR give the
same sign-determination output. -/
theorem determineSigns_congr_fullQueries {n : Nat} (Q : Fin n → R[X])
    (f g : R[X] → ℚ)
    (h : ∀ e : Fin n → Fin 3,
      f (∏ j, (Q j) ^ (e j).val) = g (∏ j, (Q j) ^ (e j).val))
    (σ : Fin n → SignType) :
    determineSigns f n Q σ = determineSigns g n Q σ := by
  induction n with
  | zero =>
      rw [determineSigns_zero, determineSigns_zero]
      simpa using h (fun j => Fin.elim0 j)
  | succ n ih =>
      rw [determineSigns_succ, determineSigns_succ]
      have htail : ∀ τ : Fin n → SignType,
          determineSigns f n (Fin.tail Q) τ =
            determineSigns g n (Fin.tail Q) τ := by
        intro τ
        apply ih (Fin.tail Q)
        intro e
        let e' : Fin (n + 1) → Fin 3 := Fin.cons 0 e
        have he := h e'
        simpa [e', Fin.prod_univ_succ, Fin.tail_def] using he
      rw [show determineSigns f n (Fin.tail Q) =
          determineSigns g n (Fin.tail Q) from funext htail]
      let c := determineSigns g n (Fin.tail Q)
      change refineCounts f (Fin.tail Q) (Q 0) c σ =
        refineCounts g (Fin.tail Q) (Q 0) c σ
      by_cases hs : 0 < c (Fin.tail σ)
      · rw [← Fin.cons_self_tail σ,
          refineCounts_cons f (Fin.tail Q) (Q 0) c (Fin.tail σ) hs (σ 0),
          refineCounts_cons g (Fin.tail Q) (Q 0) c (Fin.tail σ) hs (σ 0)]
        congr 2
        funext i
        rw [Fin.cons_self_tail]
        exact h (extensionRows c i)
      · rw [refineCounts_eq_zero f (Fin.tail Q) (Q 0) c σ hs,
          refineCounts_eq_zero g (Fin.tail Q) (Q 0) c σ hs]


open scoped Classical in
/-- One BKR refinement step driven directly by the fixed full query table. -/
noncomputable def refineQueryTable {n : Nat}
    (T : (Fin (n + 1) → Fin 3) → ℚ)
    (c : (Fin n → SignType) → ℚ) (σ : Fin (n + 1) → SignType) : ℚ :=
  if h : 0 < c (Fin.tail σ) then
    (((fullMatrix (Fin (n + 1))).submatrix (extensionRows c)
      (fun a : {τ // 0 < c τ} × SignType =>
        Fin.cons (α := fun _ => SignType) a.2 a.1.val))⁻¹ *ᵥ
      (fun i => T (extensionRows c i)))
      (⟨Fin.tail σ, h⟩, σ 0)
  else 0

/-- BKR sign determination expressed solely as a function of the finite table
of all exponent-`0,1,2` queries. -/
noncomputable def determineSignsFromQueryTable :
    {n : Nat} → ((Fin n → Fin 3) → ℚ) → (Fin n → SignType) → ℚ
  | 0, T, _ => T (fun j => Fin.elim0 j)
  | _n + 1, T, σ =>
      refineQueryTable T
        (determineSignsFromQueryTable (fun e => T (Fin.cons 0 e))) σ

/-- Feeding the table of actual full polynomial queries to the table-driven
procedure recovers TauCeti's adaptive BKR procedure exactly. -/
theorem determineSignsFromQueryTable_eq {n : Nat} (Q : Fin n → R[X])
    (query : R[X] → ℚ) (σ : Fin n → SignType) :
    determineSignsFromQueryTable
        (fun e => query (∏ j, (Q j) ^ (e j).val)) σ =
      determineSigns query n Q σ := by
  induction n with
  | zero =>
      simp [determineSignsFromQueryTable]
  | succ n ih =>
      rw [determineSigns_succ]
      simp only [determineSignsFromQueryTable]
      have hc :
          determineSignsFromQueryTable
              (fun e => query (∏ j, (Fin.tail Q j) ^ (e j).val)) =
            determineSigns query n (Fin.tail Q) := by
        funext τ
        exact ih (Fin.tail Q) τ
      have htable :
          (fun e : Fin n → Fin 3 =>
              query (∏ j, (Q j) ^ ((Fin.cons (α := fun _ => Fin 3) (0 : Fin 3) e) j).val)) =
            (fun e => query (∏ j, (Fin.tail Q j) ^ (e j).val)) := by
        funext e
        simp [Fin.prod_univ_succ, Fin.tail_def]
      rw [htable, hc]
      let c := determineSigns query n (Fin.tail Q)
      change refineQueryTable
          (fun e => query (∏ j, (Q j) ^ (e j).val)) c σ =
        refineCounts query (Fin.tail Q) (Q 0) c σ
      by_cases hs : 0 < c (Fin.tail σ)
      · rw [← Fin.cons_self_tail σ,
          refineCounts_cons query (Fin.tail Q) (Q 0) c (Fin.tail σ) hs (σ 0)]
        simp [refineQueryTable, hs, Fin.cons_self_tail]
      · rw [refineCounts_eq_zero query (Fin.tail Q) (Q 0) c σ hs]
        simp [refineQueryTable, hs]


section Ordered

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Realization of a sign word at a root is exactly positivity of the
table-driven BKR count.  The right side mentions only the fixed finite table
of full Tarski queries. -/
theorem rootSignRealized_iff_queryTable_pos {n : Nat}
    (p : K[X]) (hp : p ≠ 0) (Q : Fin n → K[X])
    (σ : Fin n → SignType) :
    (∃ x, p.eval x = 0 ∧ ∀ j, SignType.sign ((Q j).eval x) = σ j) ↔
      0 < determineSignsFromQueryTable
        (fun e => (Polynomial.tarskiQuery p
          (∏ j, (Q j) ^ (e j).val) : ℚ)) σ := by
  have heq := determineSignsFromQueryTable_eq Q
    (fun q => (Polynomial.tarskiQuery p q : ℚ)) σ
  rw [heq]
  exact (determineSigns_tarskiQuery_pos_iff p hp Q σ).symm

end Ordered

end

end RV.Extensions.RQC.Arithmetic.QE
