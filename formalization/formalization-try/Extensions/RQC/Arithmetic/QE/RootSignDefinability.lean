module

public import Extensions.RQC.Arithmetic.QE.BKR
public import Extensions.RQC.Arithmetic.ParameterQuery.TarskiQuery

@[expose] public section

/-!
# Quantifier-free definability of sign words at parameterized roots

The BKR procedure reduces realization of a sign word to a fixed finite table
of Tarski queries.  Each query has a uniform degree bound, and the rational
parameter fiber theorem makes every prescribed query value quantifier-free
definable.  The finite-fiber compiler therefore produces a quantifier-free
formula for root-sign realization.
-/

namespace RV.Extensions.RQC.Arithmetic.QE

open Polynomial
open scoped BigOperators

noncomputable section

variable {σ : Vocabulary} {V : Type} {n : Nat}

/-- A prescribed sign word is realized at a root of the specialized root
polynomial. -/
def RootSignRealized
    (P : Polynomial (MvPolynomial V ℚ))
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (word : Fin n → SignType) (ν : V → ℝ) : Prop :=
  ∃ x, (specialize ν P).eval x = 0 ∧
    ∀ j, SignType.sign ((specialize ν (Q j)).eval x) = word j

/-- Root-sign realization, guarded by nonzero specialization of the root
polynomial, is definable in the original rational-coefficient QF syntax. -/
theorem qfDefinable_nonzero_and_rootSignRealized
    (P : Polynomial (MvPolynomial V ℚ))
    (Q : Fin n → Polynomial (MvPolynomial V ℚ))
    (word : Fin n → SignType) :
    QFDefinable σ (fun ν => specialize ν P ≠ 0 ∧
      RootSignRealized P Q word ν) := by
  let E := Fin n → Fin 3
  let queryPolynomial : E → Polynomial (MvPolynomial V ℚ) := fun e =>
    ∏ j, (Q j) ^ (e j).val
  let queryValue : E → (V → ℝ) → ℤ := fun e ν =>
    Polynomial.tarskiQuery (specialize ν P)
      (specialize ν (queryPolynomial e))
  let values : E → Finset ℤ := fun _ =>
    Finset.Icc (-(P.natDegree : ℤ)) (P.natDegree : ℤ)
  have hvalues : ∀ e ν, queryValue e ν ∈ values e := by
    intro e ν
    have hq := Polynomial.tarskiQuery_mem_Icc_natDegree
      (specialize ν P) (specialize ν (queryPolynomial e))
    have hdeg : (specialize ν P).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_map_le
    simp only [values, Finset.mem_Icc]
    constructor
    · exact le_trans (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hdeg))) hq.1
    · exact le_trans hq.2 (by exact_mod_cast hdeg)
  have hfiber : ∀ e c, c ∈ values e →
      QFDefinable σ (fun ν => queryValue e ν = c) := by
    intro e c _
    exact ParameterQuery.qfDefinable_tarskiQuery_map_eq P (queryPolynomial e) c
  let condition : (E → ℤ) → Prop := fun table =>
    0 < determineSignsFromQueryTable (fun e => (table e : ℚ)) word
  have htable : QFDefinable σ (fun ν =>
      condition (fun e => queryValue e ν)) :=
    QFDefinable.of_finite_fibers queryValue values hvalues hfiber condition
  have hnonzero := (QFDefinable.specialize_zero (σ := σ) P).not
  refine (hnonzero.and htable).congr ?_
  intro ν
  dsimp only [condition, queryValue, queryPolynomial, RootSignRealized]
  have hqueryMap :
      (fun e : Fin n → Fin 3 =>
        (Polynomial.tarskiQuery (specialize ν P)
          (specialize ν (∏ j, (Q j) ^ (e j).val)) : ℚ)) =
      (fun e =>
        (Polynomial.tarskiQuery (specialize ν P)
          (∏ j, (specialize ν (Q j)) ^ (e j).val) : ℚ)) := by
    funext e
    congr 2
    simp [specialize, Polynomial.map_prod]
  rw [hqueryMap]
  constructor
  · rintro ⟨hP, htablePos⟩
    exact ⟨hP, (rootSignRealized_iff_queryTable_pos
      (specialize ν P) hP (fun j => specialize ν (Q j)) word).mpr htablePos⟩
  · rintro ⟨hP, hroot⟩
    exact ⟨hP, (rootSignRealized_iff_queryTable_pos
      (specialize ν P) hP (fun j => specialize ν (Q j)) word).mp hroot⟩

end

end RV.Extensions.RQC.Arithmetic.QE
