module

public import Extensions.UniformTC0.LIA.NormalForm

@[expose] public section

/-!
# One exact Presburger elimination step

For a positive fixed modulus, the least integer at least `a` in the residue
class of `r` is `a + (r-a) % m`.  Thus an existentially quantified congruence
inside a closed interval reduces to one quantifier-free inequality.
-/

namespace RV.Extensions.UniformTC0.LIA

/-- Eliminate one integer witness constrained by one congruence and two bounds. -/
theorem exists_dvd_between_iff {m r a b : Int} (hm : 0 < m) :
    (∃ x : Int, m ∣ x - r ∧ a ≤ x ∧ x ≤ b) ↔
      a + (r - a) % m ≤ b := by
  constructor
  · rintro ⟨x, hxdiv, hax, hxb⟩
    have hxmod : (x - r) % m = 0 := Int.dvd_iff_emod_eq_zero.mp hxdiv
    have hmod : (x - a) % m = (r - a) % m := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rw [show (x - a) - (r - a) = x - r by ring]
      exact hxmod
    have hle : (r - a) % m ≤ x - a := by
      rw [← hmod]
      have hxa : 0 ≤ x - a := by omega
      by_cases hlt : x - a < m
      · rw [Int.emod_eq_of_lt hxa hlt]
      · exact (Int.emod_lt_of_pos (x - a) hm).le.trans (by omega)
    omega
  · intro hab
    refine ⟨a + (r - a) % m, ?_, ?_, hab⟩
    · have hdvd : m ∣ (r - a) % m - (r - a) := by
        rw [Int.dvd_iff_emod_eq_zero]
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        simp
      have hrel : (a + (r - a) % m) - r =
          (r - a) % m - (r - a) := by
        ring
      rw [hrel]
      exact hdvd
    · have hnonneg : 0 ≤ (r - a) % m :=
        Int.emod_nonneg (r - a) (ne_of_gt hm)
      omega

end RV.Extensions.UniformTC0.LIA
