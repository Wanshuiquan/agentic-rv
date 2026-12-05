module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.GateGadgets

@[expose] public section

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

lemma abs_mod8 (x a : Int) (ha : a % 8 = 0)
    (hx : x % 8 = 3 ∨ x % 8 = 5) :
    (|x - a|) % 8 = 3 ∨ (|x - a|) % 8 = 5 := by
  rcases hx with hx | hx
  · rcases (show a ≤ x ∨ x < a by omega) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      left
      omega
    · rw [abs_of_neg (sub_neg.mpr hlt)]
      right
      omega
  · rcases (show a ≤ x ∨ x < a by omega) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      right
      omega
    · rw [abs_of_neg (sub_neg.mpr hlt)]
      left
      omega

lemma ne_succ_of_mod8 (x a : Int) (ha : a % 8 = 0)
    (hx : x % 8 = 3 ∨ x % 8 = 5) : x ≠ a + 1 := by
  intro h
  rcases hx with hx | hx <;> omega

theorem noBadFold_of_mod8 (weights : List Int) (x : Int)
    (hweights : ∀ a, a ∈ weights → a % 8 = 0)
    (hx : x % 8 = 3 ∨ x % 8 = 5) :
    noBadFold x weights ∧
      (foldAbs weights x % 8 = 3 ∨ foldAbs weights x % 8 = 5) := by
  induction weights generalizing x with
  | nil =>
      change True ∧ (x % 8 = 3 ∨ x % 8 = 5)
      exact ⟨trivial, hx⟩
  | cons a as ih =>
      have ha : a % 8 = 0 := hweights a (by simp)
      have htail : ∀ y, y ∈ as → y % 8 = 0 := by
        intro y hy
        exact hweights y (by simp [hy])
      have hx' : (|x - a|) % 8 = 3 ∨ (|x - a|) % 8 = 5 :=
        abs_mod8 x a ha hx
      have ih' := ih (|x - a|) htail hx'
      change (x ≠ a + 1 ∧ noBadFold (|x - a|) as) ∧
        (foldAbs as (|x - a|) % 8 = 3 ∨
         foldAbs as (|x - a|) % 8 = 5)
      exact ⟨⟨ne_succ_of_mod8 x a ha hx, ih'.1⟩, ih'.2⟩

theorem noBadFold_append (x : Int) (l₁ l₂ : List Int) :
    noBadFold x (l₁ ++ l₂) ↔
      noBadFold x l₁ ∧ noBadFold (foldAbs l₁ x) l₂ := by
  induction l₁ generalizing x with
  | nil =>
      change noBadFold x l₂ ↔ True ∧ noBadFold x l₂
      simp
  | cons a t ih =>
      have ih' := ih (|x - a|)
      change (x ≠ a + 1 ∧ noBadFold (|x - a|) (t ++ l₂)) ↔
        ((x ≠ a + 1 ∧ noBadFold (|x - a|) t) ∧
          noBadFold (foldAbs t (|x - a|)) l₂)
      rw [ih']
      constructor
      · intro h
        exact And.intro (And.intro h.1 h.2.1) h.2.2
      · intro h
        exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem safe_initialize : noBadFold 1 [4] ∧ foldAbs [4] 1 = 3 := by
  constructor
  · change 1 ≠ 4 + 1 ∧ True
    exact ⟨by norm_num, trivial⟩
  · change |1 - 4| = 3
    norm_num

theorem finaltest (b : Bool) (B : Int) (hB8 : B % 8 = 0) (hB : 8 ≤ B) :
    noBadFold (3 + (if b then B else 0)) [B + 4] ∧
      (foldAbs [B + 4] (3 + (if b then B else 0)) = 1 ↔ b = true) := by
  cases b
  · have hsafe : noBadFold 3 [B + 4] := by
      change 3 ≠ (B + 4) + 1 ∧ True
      exact ⟨by omega, trivial⟩
    have hfold : foldAbs [B + 4] 3 = B + 1 := by
      change |3 - (B + 4)| = B + 1
      rw [abs_of_neg (by omega : 3 - (B + 4) < 0)]
      ring
    have hiff : (foldAbs [B + 4] 3 = 1 ↔ False) := by
      rw [hfold]
      constructor
      · intro h
        omega
      · intro h
        cases h
    simpa using And.intro hsafe hiff
  · have hsafe : noBadFold (3 + B) [B + 4] := by
      change 3 + B ≠ (B + 4) + 1 ∧ True
      exact ⟨by omega, trivial⟩
    have hfold : foldAbs [B + 4] (3 + B) = 1 := by
      change |(3 + B) - (B + 4)| = 1
      have h : (3 + B) - (B + 4) = -1 := by ring
      rw [h]
      norm_num
    have hiff : (foldAbs [B + 4] (3 + B) = 1 ↔ True) := by
      rw [hfold]
      simp
    simpa using And.intro hsafe hiff

end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
