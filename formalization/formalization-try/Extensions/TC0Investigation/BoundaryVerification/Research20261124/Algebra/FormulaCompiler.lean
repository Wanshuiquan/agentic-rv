module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.Safety

@[expose] public section

/-!
# Compiling Boolean formulas to absolute-value folds

The syntax of a formula is fixed; only its leaf valuation varies.  This is the
form needed for a nonuniform projection reduction.  Every leaf block has the
same total weight for either Boolean value.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

/-- Fan-in-two monotone syntax.  Negated input variables can be represented by
distinct atoms whose valuation supplies the complemented bit. -/
inductive BoolFormula (Atom : Type u) where
  | lit : Atom → BoolFormula Atom
  | and : BoolFormula Atom → BoolFormula Atom → BoolFormula Atom
  | or : BoolFormula Atom → BoolFormula Atom → BoolFormula Atom

namespace BoolFormula

variable {Atom : Type u}

/-- Boolean semantics under a valuation of the leaves. -/
def eval (valuation : Atom → Bool) : BoolFormula Atom → Bool
  | .lit a => valuation a
  | .and lhs rhs => eval valuation lhs && eval valuation rhs
  | .or lhs rhs => eval valuation lhs || eval valuation rhs

/-- Compile at slot width `w`.  The right child is placed four slots above
the left child before the parent gate contracts the two payloads. -/
def compile (valuation : Atom → Bool) : BoolFormula Atom → Int → List Int
  | .lit a, w =>
      if valuation a then [3*w, 5*w] else [4*w, 4*w]
  | .and lhs rhs, w =>
      compile valuation lhs w ++ compile valuation rhs (4*w) ++
        [w, 4*w, 3*w]
  | .or lhs rhs, w =>
      compile valuation lhs w ++ compile valuation rhs (4*w) ++
        [3*w, 7*w, w, 3*w]

/-- Number of fold instructions.  This does not depend on the valuation. -/
def instructionCount : BoolFormula Atom → Nat
  | .lit _ => 2
  | .and lhs rhs => instructionCount lhs + instructionCount rhs + 3
  | .or lhs rhs => instructionCount lhs + instructionCount rhs + 4

/-- Coefficient of the total weight when the root slot has width one. -/
def weightCoefficient : BoolFormula Atom → Nat
  | .lit _ => 8
  | .and lhs rhs =>
      weightCoefficient lhs + 4 * weightCoefficient rhs + 8
  | .or lhs rhs =>
      weightCoefficient lhs + 4 * weightCoefficient rhs + 14

/-- Ordinary tree size. -/
def size : BoolFormula Atom → Nat
  | .lit _ => 1
  | .and lhs rhs => 1 + size lhs + size rhs
  | .or lhs rhs => 1 + size lhs + size rhs

/-- Root-to-leaf gate height. -/
def height : BoolFormula Atom → Nat
  | .lit _ => 0
  | .and lhs rhs => 1 + max (height lhs) (height rhs)
  | .or lhs rhs => 1 + max (height lhs) (height rhs)

theorem foldAbs_append (xs ys : List Int) (r : Int) :
    foldAbs (xs ++ ys) r = foldAbs ys (foldAbs xs r) := by
  simp [foldAbs, List.foldl_append]

/-- Exact compiler semantics.  The residual `r` stays in the low slot and the
formula value is returned as either zero or `2*w`. -/
theorem foldAbs_compile (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w r : Int) (hr : 0 ≤ r) (hrw : r ≤ w) :
    foldAbs (compile valuation φ w) r =
      r + (if eval valuation φ then 2*w else 0) := by
  induction φ generalizing w r with
  | lit a =>
      change
        foldAbs (if valuation a then [3*w, 5*w] else [4*w, 4*w]) r =
          r + (if valuation a then 2*w else 0)
      exact fixed_budget_push w r (valuation a) hr hrw
  | and lhs rhs ihL ihR =>
      let b := eval valuation lhs
      let c := eval valuation rhs
      have hw : 0 ≤ w := hr.trans hrw
      have hx0 : 0 ≤ r + (if b then 2*w else 0) := by
        cases b <;> simp <;> omega
      have hx4 : r + (if b then 2*w else 0) ≤ 4*w := by
        cases b <;> simp <;> omega
      rw [compile,
        foldAbs_append
          (compile valuation lhs w ++ compile valuation rhs (4*w))
          [w, 4*w, 3*w] r,
        foldAbs_append (compile valuation lhs w)
          (compile valuation rhs (4*w)) r,
        ihL w r hr hrw,
        ihR (4*w) (r + (if b then 2*w else 0)) hx0 hx4]
      rw [show (2 : Int) * (4*w) = 8*w by ring]
      simpa [eval, b, c] using spaced_and w r b c hr hrw
  | or lhs rhs ihL ihR =>
      let b := eval valuation lhs
      let c := eval valuation rhs
      have hw : 0 ≤ w := hr.trans hrw
      have hx0 : 0 ≤ r + (if b then 2*w else 0) := by
        cases b <;> simp <;> omega
      have hx4 : r + (if b then 2*w else 0) ≤ 4*w := by
        cases b <;> simp <;> omega
      rw [compile,
        foldAbs_append
          (compile valuation lhs w ++ compile valuation rhs (4*w))
          [3*w, 7*w, w, 3*w] r,
        foldAbs_append (compile valuation lhs w)
          (compile valuation rhs (4*w)) r,
        ihL w r hr hrw,
        ihR (4*w) (r + (if b then 2*w else 0)) hx0 hx4]
      rw [show (2 : Int) * (4*w) = 8*w by ring]
      simpa [eval, b, c] using spaced_or w r b c hr hrw

/-- The compiled fold never takes a sticky bad transition when the residual
has a three-unit margin inside its slot. -/
theorem noBadFold_compile (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w r : Int) (hr : 3 ≤ r) (hrw : r ≤ w - 3) :
    noBadFold r (compile valuation φ w) := by
  induction φ generalizing w r with
  | lit a =>
      exact fixed_budget_push_noBad w r (valuation a) hr hrw
  | and lhs rhs ihL ihR =>
      let b := eval valuation lhs
      let c := eval valuation rhs
      have hr0 : 0 ≤ r := by omega
      have hrle : r ≤ w := by omega
      have hw : 0 ≤ w := hr0.trans hrle
      have hLsem := foldAbs_compile valuation lhs w r hr0 hrle
      have hx3 : 3 ≤ r + (if b then 2*w else 0) := by
        cases b <;> simp <;> omega
      have hx4 : r + (if b then 2*w else 0) ≤ 4*w - 3 := by
        cases b <;> simp <;> omega
      have hRsafe := ihR (4*w) (r + (if b then 2*w else 0)) hx3 hx4
      have hRsem := foldAbs_compile valuation rhs (4*w)
        (r + (if b then 2*w else 0)) (by omega) (by omega)
      rw [compile,
        noBadFold_append r
          (compile valuation lhs w ++ compile valuation rhs (4*w))
          [w, 4*w, 3*w]]
      constructor
      · rw [noBadFold_append r (compile valuation lhs w)
          (compile valuation rhs (4*w))]
        constructor
        · exact ihL w r hr hrw
        · rw [hLsem]
          simpa [b] using hRsafe
      · rw [foldAbs_append, hLsem, hRsem]
        rw [show (2 : Int) * (4*w) = 8*w by ring]
        simpa [b, c] using spaced_and_noBad w r b c hr hrw
  | or lhs rhs ihL ihR =>
      let b := eval valuation lhs
      let c := eval valuation rhs
      have hr0 : 0 ≤ r := by omega
      have hrle : r ≤ w := by omega
      have hw : 0 ≤ w := hr0.trans hrle
      have hLsem := foldAbs_compile valuation lhs w r hr0 hrle
      have hx3 : 3 ≤ r + (if b then 2*w else 0) := by
        cases b <;> simp <;> omega
      have hx4 : r + (if b then 2*w else 0) ≤ 4*w - 3 := by
        cases b <;> simp <;> omega
      have hRsafe := ihR (4*w) (r + (if b then 2*w else 0)) hx3 hx4
      have hRsem := foldAbs_compile valuation rhs (4*w)
        (r + (if b then 2*w else 0)) (by omega) (by omega)
      rw [compile,
        noBadFold_append r
          (compile valuation lhs w ++ compile valuation rhs (4*w))
          [3*w, 7*w, w, 3*w]]
      constructor
      · rw [noBadFold_append r (compile valuation lhs w)
          (compile valuation rhs (4*w))]
        constructor
        · exact ihL w r hr hrw
        · rw [hLsem]
          simpa [b] using hRsafe
      · rw [foldAbs_append, hLsem, hRsem]
        rw [show (2 : Int) * (4*w) = 8*w by ring]
        simpa [b, c] using spaced_or_noBad w r b c hr hrw

private theorem positive_even_mul (w k : Int) (hw : 0 < w)
    (heven : w % 2 = 0) (hk : 0 < k) :
    0 < k*w ∧ (k*w) % 2 = 0 := by
  constructor
  · exact mul_pos hk hw
  · simp [Int.mul_emod, heven]

/-- At a positive even root scale, every instruction is a positive even
integer and hence is the weight of a unique zero-terminated unary run. -/
theorem compile_weights (valuation : Atom → Bool)
    (φ : BoolFormula Atom) (w : Int) (hw : 0 < w) (heven : w % 2 = 0) :
    ∀ a ∈ compile valuation φ w, 0 < a ∧ a % 2 = 0 := by
  induction φ generalizing w with
  | lit atom =>
      intro a ha
      cases h : valuation atom <;> simp [compile, h] at ha
      · rcases ha with rfl
        exact positive_even_mul w 4 hw heven (by norm_num)
      · rcases ha with rfl | rfl
        · exact positive_even_mul w 3 hw heven (by norm_num)
        · exact positive_even_mul w 5 hw heven (by norm_num)
  | and lhs rhs ihL ihR =>
      intro a ha
      simp only [compile, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact ihL w hw heven a ha
      · exact ihR (4*w) (mul_pos (by norm_num) hw)
          (by simp [Int.mul_emod, heven]) a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨hw, heven⟩
        · exact positive_even_mul w 4 hw heven (by norm_num)
        · exact positive_even_mul w 3 hw heven (by norm_num)
  | or lhs rhs ihL ihR =>
      intro a ha
      simp only [compile, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact ihL w hw heven a ha
      · exact ihR (4*w) (mul_pos (by norm_num) hw)
          (by simp [Int.mul_emod, heven]) a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact positive_even_mul w 3 hw heven (by norm_num)
        · exact positive_even_mul w 7 hw heven (by norm_num)
        · exact ⟨hw, heven⟩
        · exact positive_even_mul w 3 hw heven (by norm_num)

/-- The compiler layout has a valuation-independent instruction count. -/
theorem compile_length (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) :
    (compile valuation φ w).length = instructionCount φ := by
  induction φ generalizing w with
  | lit a => cases h : valuation a <;> simp [compile, instructionCount, h]
  | and lhs rhs ihL ihR =>
      simp [compile, instructionCount, ihL, ihR, Nat.add_assoc]
  | or lhs rhs ihL ihR =>
      simp [compile, instructionCount, ihL, ihR, Nat.add_assoc]

/-- More importantly for unary encoding, the sum of the weights is independent
of the valuation as well. -/
theorem compile_sum (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) :
    (compile valuation φ w).sum = (weightCoefficient φ : Int) * w := by
  induction φ generalizing w with
  | lit a =>
      simpa [compile, weightCoefficient] using
        fixed_budget_push_sum w (valuation a)
  | and lhs rhs ihL ihR =>
      simp only [compile, List.sum_append, ihL, ihR, List.sum_cons,
        List.sum_nil, weightCoefficient, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
  | or lhs rhs ihL ihR =>
      simp only [compile, List.sum_append, ihL, ihR, List.sum_cons,
        List.sum_nil, weightCoefficient, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      ring

/-- The unary weight budget is polynomial for polynomial-size,
logarithmic-height formula families. -/
theorem weightCoefficient_le (φ : BoolFormula Atom) :
    weightCoefficient φ ≤ 14 * size φ * 4 ^ height φ := by
  have combine :
      ∀ (lhs rhs : BoolFormula Atom) (k : Nat),
        weightCoefficient lhs ≤ 14 * size lhs * 4 ^ height lhs →
        weightCoefficient rhs ≤ 14 * size rhs * 4 ^ height rhs →
        k ≤ 56 * 4 ^ max (height lhs) (height rhs) →
        weightCoefficient lhs + 4 * weightCoefficient rhs + k ≤
          14 * (1 + size lhs + size rhs) *
            4 ^ (1 + max (height lhs) (height rhs)) := by
    intro lhs rhs k ihL ihR hk
    let P : Nat := 4 ^ max (height lhs) (height rhs)
    have hpowL : 4 ^ height lhs ≤ P := by
      change 4 ^ height lhs ≤ 4 ^ max (height lhs) (height rhs)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_max_left _ _)
    have hpowR : 4 ^ height rhs ≤ P := by
      change 4 ^ height rhs ≤ 4 ^ max (height lhs) (height rhs)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_max_right _ _)
    have hL : weightCoefficient lhs ≤ 14 * size lhs * P := by
      calc
        weightCoefficient lhs ≤ 14 * size lhs * 4 ^ height lhs := ihL
        _ ≤ 14 * size lhs * P := Nat.mul_le_mul le_rfl hpowL
    have hR : weightCoefficient rhs ≤ 14 * size rhs * P := by
      calc
        weightCoefficient rhs ≤ 14 * size rhs * 4 ^ height rhs := ihR
        _ ≤ 14 * size rhs * P := Nat.mul_le_mul le_rfl hpowR
    have hk' : k ≤ 56 * P := by simpa [P] using hk
    have h4R : 4 * weightCoefficient rhs ≤ 56 * size rhs * P := by
      calc
        4 * weightCoefficient rhs ≤ 4 * (14 * size rhs * P) :=
          Nat.mul_le_mul le_rfl hR
        _ = 56 * size rhs * P := by ring
    have hSL : 14 * size lhs * P ≤ 56 * size lhs * P := by
      calc
        14 * size lhs * P = 14 * (size lhs * P) := by ring
        _ ≤ 56 * (size lhs * P) :=
          Nat.mul_le_mul (by norm_num : 14 ≤ 56) le_rfl
        _ = 56 * size lhs * P := by ring
    calc
      weightCoefficient lhs + 4 * weightCoefficient rhs + k ≤
          14 * size lhs * P + 56 * size rhs * P + k := by
        exact Nat.add_le_add (Nat.add_le_add hL h4R) le_rfl
      _ ≤ 56 * size lhs * P + 56 * size rhs * P + 56 * P := by
        exact Nat.add_le_add (Nat.add_le_add hSL le_rfl) hk'
      _ = 14 * (1 + size lhs + size rhs) *
          4 ^ (1 + max (height lhs) (height rhs)) := by
        rw [show 1 + max (height lhs) (height rhs) =
          max (height lhs) (height rhs) + 1 by omega, pow_succ]
        dsimp [P]
        ring
  induction φ with
  | lit atom => norm_num [weightCoefficient, size, height]
  | and lhs rhs ihL ihR =>
      have hP : 1 ≤ 4 ^ max (height lhs) (height rhs) := by
        have hpos : 0 < 4 ^ max (height lhs) (height rhs) := by positivity
        omega
      have hk : 8 ≤ 56 * 4 ^ max (height lhs) (height rhs) := by
        calc
          8 = 8 * 1 := by ring
          _ ≤ 56 * 4 ^ max (height lhs) (height rhs) :=
            Nat.mul_le_mul (by norm_num : 8 ≤ 56) hP
      simpa [weightCoefficient, size, height] using
        combine lhs rhs 8 ihL ihR hk
  | or lhs rhs ihL ihR =>
      have hP : 1 ≤ 4 ^ max (height lhs) (height rhs) := by
        have hpos : 0 < 4 ^ max (height lhs) (height rhs) := by positivity
        omega
      have hk : 14 ≤ 56 * 4 ^ max (height lhs) (height rhs) := by
        calc
          14 = 14 * 1 := by ring
          _ ≤ 56 * 4 ^ max (height lhs) (height rhs) :=
            Nat.mul_le_mul (by norm_num : 14 ≤ 56) hP
      simpa [weightCoefficient, size, height] using
        combine lhs rhs 14 ihL ihR hk

end BoolFormula

end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
