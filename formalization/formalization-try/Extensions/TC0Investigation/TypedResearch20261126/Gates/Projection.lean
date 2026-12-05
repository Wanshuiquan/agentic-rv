module

public import Extensions.TC0Investigation.TypedResearch20261126.Gates.Compiler

@[expose] public section

namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Gates

open RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
open BoolFormula (size height)

variable {Atom : Type u}

theorem weightCoefficient_le (φ : BoolFormula Atom) :
    weightCoefficient φ ≤ 28 * size φ * 4 ^ height φ := by
  have combine :
      ∀ (lhs rhs : BoolFormula Atom) (k : Nat),
        weightCoefficient lhs ≤ 28 * size lhs * 4 ^ height lhs →
        weightCoefficient rhs ≤ 28 * size rhs * 4 ^ height rhs →
        k ≤ 112 * 4 ^ max (height lhs) (height rhs) →
        weightCoefficient lhs + 4 * weightCoefficient rhs + k ≤
          28 * (1 + size lhs + size rhs) *
            4 ^ (1 + max (height lhs) (height rhs)) := by
    intro lhs rhs k ihL ihR hk
    let P : Nat := 4 ^ max (height lhs) (height rhs)
    have hpowL : 4 ^ height lhs ≤ P := by
      change 4 ^ height lhs ≤ 4 ^ max (height lhs) (height rhs)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_max_left _ _)
    have hpowR : 4 ^ height rhs ≤ P := by
      change 4 ^ height rhs ≤ 4 ^ max (height lhs) (height rhs)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_max_right _ _)
    have hL : weightCoefficient lhs ≤ 28 * size lhs * P := by
      calc
        weightCoefficient lhs ≤ 28 * size lhs * 4 ^ height lhs := ihL
        _ ≤ 28 * size lhs * P := Nat.mul_le_mul le_rfl hpowL
    have hR : weightCoefficient rhs ≤ 28 * size rhs * P := by
      calc
        weightCoefficient rhs ≤ 28 * size rhs * 4 ^ height rhs := ihR
        _ ≤ 28 * size rhs * P := Nat.mul_le_mul le_rfl hpowR
    have hk' : k ≤ 112 * P := by simpa [P] using hk
    have h4R : 4 * weightCoefficient rhs ≤ 112 * size rhs * P := by
      calc
        4 * weightCoefficient rhs ≤ 4 * (28 * size rhs * P) :=
          Nat.mul_le_mul le_rfl hR
        _ = 112 * size rhs * P := by ring
    have hSL : 28 * size lhs * P ≤ 112 * size lhs * P := by
      calc
        28 * size lhs * P = 28 * (size lhs * P) := by ring
        _ ≤ 112 * (size lhs * P) :=
          Nat.mul_le_mul (by norm_num : 28 ≤ 112) le_rfl
        _ = 112 * size lhs * P := by ring
    calc
      weightCoefficient lhs + 4 * weightCoefficient rhs + k ≤
          28 * size lhs * P + 112 * size rhs * P + k := by
        exact Nat.add_le_add (Nat.add_le_add hL h4R) le_rfl
      _ ≤ 112 * size lhs * P + 112 * size rhs * P + 112 * P := by
        exact Nat.add_le_add (Nat.add_le_add hSL le_rfl) hk'
      _ = 28 * (1 + size lhs + size rhs) *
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
      have hk : 28 ≤ 112 * 4 ^ max (height lhs) (height rhs) := by
        calc
          28 = 28 * 1 := by ring
          _ ≤ 112 * 4 ^ max (height lhs) (height rhs) :=
            Nat.mul_le_mul (by norm_num : 28 ≤ 112) hP
      simpa [weightCoefficient, size, height] using
        combine lhs rhs 28 ihL ihR hk
  | or lhs rhs ihL ihR =>
      have hP : 1 ≤ 4 ^ max (height lhs) (height rhs) := by
        have hpos : 0 < 4 ^ max (height lhs) (height rhs) := by positivity
        omega
      have hk : 22 ≤ 112 * 4 ^ max (height lhs) (height rhs) := by
        calc
          22 = 22 * 1 := by ring
          _ ≤ 112 * 4 ^ max (height lhs) (height rhs) :=
            Nat.mul_le_mul (by norm_num : 22 ≤ 112) hP
      simpa [weightCoefficient, size, height] using
        combine lhs rhs 22 ihL ihR hk

/-- Two alternate leaf encodings have identical lengths. -/
theorem pushWord_bits_length (w : Int) (hw : 0<w) (heven : w%2=0) :
    (weightBits (pushWord w false)).length = (weightBits (pushWord w true)).length := by
  have hfalse := weightBits_length_twice (pushWord w false)
    (compile_weights (fun _ : Unit => false) (.lit ()) w hw heven)
  have htrue := weightBits_length_twice (pushWord w true)
    (compile_weights (fun _ : Unit => true) (.lit ()) w hw heven)
  have hs₀ : (pushWord w false).sum = 16*w+4 := by simp [pushWord]; ring
  have hs₁ : (pushWord w true).sum = 16*w+4 := by simp [pushWord]; ring
  rw [hs₀] at hfalse
  rw [hs₁] at htrue
  omega

/-- A fixed output template whose bits each depend on at most one input atom. -/
def bitProjection : BoolFormula Atom → Int → List (SymbolicBit Atom)
  | .lit atom, w => selectZip atom (weightBits (pushWord w false)) (weightBits (pushWord w true))
  | .and lhs rhs, w => bitProjection lhs w ++ bitProjection rhs (4*w) ++
      (weightBits (andWord w)).map SymbolicBit.constBool
  | .or lhs rhs, w => bitProjection lhs w ++ bitProjection rhs (4*w) ++
      (weightBits (orWord w)).map SymbolicBit.constBool

theorem eval_bitProjection (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) (hw : 0<w) (heven : w%2=0) :
    (bitProjection φ w).map (SymbolicBit.eval valuation) = weightBits (compile valuation φ w) := by
  induction φ generalizing w with
  | lit atom =>
      rw [bitProjection,eval_selectZip valuation atom (pushWord_bits_length w hw heven)]
      cases h : valuation atom <;> simp [compile,h]
  | and lhs rhs ihL ihR =>
      rw [bitProjection,List.map_append,List.map_append,ihL w hw heven,
        ihR (4*w) (by omega) (by omega),map_eval_const,compile,weightBits_append,weightBits_append]
  | or lhs rhs ihL ihR =>
      rw [bitProjection,List.map_append,List.map_append,ihL w hw heven,
        ihR (4*w) (by omega) (by omega),map_eval_const,compile,weightBits_append,weightBits_append]

theorem compile_bits_length_twice (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) (hw : 0<w) (heven : w%2=0) :
    2*((weightBits (compile valuation φ w)).length : Int) =
      (weightCoefficient φ : Int)*w+4*φ.size := by
  rw [weightBits_length_twice _ (compile_weights valuation φ w hw heven),compile_sum]

theorem compile_bits_length_independent (v₁ v₂ : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) (hw : 0<w) (heven : w%2=0) :
    (weightBits (compile v₁ φ w)).length = (weightBits (compile v₂ φ w)).length := by
  have h₁ := compile_bits_length_twice v₁ φ w hw heven
  have h₂ := compile_bits_length_twice v₂ φ w hw heven
  omega

end RV.Extensions.TC0Investigation.TypedResearch20261126.Gates
