module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicStructure
public import Extensions.UniformTC0.Routes.Formula.DyadicNormalizedFOBounds
public import Extensions.UniformTC0.Model.Timed.DyadicWidth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized

open Model
open RV.Extensions

noncomputable section

variable {σ : Vocabulary} {n : Nat}

structure Bounds (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) where
  depth : Nat
  exponent : Nat
  coefficient : Nat
  coefficient_pos : 0 < coefficient
  bound : ∀ k,
    (DyadicNormalizedFO.totalTree order φ k).depth ≤ depth ∧
    (DyadicNormalizedFO.totalTree order φ k).size ≤
      coefficient * (Layout.width σ n k + 1) ^ exponent

theorem bounds_nonempty (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) : Nonempty (Bounds order φ) := by
  obtain ⟨d,e,c,hc,h⟩ := DyadicNormalizedFO.totalTree_fixed_bounds order φ
  exact ⟨⟨d,e,c,hc,h⟩⟩

/-- One tuple of numerical bounds, fixed with the source formula. -/
def bounds (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) : Bounds order φ :=
  Classical.choice (bounds_nonempty order φ)

/-- Explicit polynomial source-size allowance. -/
def sizeAllowance (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) : Nat :=
  (bounds order φ).coefficient *
    (Layout.width σ n k + 1) ^ (bounds order φ).exponent

/-- The radix exponent `A + B*k`, with formula-fixed `A,B`. -/
def radixExponent (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) : Nat :=
  (Nat.log 2 ((bounds order φ).coefficient + 1) + 1) +
    (bounds order φ).exponent * (Model.Timed.widthOffset σ n + 1) +
    (3 * (bounds order φ).exponent) * k

/-- Power-of-two global radix computable directly from the normalized level. -/
def radix (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) : Nat :=
  2 ^ radixExponent order φ k

private theorem coefficient_le_pow (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    (bounds order φ).coefficient + 1 ≤
      2 ^ (Nat.log 2 ((bounds order φ).coefficient + 1) + 1) := by
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by omega)
    ((bounds order φ).coefficient + 1))

private theorem width_succ_le_pow (k : Nat) :
    Layout.width σ n k + 1 ≤
      2 ^ (Model.Timed.widthOffset σ n + k * 3 + 1) := by
  rw [Model.Timed.width_eq_pow]
  let x := Model.Timed.widthOffset σ n + k * 3
  have hp : 0 < 2 ^ x := pow_pos (by omega) _
  calc
    2 ^ x + 1 ≤ 2 ^ x + 2 ^ x := by omega
    _ = 2 ^ (x + 1) := by rw [pow_succ]; ring


/-- The affine-exponent radix dominates the complete source-size allowance. -/
theorem allowance_succ_le_radix
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    sizeAllowance order φ k + 1 ≤ radix order φ k := by
  let c := (bounds order φ).coefficient
  let e := (bounds order φ).exponent
  let o := Model.Timed.widthOffset σ n
  let W := Layout.width σ n k
  have hc := coefficient_le_pow order φ
  have hw := width_succ_le_pow (σ := σ) (n := n) k
  have hwe : (W + 1) ^ e ≤ 2 ^ ((o + k * 3 + 1) * e) := by
    have := Nat.pow_le_pow_left hw e
    simpa [← pow_mul] using this
  calc
    sizeAllowance order φ k + 1 = c * (W + 1) ^ e + 1 := rfl
    _ ≤ (c + 1) * (W + 1) ^ e := by
      have hp : 1 ≤ (W + 1) ^ e := Nat.one_le_pow e (W+1) (by omega)
      nlinarith
    _ ≤ 2 ^ (Nat.log 2 (c + 1) + 1) * 2 ^ ((o + k * 3 + 1) * e) :=
      Nat.mul_le_mul hc hwe
    _ = radix order φ k := by
      simp only [radix, radixExponent, ← pow_add]
      congr 1
      ring

theorem source_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (DyadicNormalizedFO.totalTree order φ k).size ≤ sizeAllowance order φ k :=
  ((bounds order φ).bound k).2

theorem source_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (DyadicNormalizedFO.totalTree order φ k).depth ≤ (bounds order φ).depth :=
  ((bounds order φ).bound k).1

/-- The normalized circuit with a formula-fixed depth and affine-exponent
power-of-two radix. -/
def circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) : IndexedCircuit (Layout.width σ n k) :=
  let T := DyadicNormalizedFO.totalTree order φ k
  (FixedDyadicCompiler.compileAt (radix order φ k) (sizeAllowance order φ k)
    (allowance_succ_le_radix order φ k) (bounds order φ).depth T
    (source_size_le order φ k) (source_depth_le order φ k)).toCircuit

@[simp] theorem circuit_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).gateCount =
      (radix order φ k) ^ ((bounds order φ).depth + 1) := by simp [circuit, FixedDyadicCompiler.budget]

/-- The fixed-layout normalized circuit is structurally well formed. -/
@[simp] theorem circuit_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).WellFormed := by
  unfold circuit
  exact FixedDyadicCompiler.compileAt_wellFormed _ _ _ _ _ _ _

/-- Its graph depth is bounded by one formula-fixed constant. -/
theorem circuit_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (circuit order φ k).DepthAtMost (bounds order φ).depth := by
  unfold circuit
  exact FixedDyadicCompiler.compileAt_depthAtMost _ _ _ _ _ _ _

/-- Exact original normalized real-FO semantics. -/
theorem circuit_accepts_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat)
    (input : Fin (Layout.width σ n k) → Bool) :
    (circuit order φ k).Accepts input ↔ NRA.NormalizedFOAccepts order φ k input := by
  rw [circuit, FixedDyadicCompiler.accepts_compileAt]
  rw [← DyadicTreeCompiler.accepts_compile]
  exact DyadicNormalizedFO.circuit_accepts_iff order φ k input

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicNormalized
