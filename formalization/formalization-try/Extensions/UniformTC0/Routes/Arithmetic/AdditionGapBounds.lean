module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapSemantics

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapBounds
open RV.Extensions ThresholdCircuit
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open AdditionGapDescriptor AdditionGapDescriptorQuery
noncomputable section

/-- A formula-size majorant for the fixed-fuel padded carry-lookahead source. -/
def sourceBudget (cap : Nat) : Nat := (2 + paddedGateCount cap) ^ 16

theorem one_le_power (x fuel : Nat) : 1 ≤ (2+x)^fuel := by
  have h : 0 < (2+x)^fuel := pow_pos (by omega) _
  omega

/-- The direct source contributes no depth, so unrolling `fuel` layers has
depth at most `fuel`. -/
theorem depth_realize_direct {a b cap fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) :
    (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) (.gate fuel g)).depth ≤ fuel := by
  induction fuel generalizing g with
  | zero =>
      simp only [AdditionGapDescriptor.realize]
      split <;> simp [directSystem,directLeaf,ThresholdCircuit.depth]
  | succ fuel ih =>
      simp only [AdditionGapDescriptor.realize]
      split
      next i => simp [directSystem,directLeaf,ThresholdCircuit.depth]
      next value => simp [ThresholdCircuit.depth]
      next =>
        simp only [ThresholdCircuit.depth]
        simpa [Nat.add_comm] using Nat.succ_le_succ (ih (negChild a b g))
      next cutoff =>
        simp only [ThresholdCircuit.depth]
        rw [Nat.add_comm fuel 1]
        apply Nat.add_le_add_left
        apply Finset.sup_le
        intro slot _
        split
        · simp [ThresholdCircuit.depth]
        · split
          · exact ih _
          · simp [ThresholdCircuit.depth]

/-- A uniform size recurrence for every gate coordinate, including padded
false children. -/
theorem size_realize_direct {a b cap fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) :
    (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) (.gate fuel g)).size ≤
      (2+paddedGateCount cap)^(fuel+1) := by
  induction fuel generalizing g with
  | zero =>
      simp only [AdditionGapDescriptor.realize]
      split <;> simp [directSystem,directLeaf,ThresholdCircuit.size] <;> omega
  | succ fuel ih =>
      simp only [AdditionGapDescriptor.realize]
      split
      next i =>
        simp only [directSystem,directLeaf,ThresholdCircuit.size]
        exact one_le_power _ _
      next value =>
        simp only [ThresholdCircuit.size]
        exact one_le_power _ _
      next =>
        simp only [ThresholdCircuit.size, Nat.pow_succ]
        calc
          1 + (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
              (.gate fuel (negChild a b g))).size
              ≤ 1 + (2+paddedGateCount cap)^(fuel+1) := Nat.add_le_add_left (ih _) 1
          _ ≤ (2+paddedGateCount cap)^(fuel+1) * (2+paddedGateCount cap) := by
            have hp := one_le_power (paddedGateCount cap) (fuel+1)
            rw [Nat.mul_add]
            omega
      next cutoff =>
        simp only [ThresholdCircuit.size, Nat.pow_succ]
        have hc (slot : Fin (paddedGateCount cap)) :
            (match h : decode (a := a) (b := b) slot with
              | none => ThresholdCircuit.const false
              | some child =>
                  if (circuit a b).edge (gateIndex g) (gateIndex child) then
                    AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) (.gate fuel child)
                  else ThresholdCircuit.const false).size ≤
              (2+paddedGateCount cap)^(fuel+1) := by
          split
          · simpa [ThresholdCircuit.size] using one_le_power (paddedGateCount cap) (fuel+1)
          · split
            · exact ih _
            · simpa [ThresholdCircuit.size] using one_le_power (paddedGateCount cap) (fuel+1)
        calc
          1 + ∑ slot, (match h : decode (a := a) (b := b) slot with
              | none => ThresholdCircuit.const false
              | some child =>
                  if (circuit a b).edge (gateIndex g) (gateIndex child) then
                    AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) (.gate fuel child)
                  else ThresholdCircuit.const false).size
              ≤ 1 + ∑ _slot : Fin (paddedGateCount cap),
                  (2+paddedGateCount cap)^(fuel+1) := by
                    gcongr with slot
                    exact hc slot
          _ ≤ (2+paddedGateCount cap)^(fuel+1) * (2+paddedGateCount cap) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            let p := (2+paddedGateCount cap)^(fuel+1)
            have hp : 1 ≤ p := one_le_power (paddedGateCount cap) (fuel+1)
            change 1 + paddedGateCount cap * p ≤ p * (2+paddedGateCount cap)
            calc
              1 + paddedGateCount cap * p ≤ p + paddedGateCount cap * p :=
                Nat.add_le_add_right hp _
              _ = p + p * paddedGateCount cap := by
                exact congrArg (p + ·) (Nat.mul_comm _ _)
              _ ≤ p * (2+paddedGateCount cap) := by rw [Nat.mul_add]; omega

theorem depth_root {a b cap : Nat} (hcap : columns a b ≤ cap)
    (q : Fin (columns a b)) :
    (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) (root a b cap _ q)).depth ≤ 15 :=
  depth_realize_direct hcap _

theorem size_root {a b cap : Nat} (hcap : columns a b ≤ cap)
    (q : Fin (columns a b)) :
    (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) (root a b cap _ q)).size ≤
      sourceBudget cap := by
  simpa [root,sourceBudget] using size_realize_direct hcap (outputGate a b q)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapBounds
