module
public import Extensions.UniformTC0.Layout.AdditionSpec

@[expose] public section
namespace RV.Extensions.UniformTC0.Layout.AdditionSpec

@[simp] theorem gate_eq_mkGate {a b t : Nat} (ht : t < 16)
    (g : Gate a b) (j i : Fin (columns a b)) (v : Fin 4) :
    g = mkGate a b t ht j i v ↔
      g.column = j ∧ g.source = i ∧ g.variant = v ∧ g.tag.val = t := by
  cases g
  simp [mkGate, Gate.mk.injEq, Fin.ext_iff, and_comm, and_left_comm, and_assoc]

/-- Coordinate form of the mathematical adder connection relation.
The source/variant guards matter even on padded parent gate names. -/
theorem connected_coordinates {a b : Nat} (p c : Gate a b) :
    Connected ⟨p,c⟩ ↔
    (p.source = zeroColumn a b ∧ p.variant = zeroVariant ∧ p.tag.val = 2 ∧
      (c = leftGate a b p.column ∨ c = rightGate a b p.column)) ∨
    (p.source = zeroColumn a b ∧ p.variant = zeroVariant ∧ p.tag.val = 3 ∧
      (c = leftGate a b p.column ∨ c = rightGate a b p.column)) ∨
    (p.source.val < p.column.val ∧ p.variant = zeroVariant ∧ p.tag.val = 4 ∧
      (c = generateGate a b p.source ∨
        ∃ h, p.source.val < h.val ∧ h.val < p.column.val ∧ c = propagateGate a b h)) ∨
    (p.source = zeroColumn a b ∧ p.variant = zeroVariant ∧ p.tag.val = 5 ∧
      ∃ i, i.val < p.column.val ∧ c = intervalGate a b p.column i) ∨
    (p.tag.val = 6 ∧ c = leftGate a b p.column) ∨
    (p.tag.val = 7 ∧ c = rightGate a b p.column) ∨
    (p.tag.val = 8 ∧ c = carryGate a b p.column) ∨
    (p.source = zeroColumn a b ∧ p.tag.val = 9 ∧
      ∃ slot : Fin 3, c = literalGate a b p.column slot ((oddMask p.variant).testBit slot.val)) ∨
    (p.source = zeroColumn a b ∧ p.variant = zeroVariant ∧ p.tag.val = 10 ∧
      ∃ v, c = parityGate a b p.column v) := by
  unfold Connected
  simp only [generateGate, propagateGate, intervalGate, carryGate, parityGate,
    outputGate, gate_eq_mkGate]
  aesop

end RV.Extensions.UniformTC0.Layout.AdditionSpec
