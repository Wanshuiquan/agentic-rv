module

public import Extensions.Route3.Circuits

@[expose] public section

/-!
# A concrete original-bit leaf circuit

Fixed-width equality is implemented from input gates, negation, and ordinary
two-input/finite AND and OR gates.  It is one genuine atomic building block;
it does not parse the self-delimiting rational encoding or implement arithmetic.
-/

namespace RV.Extensions.ThresholdCircuit

variable {n m : Nat}

/-- Equality of the two selected input bits. -/
def bitEq (left right : Fin n) : ThresholdCircuit n :=
  or2
    (and2 (.input left) (.input right))
    (and2 (.neg (.input left)) (.neg (.input right)))

@[simp] theorem eval_bitEq (x : Fin n → Bool) (left right : Fin n) :
    (bitEq left right).eval x = true ↔ x left = x right := by
  cases hleft : x left <;> cases hright : x right <;>
    simp [bitEq, ThresholdCircuit.eval, hleft, hright]

@[simp] theorem size_bitEq (left right : Fin n) :
    (bitEq left right).size = 9 := by
  simp [bitEq, ThresholdCircuit.size]

theorem depth_bitEq_le (left right : Fin n) :
    (bitEq left right).depth ≤ 3 := by
  refine (depth_or2_le _ _).trans ?_
  have hleft :
      (and2 (.input left) (.input right) : ThresholdCircuit n).depth ≤ 1 := by
    exact (depth_and2_le _ _).trans (by simp [ThresholdCircuit.depth])
  have hright :
      (and2 (.neg (.input left)) (.neg (.input right)) :
        ThresholdCircuit n).depth ≤ 2 := by
    exact (depth_and2_le _ _).trans (by simp [ThresholdCircuit.depth])
  omega

/-- Equality of two fixed-width bit vectors selected from the original input. -/
def equalBits (left right : Fin m → Fin n) : ThresholdCircuit n :=
  andMany (fun i => bitEq (left i) (right i))

@[simp] theorem eval_equalBits (x : Fin n → Bool)
    (left right : Fin m → Fin n) :
    (equalBits left right).eval x = true ↔
      ∀ i, x (left i) = x (right i) := by
  simp [equalBits]

@[simp] theorem size_equalBits (left right : Fin m → Fin n) :
    (equalBits left right).size = 1 + 9 * m := by
  simp [equalBits, size_andMany, Finset.sum_const, Nat.mul_comm]

theorem depth_equalBits_le (left right : Fin m → Fin n) :
    (equalBits left right).depth ≤ 4 := by
  rw [equalBits, depth_andMany]
  have hsup :
      Finset.univ.sup (fun i => (bitEq (left i) (right i)).depth) ≤ 3 := by
    exact Finset.sup_le fun i _ => depth_bitEq_le (left i) (right i)
  omega

end RV.Extensions.ThresholdCircuit
