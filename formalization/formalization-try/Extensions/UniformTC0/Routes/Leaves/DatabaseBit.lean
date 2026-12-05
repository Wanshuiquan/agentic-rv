module

public import Extensions.UniformTC0.Routes.Leaves.InputBit
public import Extensions.UniformTC0.Layout.Bridge

@[expose] public section

/-!
# Explicit database-wire leaves

A semantic fixed-input wire is read at the arithmetic mixed-radix address
`rank (wireAddress order w)`.  The circuit has one gate and does not use the
legacy arbitrary wire enumeration for its gate or input address.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.DatabaseBit

open Structured Layout Model Model.IndexedCircuit

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- Read an arbitrary explicit tuple coordinate. -/
def atAddress (a : Address σ n k) : IndexedCircuit (width σ n k) :=
  InputBit.circuit (width σ n k) (rank a)

/-- Read a semantic fixed-input wire at its explicit tuple coordinate. -/
def atWire (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) : IndexedCircuit (width σ n k) :=
  atAddress (wireAddress order w)

@[simp] theorem atAddress_gateCount (a : Address σ n k) :
    (atAddress a).gateCount = 1 := rfl

@[simp] theorem atWire_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) : (atWire order w).gateCount = 1 := rfl

@[simp] theorem atAddress_wellFormed (a : Address σ n k) :
    (atAddress a).WellFormed := InputBit.circuit_wellFormed _ _

@[simp] theorem atWire_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) : (atWire order w).WellFormed :=
  atAddress_wellFormed _

@[simp] theorem atAddress_depthAtMost (a : Address σ n k) :
    (atAddress a).DepthAtMost 0 := InputBit.circuit_depthAtMost _ _

@[simp] theorem atWire_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) : (atWire order w).DepthAtMost 0 :=
  atAddress_depthAtMost _

@[simp] theorem atAddress_evaluation
    (a : Address σ n k) (bits : Fin (width σ n k) → Bool) :
    (atAddress a).evaluation bits (atAddress a).output = bits (rank a) :=
  InputBit.evaluation_output _ _ _

@[simp] theorem atWire_evaluation
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (atWire order w).evaluation bits (atWire order w).output =
      bits (rank (wireAddress order w)) :=
  InputBit.evaluation_output _ _ _

@[simp] theorem atWire_accepts_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (w : Wire σ n (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (atWire order w).Accepts bits ↔ bits (rank (wireAddress order w)) = true :=
  InputBit.accepts_iff _ _ _

/-- On represented inputs, the explicit tuple leaf reads exactly the original
fixed-input field. -/
theorem bit_eq_wireValue_of_represents
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k))
    (bits : Fin (width σ n k) → Bool)
    (hrep : Represents order x bits) (w : Wire σ n (capacity k)) :
    bits (rank (wireAddress order w)) = x.wireValue w := by
  have h := congrFun hrep (Fintype.equivFin (Wire σ n (capacity k)) w)
  simpa [project] using h

@[simp] theorem atWire_accepts_represents_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k))
    (bits : Fin (width σ n k) → Bool)
    (hrep : Represents order x bits) (w : Wire σ n (capacity k)) :
    (atWire order w).Accepts bits ↔ x.wireValue w = true := by
  rw [atWire_accepts_iff, bit_eq_wireValue_of_represents order x bits hrep w]

end

end RV.Extensions.UniformTC0.Routes.Leaves.DatabaseBit
