module

public import Extensions.UniformTC0.Routes.Leaves.DatabaseBit
public import Extensions.UniformTC0.Layout.Packing

@[expose] public section

/-!
# Cancellation at normalized semantic wire addresses

The dense legacy `Fin` enumeration is confined to the definition of the old
projection.  These lemmas cancel it immediately.  All downstream validator
leaves can therefore be stated solely with the arithmetic tuple address
`rank (wireAddress order w)`.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.NormalizedWire

open Structured Layout Model

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

@[simp] theorem project_at_wire
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool)
    (w : Wire σ n (capacity k)) :
    project order bits (Fintype.equivFin (Wire σ n (capacity k)) w) =
      bits (rank (wireAddress order w)) := by
  simp [project]

/-- Representation is pointwise equality at explicit tuple addresses. -/
theorem represents_iff_explicit
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k))
    (bits : Fin (width σ n k) → Bool) :
    Represents order x bits ↔
      ∀ w : Wire σ n (capacity k),
        bits (rank (wireAddress order w)) = x.wireValue w := by
  constructor
  · intro h w
    have hw := congrFun h (Fintype.equivFin (Wire σ n (capacity k)) w)
    simpa [project] using hw
  · intro h
    funext i
    let w := (Fintype.equivFin (Wire σ n (capacity k))).symm i
    have hi : Fintype.equivFin (Wire σ n (capacity k)) w = i := by
      simp [w]
    rw [← hi, project_at_wire, FixedInput.wireBits_at_tag]
    exact h w

/-- The explicit one-gate input leaf reads the semantic field on represented
normalized inputs, with no arbitrary enumeration in its statement. -/
@[simp] theorem atWire_evaluation_of_represents
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n (capacity k))
    (bits : Fin (width σ n k) → Bool)
    (hrep : Represents order x bits)
    (w : Wire σ n (capacity k)) :
    (DatabaseBit.atWire order w).evaluation bits
        (DatabaseBit.atWire order w).output = x.wireValue w := by
  rw [DatabaseBit.atWire_evaluation]
  exact (represents_iff_explicit order x bits).mp hrep w

end
end RV.Extensions.UniformTC0.Routes.Leaves.NormalizedWire
