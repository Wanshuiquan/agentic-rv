module

public import Extensions.UniformTC0.Routes.Machines.LayoutMask
public import Extensions.UniformTC0.Routes.Machines.LengthCountComplete
public import Extensions.UniformTC0.Routes.Machines.NumericPredecessor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.LayoutNumber

/-- Count the actual bits in a numeric payload; the numeric argument is not
used as an uncharged loop bound. -/
def bitLength : WordLinearWitness Computability.encodeNat Computability.encodeNat
    (fun n => (Computability.encodeNat n).length) :=
  LengthCount.witness.reindex Computability.encodeNat Computability.encodeNat
    (by intro n; rfl)

/-- Compute a fixed affine function of the normalized level directly from
the actual serialized width. No level or `2*k+2` field is preloaded. -/
noncomputable def affine (σ : Vocabulary) (n a b : Nat) :
    WordLinearWitness (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat (fun k => a*k+b) := by
  let W := (LayoutMask.affine σ n a b).comp bitLength
  let result := NumericAdapter.pred W
  exact result.outputCongr Computability.encodeNat (fun k => a*k+b) (by
    intro k
    change Computability.encodeNat ((Computability.encodeNat (2^(a*k+b))).length - 1) = _
    simp [Model.Timed.encodeNat_pow_two])

/-- The multiplication block-width precursor, obtained solely from width. -/
noncomputable def blockPrecursor (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat (fun k => 2*k+2) := affine σ n 2 2

/-- Compute the dyadic block width from actual width via its binary size. -/
noncomputable def bitSlots (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat Arithmetic.DyadicExplicitMultiplication.bitSlots := by
  let W := (blockPrecursor σ n).outputCongr
    (fun k => Computability.encodeNat (2*k+2)) (id : Nat → Nat) (by intro k; rfl)
  exact W.comp LayoutMask.bitSlots

end RV.Extensions.UniformTC0.Routes.Machines.LayoutNumber
