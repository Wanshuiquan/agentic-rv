module

public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDyadic

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.LayoutMask

/-- From an actually serialized normalized input length, generate any fixed
linear-in-level exponent. The layout identity supplies an encoding equality,
not a runtime inverse or a preloaded auxiliary mask. -/
def affine (σ : Vocabulary) (n a b : Nat) :
    WordLinearWitness
      (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat (fun k => 2^(a*k+b)) :=
  (PowerAffine.witness 2 (Model.Timed.widthOffset σ n) a b).reindex
    (fun k => Computability.encodeNat (Layout.width σ n k)) id (by
      intro k
      rw [Model.Timed.width_eq_pow]
      simp only [id_eq]
      congr 2
      omega)

/-- Operand width, read from the actual layout-length field. -/
def operandWidth (σ : Vocabulary) (n : Nat) :
    WordLinearWitness
      (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat Arithmetic.DyadicExplicitMultiplication.operandWidth :=
  (affine σ n 1 0).outputCongr Computability.encodeNat
    Arithmetic.DyadicExplicitMultiplication.operandWidth (by intro k; simp)

/-- The next dyadic block width from its concrete arithmetic predecessor. -/
def bitSlots :
    WordLinearWitness (fun k => Computability.encodeNat (2*k+2))
      Computability.encodeNat Arithmetic.DyadicExplicitMultiplication.bitSlots :=
  (LengthMask.witness.reindex (fun k => Computability.encodeNat (2*k+2))
    (fun k => 2*k+2) (by intro k; rfl)).outputCongr Computability.encodeNat
      Arithmetic.DyadicExplicitMultiplication.bitSlots (by
        intro k
        simp only [Function.comp_apply, Arithmetic.DyadicExplicitMultiplication.bitSlots,
          Arithmetic.DyadicExplicitMultiplication.bitSlotExponent]
        rw [LengthMask.size_eq_log2_add_one _ (by omega)])

end RV.Extensions.UniformTC0.Routes.Machines.LayoutMask
