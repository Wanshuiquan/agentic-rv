module

public import Extensions.UniformTC0.Routes.Machines.NumericAdapter
public import Extensions.UniformTC0.Routes.Machines.PredTransducerComplete

@[expose] public section

open Computability

namespace RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter

/-- Close numeric linear witnesses under total natural-number predecessor. -/
def pred {X : Type} {ix : X → List Bool} {f : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat f) :
    WordLinearWitness ix Computability.encodeNat (fun x => f x - 1) := by
  let Z : WordLinearWitness ix Computability.encodeNat (fun _ : X => 0) :=
    (WordConstant.witness ix (Computability.encodeNat 0)).outputCongr
      Computability.encodeNat (fun _ : X => 0) (by intro x; rfl)
  let W := (numericPair A Z).comp PredTransducer.witness
  exact W.outputCongr Computability.encodeNat (fun x => f x - 1) (by
    intro x
    rfl)

end RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter
