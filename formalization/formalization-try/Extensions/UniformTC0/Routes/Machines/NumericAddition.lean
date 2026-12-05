module

public import Extensions.UniformTC0.Routes.Machines.NumericAdapter
public import Extensions.UniformTC0.Routes.Machines.AddTransducerComplete

@[expose] public section

open Computability

namespace RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter

def add {X : Type} {ix : X → List Bool} {f g : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat f)
    (B : WordLinearWitness ix Computability.encodeNat g) :
    WordLinearWitness ix Computability.encodeNat (fun x => f x + g x) := by
  let W := (numericPair A B).comp AddTransducer.witness
  exact W.outputCongr Computability.encodeNat (fun x => f x + g x) (by
    intro x
    rfl)

end RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter
