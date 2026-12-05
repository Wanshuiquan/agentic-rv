module

public import Extensions.UniformTC0.Routes.Machines.NumericAdapter
public import Extensions.UniformTC0.Routes.Machines.LowTransducerComplete
public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducerRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter

/-- The exponent is only a semantic index: the actual input to LOW is the
computed one-hot power and the computed payload, including both delimiters. -/
def low {X : Type} {ix : X → List Bool} {exponent value : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat (fun x => 2 ^ exponent x))
    (B : WordLinearWitness ix Computability.encodeNat value) :
    WordLinearWitness ix Computability.encodeNat
      (fun x => value x % 2 ^ exponent x) := by
  let W := (numericPair A B).outputCongr LowTransducer.encoding
    (fun x => (exponent x, value x)) (by intro x; rfl)
  exact W.comp LowTransducer.witness

/-- HIGH likewise consumes a computed one-hot power; no exponent or extra
scratch tape is supplied to the machine outside the serialized input. -/
def high {X : Type} {ix : X → List Bool} {exponent value : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat (fun x => 2 ^ exponent x))
    (B : WordLinearWitness ix Computability.encodeNat value) :
    WordLinearWitness ix Computability.encodeNat
      (fun x => value x / 2 ^ exponent x) := by
  let W := (numericPair A B).outputCongr DyadicSliceDropTransducer.encoding
    (fun x => (exponent x, value x)) (by intro x; rfl)
  exact W.comp DyadicSliceDropTransducer.witness

end RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter
