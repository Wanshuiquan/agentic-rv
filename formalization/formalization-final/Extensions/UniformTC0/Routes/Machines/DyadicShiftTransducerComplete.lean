module

public import Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducerRun
public import Extensions.UniformTC0.Routes.Machines.NumericDyadic

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
open TripleScanner FlexibleQuery

theorem output_length_le (k n : Nat) :
    (Computability.encodeNat (n * 2^k)).length ≤
      k + (Computability.encodeNat n).length := by
  rw [← encoded_shift]
  split <;> simp_all

/-- The budget is the actual serialized power, not its short binary exponent. -/
def run (q : Nat × Nat) :
    EvalsToInTime machine.step
      (initList machine (encoding q))
      (some (haltList machine (Computability.encodeNat (q.2 * 2^q.1))))
      (8*((encoding q).length+1)) := by
  let k := q.1
  let x := q.2
  let xb := Computability.encodeNat x
  rw [init_eq, halt_eq]
  have hp := FlexibleQuery.parse control scan
    (Computability.encodeNat (2^k)) xb []
  have hs := scanPowerTwo k xb
  rw [Model.Timed.encodeNat_pow_two] at hp
  have h := EvalsToInTime.trans machine.step
    (3*((List.replicate k false ++ [true]).length+xb.length+0)+9)
    (k+2*xb.length+4) _ _ _ hp hs
  have he : (if xb = [] then [] else List.replicate k false ++ xb) =
      Computability.encodeNat (x * 2^k) := encoded_shift k x
  rw [he] at h
  have hinput : encoding q = FlexibleQuery.encode
      (List.replicate k false ++ [true], xb, []) := by
    dsimp [encoding, DyadicSliceDropTransducer.encoding, k, x, xb, NumericQueries.encoding]
    unfold Model.LocalQuery.encodeField
    rw [Model.Timed.encodeNat_pow_two]
    simp [FlexibleQuery.encode, TripleQuery.encode, TripleQuery.encodeField,
      Computability.encodeNat, Computability.encodeNum]
  have hrun : EvalsToInTime machine.step
      (FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        (encoding q) [] [] (fun _ => []) [])
      (some (cfg none .start [] [] []
        (Computability.encodeNat (q.2 * 2^q.1))))
      ((k+2*xb.length+4) +
        (3*((List.replicate k false ++ [true]).length+xb.length+0)+9)) := by
    rw [hinput]
    simpa [k, x] using h
  refine { hrun with steps_le_m := le_trans hrun.steps_le_m ?_ }
  dsimp [k, x, xb]
  unfold encoding DyadicSliceDropTransducer.encoding
  rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
  simp only [List.length_nil, Nat.add_zero, Model.Timed.encodeNat_pow_two,
    List.length_append, List.length_replicate, List.length_cons]
  omega

def witness : WordLinearWitness encoding Computability.encodeNat
    (fun q : Nat × Nat => q.2 * 2^q.1) where
  program := program
  coefficient := 8
  coefficient_pos := by omega
  outputCoefficient := 1
  output_length q := by
    have h := output_length_le q.1 q.2
    unfold encoding DyadicSliceDropTransducer.encoding
    rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
    simp only [List.length_nil, Nat.add_zero, Model.Timed.encodeNat_pow_two,
      List.length_append, List.length_replicate, List.length_cons]
    omega
  run := run

end RV.Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
namespace RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter

/-- Multiply a computed payload by a computed one-hot power using only
linear-time serialization, stack operations and composition. -/
def shift {X : Type} {ix : X → List Bool} {exponent value : X → Nat}
    (A : WordLinearWitness ix Computability.encodeNat (fun x => 2 ^ exponent x))
    (B : WordLinearWitness ix Computability.encodeNat value) :
    WordLinearWitness ix Computability.encodeNat
      (fun x => value x * 2 ^ exponent x) := by
  let W := (numericPair A B).outputCongr DyadicShiftTransducer.encoding
    (fun x => (exponent x, value x)) (by intro x; rfl)
  exact W.comp DyadicShiftTransducer.witness

end RV.Extensions.UniformTC0.Routes.Machines.NumericAdapter
