module

public import Extensions.UniformTC0.Routes.Machines.PredTransducerRun
public import Extensions.UniformTC0.Model.QuerySize

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.PredTransducer

open TripleScanner FlexibleQuery

theorem normalize_predBits_encodeNat (n : Nat) :
    normalize (predBits (Computability.encodeNat n)) =
      Computability.encodeNat (n-1) := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [DyadicSliceDropTransducer.encodeNat_bit b n hn]
    cases b
    · simp only [predBits]
      have hn0 : n ≠ 0 := by
        intro h
        have hb := hn h
        contradiction
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      change LowTransducer.normalize (true :: predBits (Computability.encodeNat n)) = _
      have ih' : LowTransducer.normalize (predBits (Computability.encodeNat n)) =
          Computability.encodeNat (n-1) := ih
      rw [LowTransducer.normalize_cons_normalize, ih',
        LowTransducer.normalize_cons_encodeNat]
      congr 1
      simp [Nat.bit]
      omega
    · simp only [predBits]
      change LowTransducer.normalize (false :: Computability.encodeNat n) = _
      rw [LowTransducer.normalize_cons_encodeNat]
      congr 1

/-- End-to-end canonical predecessor on the first field of a serialized
three-field numeric query.  The other two fields are consumed and ignored. -/
def run (q : Nat × Nat × Nat) :
    EvalsToInTime machine.step
      (initList machine (encoding q))
      (some (haltList machine (Computability.encodeNat (q.1-1))))
      (12*((encoding q).length+1)) := by
  rw [init_eq, halt_eq]
  have hp := FlexibleQuery.parse control scan
    (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
    (Computability.encodeNat q.2.2)
  have hs := scanWords (Computability.encodeNat q.1)
    (Computability.encodeNat q.2.1) (Computability.encodeNat q.2.2)
  rw [normalize_predBits_encodeNat] at hs
  have h := EvalsToInTime.trans machine.step
    (3*((Computability.encodeNat q.1).length +
      (Computability.encodeNat q.2.1).length +
      (Computability.encodeNat q.2.2).length)+9)
    (6*((Computability.encodeNat q.1).length +
      (Computability.encodeNat q.2.1).length +
      (Computability.encodeNat q.2.2).length+1)) _ _ _ hp hs
  have h' : EvalsToInTime machine.step
      (FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        (encoding q) [] [] (fun _ => []) [])
      (some (cfg none .discardM [] [] []
        (Computability.encodeNat (q.1-1))))
      ((6*((Computability.encodeNat q.1).length +
        (Computability.encodeNat q.2.1).length +
        (Computability.encodeNat q.2.2).length+1)) +
       (3*((Computability.encodeNat q.1).length +
        (Computability.encodeNat q.2.1).length +
        (Computability.encodeNat q.2.2).length)+9)) := by
    simpa [encoding, NumericQueries.encoding_eq] using h
  refine { h' with steps_le_m := le_trans h'.steps_le_m ?_ }
  unfold encoding
  rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
  simp only [Prod.fst, Prod.snd]
  omega

def witness : WordLinearWitness encoding Computability.encodeNat
    (fun q : Nat × Nat × Nat => q.1-1) where
  program := program
  coefficient := 12
  coefficient_pos := by omega
  outputCoefficient := 1
  output_length q := by
    have hm : q.1-1 ≤ q.1 := Nat.sub_le _ _
    have hs : (q.1-1).size ≤ q.1.size := Nat.size_le_size hm
    unfold encoding
    rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
    simp only [Prod.fst, Prod.snd, Model.encodeNat_length]
    omega
  run := run

end RV.Extensions.UniformTC0.Routes.Machines.PredTransducer
