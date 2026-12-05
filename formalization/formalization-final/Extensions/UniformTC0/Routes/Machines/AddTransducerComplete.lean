module

public import Extensions.UniformTC0.Routes.Machines.AddTransducerRun
public import Extensions.UniformTC0.Routes.Machines.LowTransducerComplete

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.AddTransducer

open TripleScanner FlexibleQuery

theorem ripple_encodeNat (c : Bool) (a b : Nat) :
    ripple c (Computability.encodeNat a) (Computability.encodeNat b) =
      Computability.encodeNat (a+b+(if c then 1 else 0)) := by
  induction a using Nat.binaryRec' generalizing b c with
  | zero =>
    induction b using Nat.binaryRec' generalizing c with
    | zero =>
      cases c <;> simp [Computability.encodeNat, Computability.encodeNum,
        Computability.encodePosNum, ripple]
    | bit bb b hb ih =>
      rw [DyadicSliceDropTransducer.encodeNat_bit bb b hb]
      have heq : Nat.bit bb b + (if c then 1 else 0) =
          Nat.bit (bb != c) (b + (if bb && c then 1 else 0)) := by
        cases bb <;> cases c <;> simp [Nat.bit] <;> omega
      rw [show 0 + Nat.bit bb b + (if c then 1 else 0) =
          Nat.bit bb b + (if c then 1 else 0) by omega, heq]
      rw [DyadicSliceDropTransducer.encodeNat_bit (bb != c)
        (b + (if bb && c then 1 else 0)) (by
          intro hz
          cases bb <;> cases c <;> simp_all [Nat.bit])]
      rw [show Computability.encodeNat 0 = [] by rfl]
      cases c
      · cases bb <;> simp only [ripple] <;> congr 1 <;>
          simpa [Computability.encodeNat, Computability.encodeNum] using ih false
      · cases bb
        · simp only [ripple]; congr 1
          simpa [Computability.encodeNat, Computability.encodeNum] using ih false
        · simp only [ripple]; congr 1
          simpa [Computability.encodeNat, Computability.encodeNum] using ih true
  | bit ba a ha ih =>
    induction b using Nat.binaryRec' generalizing c with
    | zero =>
      rw [DyadicSliceDropTransducer.encodeNat_bit ba a ha]
      have heq : Nat.bit ba a + 0 + (if c then 1 else 0) =
          Nat.bit (ba != c) (a + (if ba && c then 1 else 0)) := by
        cases ba <;> cases c <;> simp [Nat.bit] <;> omega
      rw [heq]
      rw [DyadicSliceDropTransducer.encodeNat_bit (ba != c)
        (a + (if ba && c then 1 else 0)) (by
          intro hz
          cases ba <;> cases c <;> simp_all [Nat.bit])]
      rw [show Computability.encodeNat 0 = [] by rfl]
      cases c
      · cases ba <;> simp only [ripple] <;> congr 1 <;>
          simpa [Computability.encodeNat, Computability.encodeNum] using ih false 0
      · cases ba
        · simp only [ripple]; congr 1
          simpa [Computability.encodeNat, Computability.encodeNum] using ih false 0
        · simp only [ripple]; congr 1
          simpa [Computability.encodeNat, Computability.encodeNum] using ih true 0
    | bit bb b hb ihb =>
      rw [DyadicSliceDropTransducer.encodeNat_bit ba a ha,
        DyadicSliceDropTransducer.encodeNat_bit bb b hb]
      let nc := (ba && bb) || (ba && c) || (bb && c)
      let sb := (ba != bb) != c
      have heq : Nat.bit ba a + Nat.bit bb b + (if c then 1 else 0) =
          Nat.bit sb (a+b+(if nc then 1 else 0)) := by
        dsimp [sb, nc]
        cases ba <;> cases bb <;> cases c <;> simp [Nat.bit] <;> omega
      rw [heq]
      rw [DyadicSliceDropTransducer.encodeNat_bit sb
        (a+b+(if nc then 1 else 0)) (by
          intro hz
          dsimp [sb, nc]
          dsimp [sb, nc] at hz
          cases ba <;> cases bb <;> cases c <;> simp_all [Nat.bit] <;> omega)]
      simp only [ripple]
      change sb :: ripple nc (Computability.encodeNat a)
        (Computability.encodeNat b) =
        sb :: Computability.encodeNat (a+b+(if nc then 1 else 0))
      rw [ih nc b]

theorem normalize_ripple_encodeNat (a b : Nat) :
    normalize (ripple false (Computability.encodeNat a)
      (Computability.encodeNat b)) = Computability.encodeNat (a+b) := by
  rw [ripple_encodeNat]
  change LowTransducer.normalize (Computability.encodeNat (a+b)) =
    Computability.encodeNat (a+b)
  exact LowTransducer.normalize_encodeNat (a+b)

/-- End-to-end execution on the serialized three-field numeric query.  The
third field is consumed but deliberately ignored. -/
def run (q : Nat × Nat × Nat) :
    EvalsToInTime machine.step
      (initList machine (encoding q))
      (some (haltList machine (Computability.encodeNat (q.1+q.2.1))))
      (12*((encoding q).length+1)) := by
  rw [init_eq, halt_eq]
  have hp := FlexibleQuery.parse control scan
    (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
    (Computability.encodeNat q.2.2)
  have hs := scanWords (Computability.encodeNat q.1)
    (Computability.encodeNat q.2.1) (Computability.encodeNat q.2.2)
  rw [normalize_ripple_encodeNat] at hs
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
      (some (cfg none .discard [] [] []
        (Computability.encodeNat (q.1+q.2.1))))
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
    (fun q : Nat × Nat × Nat => q.1+q.2.1) where
  program := program
  coefficient := 12
  coefficient_pos := by omega
  outputCoefficient := 1
  output_length q := by
    have h := ripple_length false (Computability.encodeNat q.1)
      (Computability.encodeNat q.2.1)
    rw [ripple_encodeNat] at h
    have h' : (Computability.encodeNat (q.1+q.2.1)).length ≤
        (Computability.encodeNat q.1).length +
        (Computability.encodeNat q.2.1).length + 1 := by
      simpa using h
    unfold encoding
    rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
    simp only [Prod.fst, Prod.snd]
    omega
  run := run

end RV.Extensions.UniformTC0.Routes.Machines.AddTransducer
