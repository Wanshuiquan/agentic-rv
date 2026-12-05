module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer

open TripleScanner FlexibleQuery

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

/-- Discard the low `k` bits while consuming the `k` zero bits of the one-hot
exponent. The statement is total even when the payload is shorter than `k`. -/
def dropPrefix (k : Nat) (middle : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .drop (List.replicate k false ++ [true]) middle [] [])
      (some (cfg (some .scan) .boundary [] (middle.drop k) [] [])) (k + 1) := by
  induction k generalizing middle with
  | zero =>
    simpa using oneStep (step_drop_true [] middle [] [])
  | succ k ih =>
    have hs := oneStep (step_drop_false
      (List.replicate k false ++ [true]) middle [] [])
    have ht := ih middle.tail
    have h := EvalsToInTime.trans machine.step 1 (k+1) _ _ _ hs ht
    cases middle <;> simpa [List.replicate_succ] using h

/-- Reverse the remaining high word onto the spare third-field stack. -/
def copyWord (bits scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .copy [] bits scratch out)
      (some (cfg (some .scan) .restore [] [] (bits.reverse ++ scratch) out))
      (bits.length + 1) := by
  induction bits generalizing scratch with
  | nil => simpa using oneStep (step_copy_nil scratch out)
  | cons b bits ih =>
    have hs := oneStep (step_copy_cons b bits scratch out)
    have ht := ih (b :: scratch)
    have h := EvalsToInTime.trans machine.step 1 (bits.length+1) _ _ _ hs ht
    simpa [List.reverse_cons, List.append_assoc] using h

/-- Restore a reversed scratch word to the output stack in its original order. -/
def restoreWord (scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .restore [] [] scratch out)
      (some (cfg none .drop [] [] [] (scratch.reverse ++ out)))
      (scratch.length + 1) := by
  induction scratch generalizing out with
  | nil => simpa using oneStep (step_restore_nil out)
  | cons b scratch ih =>
    have hs := oneStep (step_restore_cons b scratch out)
    have ht := ih (b :: out)
    have h := EvalsToInTime.trans machine.step 1 (scratch.length+1) _ _ _ hs ht
    simpa [List.reverse_cons, List.append_assoc] using h

/-- Complete scanner execution on a canonical one-hot exponent. -/
def scanPowerTwo (k : Nat) (bits : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .drop (List.replicate k false ++ [true]) bits [] [])
      (some (cfg none .drop [] [] [] (bits.drop k)))
      (k + 2 * (bits.drop k).length + 4) := by
  have hd := dropPrefix k bits
  have hb := oneStep (step_boundary_nil (bits.drop k) [] [])
  have hc := copyWord (bits.drop k) [] []
  have hr := restoreWord (bits.drop k).reverse []
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hc hr
  have hdb := EvalsToInTime.trans machine.step (k+1) 1 _ _ _ hd hb
  have hdb' : EvalsToInTime machine.step
      (cfg (some .scan) .drop (List.replicate k false ++ [true]) bits [] [])
      (some (cfg (some .scan) .copy [] (bits.drop k) [] [])) (k+2) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hdb
  have hdbc := EvalsToInTime.trans machine.step (k+2) ((bits.drop k).length+1)
    _ _ _ hdb' hc
  have hdbc' : EvalsToInTime machine.step
      (cfg (some .scan) .drop (List.replicate k false ++ [true]) bits [] [])
      (some (cfg (some .scan) .restore [] [] (bits.drop k).reverse []))
      ((bits.drop k).length + (k+3)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hdbc
  have h := EvalsToInTime.trans machine.step
    ((bits.drop k).length + (k+3)) ((bits.drop k).length+1) _ _ _ hdbc' hr
  convert h using 1 <;> omega

theorem init_eq (word : List Bool) :
    initList machine word =
      FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        word [] [] (fun _ => []) [] :=
  FlexibleQuery.init_eq control scan word

theorem halt_eq (out : List Bool) :
    haltList machine out = cfg none .drop [] [] [] out := by
  simp [haltList, cfg, machine, FlexibleQuery.scanCfg, FlexibleQuery.cfg,
    FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.store,
    initialState]
  congr 1
  funext k
  cases k <;> rfl

/-- End-to-end execution from the serialized pair `(k,x)` to the canonical
binary payload for `x / 2^k`. -/
def run (q : Nat × Nat) :
    EvalsToInTime machine.step
      (initList machine (encoding q))
      (some (haltList machine (Computability.encodeNat (q.2 / 2 ^ q.1))))
      (8 * ((encoding q).length + 1)) := by
  let k := q.1
  let x := q.2
  let xb := Computability.encodeNat x
  rw [init_eq, halt_eq]
  have hp := FlexibleQuery.parse control scan
    (Computability.encodeNat (2^k)) xb []
  have hs := scanPowerTwo k xb
  rw [Model.Timed.encodeNat_pow_two] at hp
  have h := EvalsToInTime.trans machine.step
    (3 * ((List.replicate k false ++ [true]).length + xb.length + [].length) + 9)
    (k + 2*(xb.drop k).length + 4) _ _ _ hp hs
  have he : xb.drop k = Computability.encodeNat (x / 2^k) := by
    exact (encodeNat_div_pow_two k x).symm
  rw [he] at h
  have hinput : encoding q = FlexibleQuery.encode
      (List.replicate k false ++ [true], xb, []) := by
    dsimp [encoding, k, x, xb, NumericQueries.encoding]
    unfold Model.LocalQuery.encodeField
    rw [Model.Timed.encodeNat_pow_two]
    simp [FlexibleQuery.encode, TripleQuery.encode, TripleQuery.encodeField,
      Computability.encodeNat, Computability.encodeNum]
  have hrun : EvalsToInTime machine.step
      (FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        (encoding q) [] [] (fun _ => []) [])
      (some (cfg none .drop [] [] []
        (Computability.encodeNat (q.2 / 2^q.1))))
      (k + 2*(Computability.encodeNat (x / 2^k)).length + 4 +
        (3 * ((List.replicate k false ++ [true]).length + xb.length +
          ([] : List Bool).length) + 9)) := by
    rw [hinput]
    simpa [k, x] using h
  refine { hrun with steps_le_m := le_trans hrun.steps_le_m ?_ }
  dsimp [k, x, xb]
  unfold encoding
  rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
  simp only [List.length_nil, Nat.add_zero, Model.Timed.encodeNat_pow_two,
    List.length_append, List.length_replicate, List.length_cons]
  have hd := encodeNat_div_pow_two_length_le q.1 q.2
  omega


/-- A reusable genuine word transducer for dyadic HIGH. Its output bound is
explicit, so `WordLinearWitness.comp` can safely relay it into later machines. -/
def witness : WordLinearWitness encoding Computability.encodeNat
    (fun q : Nat × Nat => q.2 / 2 ^ q.1) where
  program := program
  coefficient := 8
  coefficient_pos := by omega
  outputCoefficient := 1
  output_length q := by
    apply le_trans (encodeNat_div_pow_two_length_le q.1 q.2)
    unfold encoding NumericQueries.encoding
    simp only [Model.LocalQuery.encodeField_length, List.length_append,
      List.length_nil, Nat.add_zero, Nat.mul_add, Nat.add_mul]
    omega
  run := run

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducer
