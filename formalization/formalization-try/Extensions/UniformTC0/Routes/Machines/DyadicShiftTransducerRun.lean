module

public import Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
public import Extensions.UniformTC0.Model.QuerySize

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
open TripleScanner FlexibleQuery

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

def copyWord (left bits scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .copy left bits scratch out)
      (some (cfg (some .scan) .restore left [] (bits.reverse ++ scratch) out))
      (bits.length + 1) := by
  induction bits generalizing scratch with
  | nil => simpa using oneStep (step_copy_nil left scratch out)
  | cons b bits ih =>
    have h := EvalsToInTime.trans machine.step 1 (bits.length+1) _ _ _
      (oneStep (step_copy_cons b left bits scratch out)) (ih (b :: scratch))
    simpa [List.reverse_cons, List.append_assoc] using h

def restoreWord (left scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .restore left [] scratch out)
      (some (cfg (some .scan) .shift left [] [] (scratch.reverse ++ out)))
      (scratch.length + 1) := by
  induction scratch generalizing out with
  | nil => simpa using oneStep (step_restore_nil left out)
  | cons b scratch ih =>
    have h := EvalsToInTime.trans machine.step 1 (scratch.length+1) _ _ _
      (oneStep (step_restore_cons b left scratch out)) (ih (b :: out))
    simpa [List.reverse_cons, List.append_assoc] using h

def shiftWord (k : Nat) (out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .shift (List.replicate k false ++ [true]) [] [] out)
      (some (cfg none .start [] [] [] (List.replicate k false ++ out)))
      (k + 2) := by
  induction k generalizing out with
  | zero =>
    have h := EvalsToInTime.trans machine.step 1 1 _ _ _
      (oneStep (step_shift_true [] out)) (oneStep (step_boundary_nil out))
    simpa using h
  | succ k ih =>
    have h := EvalsToInTime.trans machine.step 1 (k+2) _ _ _
      (oneStep (step_shift_false (List.replicate k false ++ [true]) out))
      (ih (false :: out))
    have he : List.replicate k false ++ false :: out =
        List.replicate (k+1) false ++ out := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [he] at h
    simpa only [List.replicate_succ, List.cons_append, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

def drainWord (left out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .drain left [] [] out)
      (some (cfg none .start [] [] [] out)) (left.length + 1) := by
  induction left with
  | nil => simpa using oneStep (step_drain_nil out)
  | cons b left ih =>
    exact EvalsToInTime.trans machine.step 1 (left.length+1) _ _ _
      (oneStep (step_drain_cons b left out)) ih

/-- Complete scan, with zero canonicalization explicitly accounted for. -/
def scanPowerTwo (k : Nat) (bits : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .start (List.replicate k false ++ [true]) bits [] [])
      (some (cfg none .start [] [] []
        (if bits = [] then [] else List.replicate k false ++ bits)))
      (k + 2 * bits.length + 4) := by
  cases bits with
  | nil =>
    have h := EvalsToInTime.trans machine.step 1
      ((List.replicate k false ++ [true]).length+1) _ _ _
      (oneStep (step_start_nil (List.replicate k false ++ [true]) [] []))
      (drainWord (List.replicate k false ++ [true]) [])
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at h
    refine { h with steps_le_m := le_trans h.steps_le_m ?_ }
    simp
  | cons b bits =>
    let left := List.replicate k false ++ [true]
    have h1 := EvalsToInTime.trans machine.step 1 (bits.length+1) _ _ _
      (oneStep (step_start_cons b left bits [] [])) (copyWord left bits [b] [])
    have h2 := restoreWord left ((b :: bits).reverse) []
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at h2
    have h1' : EvalsToInTime machine.step
        (cfg (some .scan) .start left (b :: bits) [] [])
        (some (cfg (some .scan) .restore left [] (b :: bits).reverse []))
        (bits.length+1+1) := by
      simpa [List.reverse_cons] using h1
    have h3 := EvalsToInTime.trans machine.step (bits.length+1+1)
      ((b :: bits).length+1) _ _ _ h1' h2
    have h4 := EvalsToInTime.trans machine.step
      (((b :: bits).length+1)+(bits.length+1+1)) (k+2) _ _ _ h3
      (shiftWord k (b :: bits))
    simpa [left, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add,
      Nat.mul_succ, two_mul] using h4

theorem encodeNat_mul_pow_two (k n : Nat) (hn : n ≠ 0) :
    Computability.encodeNat (n * 2^k) =
      List.replicate k false ++ Computability.encodeNat n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : n * 2^k ≠ 0 := Nat.mul_ne_zero hn (pow_ne_zero _ (by omega))
    rw [show n * 2^(k+1) = Nat.bit false (n * 2^k) by simp [Nat.bit]; ring]
    rw [DyadicSliceDropTransducer.encodeNat_bit false _ (by omega), ih]
    simp [List.replicate_succ]

theorem encoded_shift (k n : Nat) :
    (if Computability.encodeNat n = [] then [] else
      List.replicate k false ++ Computability.encodeNat n) =
      Computability.encodeNat (n * 2^k) := by
  by_cases hn : n = 0
  · subst n; simp [Computability.encodeNat, Computability.encodeNum]
  · have hne : Computability.encodeNat n ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [Model.encodeNat_length] at hlen
      have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
      simp at hlen
      omega
    rw [if_neg hne, encodeNat_mul_pow_two k n hn]

theorem init_eq (word : List Bool) :
    initList machine word =
      FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        word [] [] (fun _ => []) [] := FlexibleQuery.init_eq control scan word

theorem halt_eq (out : List Bool) :
    haltList machine out = cfg none .start [] [] [] out := by
  simp [haltList, cfg, machine, FlexibleQuery.scanCfg, FlexibleQuery.cfg,
    FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.store, initialState]
  congr 1; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducer
