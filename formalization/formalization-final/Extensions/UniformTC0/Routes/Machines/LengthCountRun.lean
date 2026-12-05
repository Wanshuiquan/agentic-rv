module

public import Extensions.UniformTC0.Routes.Machines.LengthCount

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.LengthCount

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

/-- Increment an LSB-first binary word. -/
def inc : List Bool → List Bool
  | [] => [true]
  | false :: bits => true :: bits
  | true :: bits => false :: inc bits

/-- Exact carry-and-restore cost, excluding the preceding input-pop step. -/
def cost : List Bool → Nat
  | [] => 2
  | false :: _ => 2
  | true :: bits => cost bits + 2

def ones : List Bool → Nat
  | [] => 0
  | b :: bits => (if b then 1 else 0) + ones bits

theorem cost_potential (bits : List Bool) :
    cost bits + 2 * ones (inc bits) = 4 + 2 * ones bits := by
  induction bits with
  | nil => simp [cost, ones, inc]
  | cons b bits ih => cases b <;> simp [cost, ones, inc, ih] <;> omega

theorem false_replicate_comm' (r : Nat) (tail : List Bool) :
    List.replicate r false ++ false :: tail =
      false :: (List.replicate r false ++ tail) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simpa only [List.replicate_succ, List.cons_append] using congrArg (false :: ·) ih

def restoreRun (input counter : List Bool) (r : Nat) :
    EvalsToInTime machine.step
      (cfg (some .restore) input counter (List.replicate r false))
      (some (cfg (some .read) input (List.replicate r false ++ counter) []))
      (r+1) := by
  induction r generalizing counter with
  | zero => simpa using oneStep (step_restore_nil input counter)
  | succ r ih =>
    have hs := oneStep
      (step_restore_cons input counter (List.replicate r false))
    have h := EvalsToInTime.trans machine.step 1 (r+1) _ _ _ hs
      (ih (false :: counter))
    simpa [List.replicate_succ, List.cons_append, false_replicate_comm'] using h

theorem false_replicate_comm (r : Nat) (tail : List Bool) :
    List.replicate r false ++ false :: tail =
      false :: (List.replicate r false ++ tail) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simpa only [List.replicate_succ, List.cons_append] using congrArg (false :: ·) ih

def carryRun (input bits : List Bool) (r : Nat) :
    EvalsToInTime machine.step
      (cfg (some .carry) input bits (List.replicate r false))
      (some (cfg (some .read) input (List.replicate r false ++ inc bits) []))
      (cost bits + r) := by
  induction bits generalizing r with
  | nil =>
    have hs := oneStep (step_carry_nil input (List.replicate r false))
    have h := EvalsToInTime.trans machine.step 1 (r+1) _ _ _ hs
      (restoreRun input [true] r)
    simpa [cost, inc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | cons b bits ih =>
    cases b with
    | false =>
      have hs := oneStep
        (step_carry_false input bits (List.replicate r false))
      have h := EvalsToInTime.trans machine.step 1 (r+1) _ _ _ hs
        (restoreRun input (true :: bits) r)
      simpa [cost, inc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
    | true =>
      have hs := oneStep
        (step_carry_true input bits (List.replicate r false))
      have ht := ih (r+1)
      have h := EvalsToInTime.trans machine.step 1 (cost bits+(r+1)) _ _ _ hs ht
      have h' : EvalsToInTime machine.step
          (cfg (some .carry) input (true :: bits) (List.replicate r false))
          (some (cfg (some .read) input
            (List.replicate r false ++ false :: inc bits) []))
          (cost bits + (r+1) + 1) := by
        simpa [inc, List.replicate_succ, List.cons_append, List.append_assoc,
          false_replicate_comm] using h
      exact { h' with steps_le_m := le_trans h'.steps_le_m (by
        simp only [cost]
        omega) }

def addLength : List Bool → List Bool → List Bool
  | [], bits => bits
  | _ :: input, bits => addLength input (inc bits)

def runWords (input bits : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .read) input bits [])
      (some (cfg none [] (addLength input bits) []))
      (5*input.length + 2*ones bits + 1) := by
  induction input generalizing bits with
  | nil =>
    have h := oneStep (step_read_nil bits)
    exact { h with steps_le_m := le_trans h.steps_le_m (by simp [ones]) }
  | cons b input ih =>
    have hr := oneStep (step_read_cons b input bits [])
    have hc : EvalsToInTime machine.step
        (cfg (some .carry) input bits [])
        (some (cfg (some .read) input (inc bits) [])) (cost bits) := by
      simpa using carryRun input bits 0
    have hrc := EvalsToInTime.trans machine.step 1 (cost bits) _ _ _ hr hc
    have ht := ih (inc bits)
    have h := EvalsToInTime.trans machine.step (cost bits+1)
      (5*input.length+2*ones (inc bits)+1) _ _ _ hrc ht
    refine { h with steps_le_m := le_trans h.steps_le_m ?_ }
    have hp := cost_potential bits
    simp only [List.length_cons]
    omega

theorem init_eq (word : List Bool) :
    initList machine word = cfg (some .read) word [] [] := by
  simp [initList, machine, program, cfg, store]
  congr 1
  funext k
  cases k <;> rfl

theorem halt_eq (bits : List Bool) :
    haltList machine bits = cfg none [] bits [] := by
  simp [haltList, machine, program, cfg, store]
  congr 1
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.LengthCount
