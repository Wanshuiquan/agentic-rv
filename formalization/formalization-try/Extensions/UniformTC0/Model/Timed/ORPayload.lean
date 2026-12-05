module

public import Extensions.UniformTC0.Model.Timed.ORMachine

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

def afterPrefix (s : State) (chunkBits : List Bool) : State :=
  if chunkBits = [] then s else remember s (some true)

@[simp] theorem afterPrefix_nil (s : State) : afterPrefix s [] = s := rfl
@[simp] theorem afterPrefix_cons (s : State) (bit : Bool) (bits : List Bool) :
    afterPrefix s (bit :: bits) = remember s (some true) := rfl

@[simp] theorem afterPrefix_remember (s : State) (bits : List Bool) :
    afterPrefix (remember s (some true)) bits = remember s (some true) := by
  cases bits <;> rfl

/-- Copy a payload prefix to both N stacks while retaining at least one
marker. The final payload transition is intentionally left to the caller. -/
def consumePayloadNPrefix (chunkBits : List Bool) (s : State)
    (rest markerTail np ns gp gs arg out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payloadN) s (chunkBits ++ rest)
        (List.replicate (chunkBits.length + 1) true ++ markerTail) np ns gp gs arg out)
      (some (cfg (some .payloadN) (afterPrefix s chunkBits) rest (true :: markerTail)
        (chunkBits.reverse ++ np) (chunkBits.reverse ++ ns) gp gs arg out)) chunkBits.length := by
  induction chunkBits generalizing s np ns gp gs with
  | nil =>
    simpa using EvalsToInTime.refl machine.step
      (cfg (some .payloadN) s rest (true :: markerTail) np ns gp gs arg out)
  | cons bit bits ih =>
    have hstep : EvalsToInTime machine.step
        (cfg (some .payloadN) s ((bit :: bits) ++ rest)
          (List.replicate ((bit :: bits).length + 1) true ++ markerTail) np ns gp gs arg out)
        (some (cfg (some .payloadN) (remember s (some true)) (bits ++ rest)
          (List.replicate (bits.length + 1) true ++ markerTail) (bit :: np) (bit :: ns) gp gs arg out)) 1 := by
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
      simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
      simpa [List.replicate_succ] using
        step_payloadN_more s bit (bits ++ rest)
          (List.replicate bits.length true ++ markerTail) np ns gp gs arg out
    have htail := ih (remember s (some true)) (bit :: np) (bit :: ns) gp gs
    have h := EvalsToInTime.trans machine.step 1 bits.length _ _ _ hstep htail
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h

/-- Copy a payload prefix to both Gate stacks while retaining at least one
marker. The final payload transition is intentionally left to the caller. -/
def consumePayloadGatePrefix (chunkBits : List Bool) (s : State)
    (rest markerTail np ns gp gs arg out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .payloadGate) s (chunkBits ++ rest)
        (List.replicate (chunkBits.length + 1) true ++ markerTail) np ns gp gs arg out)
      (some (cfg (some .payloadGate) (afterPrefix s chunkBits) rest (true :: markerTail)
        np ns (chunkBits.reverse ++ gp) (chunkBits.reverse ++ gs) arg out)) chunkBits.length := by
  induction chunkBits generalizing s np ns gp gs with
  | nil =>
    simpa using EvalsToInTime.refl machine.step
      (cfg (some .payloadGate) s rest (true :: markerTail) np ns gp gs arg out)
  | cons bit bits ih =>
    have hstep : EvalsToInTime machine.step
        (cfg (some .payloadGate) s ((bit :: bits) ++ rest)
          (List.replicate ((bit :: bits).length + 1) true ++ markerTail) np ns gp gs arg out)
        (some (cfg (some .payloadGate) (remember s (some true)) (bits ++ rest)
          (List.replicate (bits.length + 1) true ++ markerTail) np ns (bit :: gp) (bit :: gs) arg out)) 1 := by
      refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
      simp only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
      simpa [List.replicate_succ] using
        step_payloadGate_more s bit (bits ++ rest)
          (List.replicate bits.length true ++ markerTail) np ns gp gs arg out
    have htail := ih (remember s (some true)) np ns (bit :: gp) (bit :: gs)
    have h := EvalsToInTime.trans machine.step 1 bits.length _ _ _ hstep htail
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
