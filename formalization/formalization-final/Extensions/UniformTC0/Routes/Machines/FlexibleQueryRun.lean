module

public import Extensions.UniformTC0.Routes.Machines.FlexibleQuery

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery

open TripleScanner

def readUnary (A : Automaton) (scan : Scan A) (p : Fin 3) (k : Nat)
    (input markers buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    EvalsToInTime (machine A scan).step
      (cfg A scan (some (.unary p)) A.initial
        (List.replicate k true ++ false :: input) markers buffer fields out)
      (some (cfg A scan (some (.payload p)) A.initial input
        (List.replicate k true ++ markers) buffer fields out)) (k+1) := by
  induction k generalizing markers with
  | zero => exact { steps := 1, evals_in_steps := step_delimiter A scan p input markers buffer fields out,
                    steps_le_m := le_rfl }
  | succ k ih =>
    have hs : EvalsToInTime (machine A scan).step
        (cfg A scan (some (.unary p)) A.initial
          (true :: (List.replicate k true ++ false :: input)) markers buffer fields out)
        (some (cfg A scan (some (.unary p)) A.initial
          (List.replicate k true ++ false :: input) (true :: markers) buffer fields out)) 1 :=
      { steps := 1, evals_in_steps := step_unary_bit A scan p _ _ _ _ _, steps_le_m := le_rfl }
    have h := EvalsToInTime.trans (machine A scan).step 1 (k+1) _ _ _ hs (ih (true :: markers))
    have he : List.replicate k true ++ true :: markers = List.replicate (k+1) true ++ markers := by
      rw [List.replicate_succ']
      simp [List.append_assoc]
    rw [he] at h
    simpa only [List.replicate_succ, List.cons_append] using h

def readPayload (A : Automaton) (scan : Scan A) (p : Fin 3) (bits : List Bool)
    (input buffer : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    EvalsToInTime (machine A scan).step
      (cfg A scan (some (.payload p)) A.initial (bits ++ input)
        (List.replicate bits.length true) buffer fields out)
      (some (cfg A scan (some (.restore p)) A.initial input []
        (bits.reverse ++ buffer) fields out)) (bits.length+1) := by
  induction bits generalizing buffer with
  | nil => exact { steps := 1, evals_in_steps := step_payload_done A scan p input buffer fields out,
                   steps_le_m := le_rfl }
  | cons b bits ih =>
    have hs : EvalsToInTime (machine A scan).step
        (cfg A scan (some (.payload p)) A.initial (b :: (bits ++ input))
          (true :: List.replicate bits.length true) buffer fields out)
        (some (cfg A scan (some (.payload p)) A.initial (bits ++ input)
          (List.replicate bits.length true) (b :: buffer) fields out)) 1 :=
      { steps := 1, evals_in_steps := step_payload_bit A scan p b _ _ _ _ _, steps_le_m := le_rfl }
    have h := EvalsToInTime.trans (machine A scan).step 1 (bits.length+1) _ _ _ hs (ih (b :: buffer))
    simpa only [List.length_cons, List.replicate_succ, List.cons_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using h

def restoreBuffer (A : Automaton) (scan : Scan A) (p : Fin 3) (bits : List Bool)
    (input : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    EvalsToInTime (machine A scan).step
      (cfg A scan (some (.restore p)) A.initial input [] bits fields out)
      (some (cfg A scan (some (afterField p)) A.initial input [] []
        (Function.update fields p (bits.reverse ++ fields p)) out)) (bits.length+1) := by
  induction bits generalizing fields with
  | nil =>
    simpa using (show EvalsToInTime (machine A scan).step
      (cfg A scan (some (.restore p)) A.initial input [] [] fields out)
      (some (cfg A scan (some (afterField p)) A.initial input [] [] fields out)) 1 from
      { steps := 1, evals_in_steps := step_restore_done A scan p input fields out, steps_le_m := le_rfl })
  | cons b bits ih =>
    have hs : EvalsToInTime (machine A scan).step
        (cfg A scan (some (.restore p)) A.initial input [] (b :: bits) fields out)
        (some (cfg A scan (some (.restore p)) A.initial input [] bits
          (Function.update fields p (b :: fields p)) out)) 1 :=
      { steps := 1, evals_in_steps := step_restore_bit A scan p b _ _ _ _, steps_le_m := le_rfl }
    have h := EvalsToInTime.trans (machine A scan).step 1 (bits.length+1) _ _ _ hs
      (ih (Function.update fields p (b :: fields p)))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Function.update_self, Function.update_idem] using h

def encodeField (bits : List Bool) : List Bool :=
  List.replicate bits.length true ++ false :: bits

/-- Parse a complete self-delimiting field and restore its original bit order.
All parser work stacks are empty at the phase boundary. -/
def readField (A : Automaton) (scan : Scan A) (p : Fin 3) (bits : List Bool)
    (input : List Bool) (fields : Fin 3 → List Bool) (out : List Bool) :
    EvalsToInTime (machine A scan).step
      (cfg A scan (some (.unary p)) A.initial (encodeField bits ++ input) [] [] fields out)
      (some (cfg A scan (some (afterField p)) A.initial input [] []
        (Function.update fields p (bits ++ fields p)) out)) (3*bits.length+3) := by
  have hu := readUnary A scan p bits.length (bits ++ input) [] [] fields out
  have hp := readPayload A scan p bits input [] fields out
  have hr := restoreBuffer A scan p bits.reverse input fields out
  simp only [List.append_nil] at hu hp
  simp only [List.reverse_reverse, List.length_reverse] at hr
  have hup := EvalsToInTime.trans (machine A scan).step (bits.length+1) (bits.length+1) _ _ _ hu hp
  have h := EvalsToInTime.trans (machine A scan).step ((bits.length+1)+(bits.length+1))
    (bits.length+1) _ _ _ hup hr
  have hb : (bits.length+1) + ((bits.length+1)+(bits.length+1)) = 3*bits.length+3 := by omega
  rw [hb] at h
  simpa only [encodeField, List.append_assoc, List.cons_append] using h

end RV.Extensions.UniformTC0.Routes.Machines.FlexibleQuery
