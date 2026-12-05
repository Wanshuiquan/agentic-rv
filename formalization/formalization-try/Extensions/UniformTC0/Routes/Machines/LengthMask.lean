module

public import Extensions.UniformTC0.Routes.Machines.WordConditional
public import Extensions.UniformTC0.Model.Timed.DyadicWidth
public import Extensions.UniformTC0.Model.QuerySize

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.LengthMask
open Embedding

/-- Read one input symbol per zero output bit. The initial high bit is a
literal; all runtime state and labels are finite. -/
abbrev program : BoolMachine where
  K := Bool
  k₀ := false
  k₁ := true
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m
    | false => .push true (fun _ => true) (.goto (fun _ => true))
    | true => .pop false (fun _ x => x) <| .branch Option.isNone
        (.load (fun _ => none) .halt)
        (.push true (fun _ => false) (.goto (fun _ => true)))

abbrev machine := program.finTM2

def cfg (l : Option Bool) (s : Option Bool) (input output : List Bool) : machine.Cfg where
  l := l
  var := s
  stk k := if k then output else input

theorem step_cons (s : Option Bool) (b : Bool) (input output : List Bool) :
    machine.step (cfg (some true) s (b::input) output) =
      some (cfg (some true) (some b) input (false::output)) := by
  simp [FinTM2.step, machine, program, cfg, TM2.step, TM2.stepAux, Function.update]
  congr 2
  funext k
  cases k <;> rfl

theorem step_nil (s : Option Bool) (output : List Bool) :
    machine.step (cfg (some true) s [] output) = some (cfg none none [] output) := by
  simp [FinTM2.step, machine, program, cfg, TM2.step, TM2.stepAux, Function.update]
  congr 2
  funext k
  cases k <;> rfl

theorem zero_cons (n : Nat) (tail : List Bool) :
    List.replicate n false ++ false :: tail = false :: (List.replicate n false ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append] using congrArg (false :: ·) ih

def consume (s : Option Bool) (input output : List Bool) :
    EvalsToInTime machine.step (cfg (some true) s input output)
      (some (cfg none none [] (List.replicate input.length false ++ output)))
      (input.length+1) := by
  induction input generalizing s output with
  | nil => exact { steps := 1, evals_in_steps := step_nil s output, steps_le_m := le_rfl }
  | cons b input ih =>
      have hs : EvalsToInTime machine.step (cfg (some true) s (b::input) output)
          (some (cfg (some true) (some b) input (false::output))) 1 :=
        { steps := 1, evals_in_steps := step_cons s b input output, steps_le_m := le_rfl }
      have h := EvalsToInTime.trans machine.step 1 (input.length+1) _ _ _ hs
        (ih (some b) (false::output))
      convert h using 1 <;> simp [List.replicate_succ, zero_cons]

def run (input : List Bool) :
    EvalsToInTime machine.step (initList machine input)
      (some (haltList machine (List.replicate input.length false ++ [true])))
      (input.length+2) := by
  have hs : machine.step (initList machine input) = some (cfg (some true) none input [true]) := by
    simp [FinTM2.step, machine, program, initList, cfg, TM2.step, TM2.stepAux, Function.update]
    congr 2
    funext k
    cases k <;> rfl
  have hfirst : EvalsToInTime machine.step (initList machine input)
      (some (cfg (some true) none input [true])) 1 :=
    { steps := 1, evals_in_steps := hs, steps_le_m := le_rfl }
  have ho (bits : List Bool) : cfg none none [] bits = haltList machine bits := by
    simp [haltList, cfg, machine, program]
    rfl
  have h := EvalsToInTime.trans machine.step 1 (input.length+1) _ _ _ hfirst
    (consume none input [true])
  simpa only [ho] using h

/-- Binary representation of the next power of two above a natural number.
For zero this convention returns one. No binary length counter is computed. -/
def witness : WordLinearWitness Computability.encodeNat Computability.encodeNat
    (fun n => 2 ^ n.size) where
  program := program
  coefficient := 2
  coefficient_pos := by decide
  outputCoefficient := 2
  output_length n := by
    simp only [Model.Timed.encodeNat_pow_two, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, Model.encodeNat_length]
    omega
  run n := by
    have h := run (Computability.encodeNat n)
    rw [Model.encodeNat_length, ← Model.Timed.encodeNat_pow_two] at h
    exact {h with steps_le_m := by have := h.steps_le_m; rw [Model.encodeNat_length]; omega}

/-- The mask is the strict next binary power for every positive value. -/
theorem size_eq_log2_add_one (n : Nat) (hn : 0 < n) : n.size = n.log2+1 := by
  rw [Nat.log2_eq_log_two]
  have hu : n.size ≤ Nat.log 2 n + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have hl : Nat.log 2 n < n.size :=
    Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  omega

end RV.Extensions.UniformTC0.Routes.Machines.LengthMask
