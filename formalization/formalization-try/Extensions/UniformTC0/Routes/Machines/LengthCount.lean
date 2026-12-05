module

public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness
public import Extensions.UniformTC0.Routes.Machines.LowTransducerComplete

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.LengthCount

inductive Stack where
  | input | counter | scratch
  deriving DecidableEq
inductive Phase where
  | read | carry | restore
  deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.input, .counter, .scratch] (by intro k; cases k <;> simp)

instance : Fintype Phase :=
  Fintype.ofList [.read, .carry, .restore] (by intro p; cases p <;> simp)

def store (input counter scratch : List Bool) : Stack → List Bool
  | .input => input
  | .counter => counter
  | .scratch => scratch

/-- A binary counter incremented once per consumed input bit. Only the low
carry prefix is traversed. The amortized proof charges those moves explicitly. -/
abbrev program : Embedding.BoolMachine where
  K := Stack
  k₀ := .input
  k₁ := .counter
  Λ := Phase
  main := .read
  σ := Option Bool
  initialState := none
  m
    | .read => .pop .input (fun _ b => b) <| .branch Option.isNone
        (.load (fun _ => none) .halt)
        (.load (fun _ => none) <| .goto (fun _ => .carry))
    | .carry => .pop .counter (fun _ b => b) <| .branch (fun b => b.getD false)
        (.push .scratch (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => .carry))
        (.push .counter (fun _ => true) <| .load (fun _ => none) <| .goto (fun _ => .restore))
    | .restore => .pop .scratch (fun _ b => b) <| .branch Option.isNone
        (.load (fun _ => none) <| .goto (fun _ => .read))
        (.push .counter (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => .restore))
abbrev machine := program.finTM2

def cfg (phase : Option Phase) (input counter scratch : List Bool) : machine.Cfg :=
  ⟨phase, none, store input counter scratch⟩

theorem step_read_cons (b : Bool) (input counter scratch : List Bool) :
    machine.step (cfg (some .read) (b :: input) counter scratch) =
      some (cfg (some .carry) input counter scratch) := by
  cases b <;> simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_read_nil (counter : List Bool) :
    machine.step (cfg (some .read) [] counter []) =
      some (cfg none [] counter []) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_carry_nil (input scratch : List Bool) :
    machine.step (cfg (some .carry) input [] scratch) =
      some (cfg (some .restore) input [true] scratch) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_carry_false (input counter scratch : List Bool) :
    machine.step (cfg (some .carry) input (false :: counter) scratch) =
      some (cfg (some .restore) input (true :: counter) scratch) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_carry_true (input counter scratch : List Bool) :
    machine.step (cfg (some .carry) input (true :: counter) scratch) =
      some (cfg (some .carry) input counter (false :: scratch)) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_cons (input counter scratch : List Bool) :
    machine.step (cfg (some .restore) input counter (false :: scratch)) =
      some (cfg (some .restore) input (false :: counter) scratch) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_nil (input counter : List Bool) :
    machine.step (cfg (some .restore) input counter []) =
      some (cfg (some .read) input counter []) := by
  simp [machine, program, cfg, store, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
  congr 2; funext k; cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.LengthCount
