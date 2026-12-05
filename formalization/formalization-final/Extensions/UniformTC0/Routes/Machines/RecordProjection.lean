module

public import Extensions.UniformTC0.Routes.Machines.WordLinearWitness

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
noncomputable section
open Embedding

inductive Stack where | input | markers | buffer | output
deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [Stack.input, Stack.markers, Stack.buffer, Stack.output]
    (by intro s; cases s <;> simp)
inductive Label where | unary | payload | restore | cleanup | done
deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofList [Label.unary, Label.payload, Label.restore, Label.cleanup, Label.done]
    (by intro l; cases l <;> simp)

structure State (selected : Nat) where
  field : Fin (selected+1)
  remembered : Option Bool := none
  empty : Bool := false
deriving DecidableEq

def stateEquiv (selected : Nat) : State selected ≃ Fin (selected + 1) × Option Bool × Bool where
  toFun s := (s.field, s.remembered, s.empty)
  invFun x := { field := x.1, remembered := x.2.1, empty := x.2.2 }
  left_inv := by intro s; cases s; rfl
  right_inv := by intro x; rcases x with ⟨field, remembered, empty⟩; rfl

noncomputable instance (selected : Nat) : Fintype (State selected) :=
  Fintype.ofEquiv (Fin (selected + 1) × Option Bool × Bool) ((stateEquiv selected).symm)

def initialState (selected : Nat) : State selected := { field := 0 }
def remember {selected : Nat} (s : State selected) (symbol : Option Bool) : State selected :=
  { s with remembered := symbol, empty := symbol.isNone }
def reset {selected : Nat} (s : State selected) : State selected :=
  { s with remembered := none, empty := false }
def advance {selected : Nat} (s : State selected) : State selected :=
  if h : s.field.val < selected then
    { field := ⟨s.field.val+1, by omega⟩ }
  else reset s
def rememberedBit {selected : Nat} (s : State selected) : Bool :=
  s.remembered.getD false

def program (selected : Nat) : BoolMachine where
  K := Stack
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .unary
  σ := State selected
  initialState := initialState selected
  m
    | .unary => .pop .input remember <| .branch (fun s => s.remembered == some true)
        (.push .markers (fun _ => true) <| .load reset <| .goto (fun _ => .unary))
        (.load reset <| .goto (fun _ => .payload))
    | .payload => .pop .markers remember <| .branch State.empty
        (.branch (fun s => decide (s.field.val < selected))
          (.load advance <| .goto (fun _ => .unary))
          (.load reset <| .goto (fun _ => .restore)))
        (.pop .input remember <| .branch (fun s => decide (s.field.val = selected))
          (.push .buffer rememberedBit <| .load reset <| .goto (fun _ => .payload))
          (.load reset <| .goto (fun _ => .payload)))
    | .restore => .pop .buffer remember <| .branch State.empty
        (.load reset <| .goto (fun _ => .cleanup))
        (.push .output rememberedBit <| .load reset <| .goto (fun _ => .restore))
    | .cleanup => .pop .input remember <| .branch State.empty
        (.load (fun _ => initialState selected) <| .goto (fun _ => .done))
        (.load reset <| .goto (fun _ => .cleanup))
    | .done => .halt

abbrev machine (selected : Nat) := (program selected).finTM2

def cfg (selected : Nat) (label : Option Label) (state : State selected)
    (input markers buffer output : List Bool) : (machine selected).Cfg where
  l := label
  var := state
  stk
    | .input => input
    | .markers => markers
    | .buffer => buffer
    | .output => output

def stateAt (selected p : Nat) (h : p ≤ selected) : State selected :=
  { field := ⟨p, by omega⟩ }

def oneStep {selected : Nat} {a b : (machine selected).Cfg}
    (h : (machine selected).step a = some b) :
    EvalsToInTime (machine selected).step a (some b) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

@[simp] theorem step_unary_true (selected p : Nat) (hp : p ≤ selected)
    (i m b o : List Bool) :
    (machine selected).step (cfg selected (some .unary) (stateAt selected p hp) (true::i) m b o) =
      some (cfg selected (some .unary) (stateAt selected p hp) i (true::m) b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_unary_false (selected p : Nat) (hp : p ≤ selected)
    (i m b o : List Bool) :
    (machine selected).step (cfg selected (some .unary) (stateAt selected p hp) (false::i) m b o) =
      some (cfg selected (some .payload) (stateAt selected p hp) i m b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_payload_skip (selected p : Nat) (hp : p < selected) (x : Bool)
    (i m b o : List Bool) :
    (machine selected).step
      (cfg selected (some .payload) (stateAt selected p (Nat.le_of_lt hp)) (x::i) (true::m) b o) =
      some (cfg selected (some .payload) (stateAt selected p (Nat.le_of_lt hp)) i m b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, reset, hp.ne, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_payload_keep (selected : Nat) (x : Bool) (i m b o : List Bool) :
    (machine selected).step
      (cfg selected (some .payload) (stateAt selected selected le_rfl) (x::i) (true::m) b o) =
      some (cfg selected (some .payload) (stateAt selected selected le_rfl) i m (x::b) o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, rememberedBit, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_payload_next (selected p : Nat) (hp : p < selected)
    (i b o : List Bool) :
    (machine selected).step
      (cfg selected (some .payload) (stateAt selected p (Nat.le_of_lt hp)) i [] b o) =
      some (cfg selected (some .unary) (stateAt selected (p+1) (by omega)) i [] b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, advance, reset, hp, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_payload_restore (selected : Nat) (i b o : List Bool) :
    (machine selected).step
      (cfg selected (some .payload) (stateAt selected selected le_rfl) i [] b o) =
      some (cfg selected (some .restore) (stateAt selected selected le_rfl) i [] b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_restore_cons (selected : Nat) (x : Bool) (i m b o : List Bool) :
    (machine selected).step
      (cfg selected (some .restore) (stateAt selected selected le_rfl) i m (x::b) o) =
      some (cfg selected (some .restore) (stateAt selected selected le_rfl) i m b (x::o)) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, rememberedBit, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_restore_nil (selected : Nat) (i m o : List Bool) :
    (machine selected).step
      (cfg selected (some .restore) (stateAt selected selected le_rfl) i m [] o) =
      some (cfg selected (some .cleanup) (stateAt selected selected le_rfl) i m [] o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_cleanup_cons (selected : Nat) (x : Bool) (i m b o : List Bool) :
    (machine selected).step
      (cfg selected (some .cleanup) (stateAt selected selected le_rfl) (x::i) m b o) =
      some (cfg selected (some .cleanup) (stateAt selected selected le_rfl) i m b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, reset, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_cleanup_nil (selected : Nat) (m b o : List Bool) :
    (machine selected).step
      (cfg selected (some .cleanup) (stateAt selected selected le_rfl) [] m b o) =
      some (cfg selected (some .done) (initialState selected) [] m b o) := by
  simp [machine, program, cfg, stateAt, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, remember, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

@[simp] theorem step_done (selected : Nat) (s : State selected) (i m b o : List Bool) :
    (machine selected).step (cfg selected (some .done) s i m b o) =
      some (cfg selected none s i m b o) := by
  simp [machine, program, cfg, FinTM2.step, BoolMachine.finTM2, TM2.step,
    TM2.stepAux, Function.update]
  congr 2

end
end RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
