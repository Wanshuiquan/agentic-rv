module

public import Extensions.UniformTC0.Routes.Totalization.Base

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Totalization
open Model Model.IndexedCircuit

/-- Wire each input port to an explicitly chosen bit of the ambient input.
Repeated ports are permitted; the circuit graph and output address are unchanged. -/
abbrev mapInputs {m n : Nat} (ports : Fin m → Fin n) (C : IndexedCircuit m) :
    IndexedCircuit n where
  gateCount := C.gateCount
  kind q := match C.kind q with
    | .input i => .input (ports i)
    | .const b => .const b
    | .neg => .neg
    | .threshold t => .threshold t
  edge := C.edge
  output := C.output
  edge_lt := C.edge_lt

@[simp] theorem mapInputs_trueFanIn {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) (v : Fin C.gateCount → Bool) (q : Fin C.gateCount) :
    (mapInputs ports C).trueFanIn v q = C.trueFanIn v q := rfl

theorem mapInputs_isEvaluation {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) (input : Fin n → Bool) (v : Fin C.gateCount → Bool) :
    (mapInputs ports C).IsEvaluation input v ↔
      C.IsEvaluation (fun i => input (ports i)) v := by
  unfold IsEvaluation GateEquation
  apply forall_congr'
  intro q
  cases hq : C.kind q <;> simp [mapInputs,hq] <;> rfl

@[simp] theorem mapInputs_evaluation {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) (input : Fin n → Bool) (q : Fin C.gateCount) :
    (mapInputs ports C).evaluation input q =
      C.evaluation (fun i => input (ports i)) q := by
  have hv := (mapInputs_isEvaluation ports C input _).mp
    ((mapInputs ports C).evaluation_isEvaluation input)
  exact congrFun (C.eq_of_isEvaluation hv (C.evaluation_isEvaluation _)) q

@[simp] theorem mapInputs_accepts {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) (input : Fin n → Bool) :
    (mapInputs ports C).Accepts input ↔ C.Accepts (fun i => input (ports i)) := by
  rw [accepts_iff_evaluation_output, accepts_iff_evaluation_output]
  exact congrArg (fun b : Bool => b = true) (mapInputs_evaluation ports C input C.output) |>.to_iff

@[simp] theorem mapInputs_wellFormed {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) (hw : C.WellFormed) : (mapInputs ports C).WellFormed := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q i hk child
    cases hq : C.kind q with
    | input j => exact hw.1 q j hq child
    | const b => simp [mapInputs,hq] at hk
    | neg => simp [mapInputs,hq] at hk
    | threshold t => simp [mapInputs,hq] at hk
  · intro q b hk child
    cases hq : C.kind q with
    | const value => exact hw.2.1 q value hq child
    | input j => simp [mapInputs,hq] at hk
    | neg => simp [mapInputs,hq] at hk
    | threshold t => simp [mapInputs,hq] at hk
  · intro q hk
    cases hq : C.kind q with
    | neg => exact hw.2.2.1 q hq
    | input j => simp [mapInputs,hq] at hk
    | const b => simp [mapInputs,hq] at hk
    | threshold t => simp [mapInputs,hq] at hk
  · intro q cutoff hk
    cases hq : C.kind q with
    | threshold t =>
      have ht : t = cutoff := by simpa [mapInputs,hq] using hk
      subst cutoff
      exact hw.2.2.2 q t hq
    | input j => simp [mapInputs,hq] at hk
    | const b => simp [mapInputs,hq] at hk
    | neg => simp [mapInputs,hq] at hk

theorem mapInputs_path {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) {length : Nat} {p q : Fin (mapInputs ports C).gateCount}
    (h : (mapInputs ports C).EdgePath length p q) : C.EdgePath length p q := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons he ih

@[simp] theorem mapInputs_depth {m n : Nat} (ports : Fin m → Fin n)
    (C : IndexedCircuit m) (d : Nat) (hd : C.DepthAtMost d) :
    (mapInputs ports C).DepthAtMost d := by
  intro p q h
  exact hd p q (mapInputs_path ports C h)

end RV.Extensions.UniformTC0.Routes.Totalization
