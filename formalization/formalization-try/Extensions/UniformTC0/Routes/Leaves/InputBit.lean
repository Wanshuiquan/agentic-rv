module

public import Extensions.UniformTC0.Routes.Composition.Depth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.InputBit

open Model Model.IndexedCircuit

noncomputable section

/-- One actual input gate at a fixed ambient port. -/
def circuit (N : Nat) (i : Fin N) : IndexedCircuit N where
  gateCount := 1
  kind _ := .input i
  edge _ _ := false
  output := 0
  edge_lt := by simp

@[simp] theorem circuit_gateCount (N : Nat) (i : Fin N) :
    (circuit N i).gateCount = 1 := rfl

@[simp] theorem circuit_wellFormed (N : Nat) (i : Fin N) :
    (circuit N i).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [circuit]
  · intro gate value h
    simp [circuit] at h
  · intro gate h
    simp [circuit] at h
  · intro gate cutoff h
    simp [circuit] at h

theorem circuit_depthAtMost (N : Nat) (i : Fin N) :
    (circuit N i).DepthAtMost 0 := by
  intro parent child path
  obtain ⟨middle, hedge, _⟩ :=
    RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
  simp [circuit] at hedge

@[simp] theorem evaluation_output (N : Nat) (i : Fin N) (input : Fin N → Bool) :
    (circuit N i).evaluation input (circuit N i).output = input i := by
  rw [(circuit N i).evaluation_eq]
  rfl

@[simp] theorem accepts_iff (N : Nat) (i : Fin N) (input : Fin N → Bool) :
    (circuit N i).Accepts input ↔ input i = true := by
  rw [(circuit N i).accepts_iff_evaluation_output, evaluation_output]

/-- A fixed-port zero test: input gate zero, negation gate one. -/
abbrev isFalse (N : Nat) (i : Fin N) : IndexedCircuit N where
  gateCount := 2
  kind
    | ⟨0, _⟩ => .input i
    | ⟨1, _⟩ => .neg
  edge parent child := decide (parent.val = 1 ∧ child.val = 0)
  output := 1
  edge_lt := by
    intro parent child h
    simp only [decide_eq_true_eq] at h
    omega

@[simp] theorem isFalse_gateCount (N : Nat) (i : Fin N) :
    (isFalse N i).gateCount = 2 := rfl

@[simp] theorem isFalse_wellFormed (N : Nat) (i : Fin N) :
    (isFalse N i).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gate index hkind child
    fin_cases gate
    · simp [isFalse]
    · simp [isFalse] at hkind
  · intro gate value hkind child
    fin_cases gate <;> simp [isFalse] at hkind
  · intro gate hkind
    fin_cases gate
    · simp [isFalse] at hkind
    · refine ⟨0, by simp [isFalse], ?_⟩
      intro child hchild
      simpa [isFalse] using hchild
  · intro gate cutoff hkind
    fin_cases gate <;> simp [isFalse] at hkind

theorem isFalse_depthAtMost (N : Nat) (i : Fin N) :
    (isFalse N i).DepthAtMost 1 := by
  intro parent child path
  obtain ⟨middle, hedge, rest⟩ :=
    RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
  have hm : middle.val = 0 := by simp [isFalse] at hedge; omega
  obtain ⟨last, hedge', _⟩ :=
    RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ rest
  simp [isFalse, hm] at hedge'

@[simp] theorem isFalse_evaluation_output (N : Nat) (i : Fin N)
    (input : Fin N → Bool) :
    (isFalse N i).evaluation input (isFalse N i).output = !input i := by
  have hinput : (isFalse N i).evaluation input (0 : Fin 2) = input i := by
    rw [(isFalse N i).evaluation_eq]
  rw [(isFalse N i).evaluation_eq]
  change decide ((isFalse N i).trueFanIn ((isFalse N i).evaluation input) 1 = 0) = _
  unfold IndexedCircuit.trueFanIn
  simp [isFalse, hinput]

@[simp] theorem isFalse_accepts_iff (N : Nat) (i : Fin N)
    (input : Fin N → Bool) :
    (isFalse N i).Accepts input ↔ input i = false := by
  rw [(isFalse N i).accepts_iff_evaluation_output, isFalse_evaluation_output]
  cases input i <;> simp

end

end RV.Extensions.UniformTC0.Routes.Leaves.InputBit
