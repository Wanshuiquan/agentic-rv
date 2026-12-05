module

public import Extensions.UniformTC0.Routes.Composition.Evaluation

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Composition

open Model Model.IndexedCircuit

noncomputable section

variable {n : Nat}

theorem binaryThreshold_wellFormed (C D : IndexedCircuit n) (cutoff : Nat)
    (hC : C.WellFormed) (hD : D.WellFormed)
    (hcutoff : cutoff ≤ C.gateCount + D.gateCount + 2) :
    (binaryThreshold C D cutoff).WellFormed := by
  constructor
  · intro gate index hkind child
    change binaryKind C D cutoff gate = .input index at hkind
    change binaryEdge C D gate child = false
    rcases gate_cases C D gate with ⟨p, rfl⟩ | ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .input index := by
        simpa [binaryKind, leftGate] using hkind
      rcases gate_cases C D child with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
      · simpa [binaryEdge, leftGate] using hC.1 p index hp q
      · simp [binaryEdge, leftGate, rightGate]
      · simp [binaryEdge, leftGate, binaryRoot]
    · have hp : D.kind p = .input index := by
        simpa [binaryKind, rightGate] using hkind
      rcases gate_cases C D child with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
      · simp [binaryEdge, leftGate, rightGate]
      · simpa [binaryEdge, rightGate] using hD.1 p index hp q
      · simp [binaryEdge, rightGate, binaryRoot]
    · simp [binaryKind, binaryRoot] at hkind
  constructor
  · intro gate value hkind child
    change binaryKind C D cutoff gate = .const value at hkind
    change binaryEdge C D gate child = false
    rcases gate_cases C D gate with ⟨p, rfl⟩ | ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .const value := by
        simpa [binaryKind, leftGate] using hkind
      rcases gate_cases C D child with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
      · simpa [binaryEdge, leftGate] using hC.2.1 p value hp q
      · simp [binaryEdge, leftGate, rightGate]
      · simp [binaryEdge, leftGate, binaryRoot]
    · have hp : D.kind p = .const value := by
        simpa [binaryKind, rightGate] using hkind
      rcases gate_cases C D child with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
      · simp [binaryEdge, leftGate, rightGate]
      · simpa [binaryEdge, rightGate] using hD.2.1 p value hp q
      · simp [binaryEdge, rightGate, binaryRoot]
    · simp [binaryKind, binaryRoot] at hkind
  constructor
  · intro gate hkind
    change binaryKind C D cutoff gate = .neg at hkind
    rcases gate_cases C D gate with ⟨p, rfl⟩ | ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .neg := by
        simpa [binaryKind, leftGate] using hkind
      obtain ⟨q, hq, hu⟩ := hC.2.2.1 p hp
      refine ⟨leftGate C D q, ?_, ?_⟩
      · change binaryEdge C D (leftGate C D p) (leftGate C D q) = true
        simpa [binaryEdge, leftGate] using hq
      · intro other hother
        change binaryEdge C D (leftGate C D p) other = true at hother
        rcases gate_cases C D other with ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl
        · exact congrArg (leftGate C D) (hu r (by
            simpa [binaryEdge, leftGate] using hother))
        · simp [binaryEdge, leftGate, rightGate] at hother
        · simp [binaryEdge, leftGate, binaryRoot] at hother
    · have hp : D.kind p = .neg := by
        simpa [binaryKind, rightGate] using hkind
      obtain ⟨q, hq, hu⟩ := hD.2.2.1 p hp
      refine ⟨rightGate C D q, ?_, ?_⟩
      · change binaryEdge C D (rightGate C D p) (rightGate C D q) = true
        simpa [binaryEdge, rightGate] using hq
      · intro other hother
        change binaryEdge C D (rightGate C D p) other = true at hother
        rcases gate_cases C D other with ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl
        · simp [binaryEdge, leftGate, rightGate] at hother
        · exact congrArg (rightGate C D) (hu r (by
            simpa [binaryEdge, rightGate] using hother))
        · simp [binaryEdge, rightGate, binaryRoot] at hother
    · simp [binaryKind, binaryRoot] at hkind
  · intro gate k hkind
    change binaryKind C D cutoff gate = .threshold k at hkind
    rcases gate_cases C D gate with ⟨p, rfl⟩ | ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .threshold k := by
        simpa [binaryKind, leftGate] using hkind
      change k ≤ C.gateCount + D.gateCount + 2
      exact (hC.2.2.2 p k hp).trans (by omega)
    · have hp : D.kind p = .threshold k := by
        simpa [binaryKind, rightGate] using hkind
      change k ≤ C.gateCount + D.gateCount + 2
      exact (hD.2.2.2 p k hp).trans (by omega)
    · have hk : k = cutoff := by
        simpa [binaryKind, binaryRoot] using hkind.symm
      subst k
      exact hcutoff

def or2 (C D : IndexedCircuit n) : IndexedCircuit n :=
  binaryThreshold C D 1

def and2 (C D : IndexedCircuit n) : IndexedCircuit n :=
  binaryThreshold C D 2

theorem or2_wellFormed (C D : IndexedCircuit n)
    (hC : C.WellFormed) (hD : D.WellFormed) :
    (or2 C D).WellFormed := by
  apply binaryThreshold_wellFormed C D 1 hC hD
  omega

theorem and2_wellFormed (C D : IndexedCircuit n)
    (hC : C.WellFormed) (hD : D.WellFormed) :
    (and2 C D).WellFormed := by
  apply binaryThreshold_wellFormed C D 2 hC hD
  have hc := C.output.isLt
  have hd := D.output.isLt
  omega

@[simp] theorem evaluation_or2_output (C D : IndexedCircuit n)
    (input : Fin n → Bool) :
    (or2 C D).evaluation input (or2 C D).output =
      (C.evaluation input C.output || D.evaluation input D.output) := by
  unfold or2
  rw [binaryThreshold_output, evaluation_root]
  cases C.evaluation input C.output <;>
    cases D.evaluation input D.output <;> decide

@[simp] theorem evaluation_and2_output (C D : IndexedCircuit n)
    (input : Fin n → Bool) :
    (and2 C D).evaluation input (and2 C D).output =
      (C.evaluation input C.output && D.evaluation input D.output) := by
  unfold and2
  rw [binaryThreshold_output, evaluation_root]
  cases C.evaluation input C.output <;>
    cases D.evaluation input D.output <;> decide

theorem accepts_or2 (C D : IndexedCircuit n) (input : Fin n → Bool) :
    (or2 C D).Accepts input ↔ C.Accepts input ∨ D.Accepts input := by
  rw [(or2 C D).accepts_iff_evaluation_output,
    C.accepts_iff_evaluation_output, D.accepts_iff_evaluation_output,
    evaluation_or2_output, Bool.or_eq_true]

theorem accepts_and2 (C D : IndexedCircuit n) (input : Fin n → Bool) :
    (and2 C D).Accepts input ↔ C.Accepts input ∧ D.Accepts input := by
  rw [(and2 C D).accepts_iff_evaluation_output,
    C.accepts_iff_evaluation_output, D.accepts_iff_evaluation_output,
    evaluation_and2_output, Bool.and_eq_true]

end
end RV.Extensions.UniformTC0.Routes.Composition
