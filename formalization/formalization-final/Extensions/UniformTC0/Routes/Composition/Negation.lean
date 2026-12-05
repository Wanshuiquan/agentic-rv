module

public import Extensions.UniformTC0.Routes.Composition.Closure

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Composition

open Model Model.IndexedCircuit

noncomputable section

variable {n : Nat}

def unaryGate (C : IndexedCircuit n) (q : Fin C.gateCount) : Fin (C.gateCount + 1) :=
  ⟨q.val, by omega⟩

def unaryRoot (C : IndexedCircuit n) : Fin (C.gateCount + 1) :=
  ⟨C.gateCount, by omega⟩

@[simp] theorem unaryGate_val (C : IndexedCircuit n) (q : Fin C.gateCount) :
    (unaryGate C q).val = q.val := rfl

@[simp] theorem unaryRoot_val (C : IndexedCircuit n) :
    (unaryRoot C).val = C.gateCount := rfl

theorem unaryGate_eq_castAdd (C : IndexedCircuit n) (q : Fin C.gateCount) :
    unaryGate C q = Fin.castAdd 1 q := by
  apply Fin.ext
  rfl

theorem unaryGate_injective (C : IndexedCircuit n) :
    Function.Injective (unaryGate C) := by
  intro x y h
  apply Fin.ext
  exact congrArg (fun z => z.val) h

def negKind (C : IndexedCircuit n) (q : Fin (C.gateCount + 1)) : GateKind n :=
  if h : q.val < C.gateCount then C.kind ⟨q.val, h⟩ else .neg

def negEdge (C : IndexedCircuit n)
    (parent child : Fin (C.gateCount + 1)) : Bool :=
  if hp : parent.val < C.gateCount then
    if hc : child.val < C.gateCount then
      C.edge ⟨parent.val, hp⟩ ⟨child.val, hc⟩
    else false
  else decide (child = unaryGate C C.output)

theorem negEdge_lt (C : IndexedCircuit n) {parent child}
    (h : negEdge C parent child = true) : child.val < parent.val := by
  unfold negEdge at h
  split at h
  next hp =>
    split at h
    next hc => exact C.edge_lt h
    next => simp at h
  next hp =>
    have hparent : parent.val = C.gateCount := by omega
    simp only [decide_eq_true_eq] at h
    subst child
    simp [unaryGate, hparent]

def negate (C : IndexedCircuit n) : IndexedCircuit n where
  gateCount := C.gateCount + 1
  kind := negKind C
  edge := negEdge C
  output := unaryRoot C
  edge_lt := negEdge_lt C

@[simp] theorem negate_gateCount (C : IndexedCircuit n) :
    (negate C).gateCount = C.gateCount + 1 := rfl

@[simp] theorem negate_output (C : IndexedCircuit n) :
    (negate C).output = unaryRoot C := rfl

@[simp] theorem negate_kind_gate (C : IndexedCircuit n) (q : Fin C.gateCount) :
    (negate C).kind (unaryGate C q) = C.kind q := by
  simp [negate, negKind, unaryGate]

@[simp] theorem negate_kind_root (C : IndexedCircuit n) :
    (negate C).kind (unaryRoot C) = .neg := by
  simp [negate, negKind, unaryRoot]

@[simp] theorem negate_edge_gate_gate (C : IndexedCircuit n) (p q : Fin C.gateCount) :
    (negate C).edge (unaryGate C p) (unaryGate C q) = C.edge p q := by
  simp [negate, negEdge, unaryGate]

@[simp] theorem negate_edge_gate_root (C : IndexedCircuit n) (p : Fin C.gateCount) :
    (negate C).edge (unaryGate C p) (unaryRoot C) = false := by
  simp [negate, negEdge, unaryGate, unaryRoot]

@[simp] theorem negate_edge_root (C : IndexedCircuit n) (q : Fin (C.gateCount + 1)) :
    (negate C).edge (unaryRoot C) q = true ↔ q = unaryGate C C.output := by
  simp [negate, negEdge, unaryRoot]

theorem unary_gate_cases (C : IndexedCircuit n) (q : Fin (C.gateCount + 1)) :
    (∃ x, q = unaryGate C x) ∨ q = unaryRoot C := by
  by_cases h : q.val < C.gateCount
  · exact Or.inl ⟨⟨q.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp; omega))

theorem negate_wellFormed (C : IndexedCircuit n) (hC : C.WellFormed) :
    (negate C).WellFormed := by
  constructor
  · intro gate index hkind child
    change negKind C gate = .input index at hkind
    change negEdge C gate child = false
    rcases unary_gate_cases C gate with ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .input index := by simpa [negKind, unaryGate] using hkind
      rcases unary_gate_cases C child with ⟨q, rfl⟩ | rfl
      · simpa [negEdge, unaryGate] using hC.1 p index hp q
      · simp [negEdge, unaryGate, unaryRoot]
    · simp [negKind, unaryRoot] at hkind
  constructor
  · intro gate value hkind child
    change negKind C gate = .const value at hkind
    change negEdge C gate child = false
    rcases unary_gate_cases C gate with ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .const value := by simpa [negKind, unaryGate] using hkind
      rcases unary_gate_cases C child with ⟨q, rfl⟩ | rfl
      · simpa [negEdge, unaryGate] using hC.2.1 p value hp q
      · simp [negEdge, unaryGate, unaryRoot]
    · simp [negKind, unaryRoot] at hkind
  constructor
  · intro gate hkind
    change negKind C gate = .neg at hkind
    rcases unary_gate_cases C gate with ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .neg := by simpa [negKind, unaryGate] using hkind
      obtain ⟨q, hq, hu⟩ := hC.2.2.1 p hp
      refine ⟨unaryGate C q, ?_, ?_⟩
      · change negEdge C (unaryGate C p) (unaryGate C q) = true
        simpa [negEdge, unaryGate] using hq
      · intro other hother
        change negEdge C (unaryGate C p) other = true at hother
        rcases unary_gate_cases C other with ⟨r, rfl⟩ | rfl
        · exact congrArg (unaryGate C) (hu r (by
            simpa [negEdge, unaryGate] using hother))
        · simp [negEdge, unaryGate, unaryRoot] at hother
    · refine ⟨unaryGate C C.output, ?_, ?_⟩
      · change negEdge C (unaryRoot C) (unaryGate C C.output) = true
        simp [negEdge, unaryRoot]
      · intro other hother
        change negEdge C (unaryRoot C) other = true at hother
        simpa [negEdge, unaryRoot] using hother
  · intro gate cutoff hkind
    change negKind C gate = .threshold cutoff at hkind
    rcases unary_gate_cases C gate with ⟨p, rfl⟩ | rfl
    · have hp : C.kind p = .threshold cutoff := by
        simpa [negKind, unaryGate] using hkind
      change cutoff ≤ C.gateCount + 2
      exact (hC.2.2.2 p cutoff hp).trans (by omega)
    · simp [negKind, unaryRoot] at hkind

theorem trueFanIn_unaryGate (C : IndexedCircuit n)
    (v : Fin (C.gateCount + 1) → Bool) (p : Fin C.gateCount) :
    (negate C).trueFanIn v (unaryGate C p) =
      C.trueFanIn (fun q => v (unaryGate C q)) p := by
  change (∑ child : Fin (C.gateCount + 1),
      if negEdge C (unaryGate C p) child && v child then 1 else 0) =
    ∑ child : Fin C.gateCount,
      if C.edge p child && v (unaryGate C child) then 1 else 0
  rw [Fin.sum_univ_add (a := C.gateCount) (b := 1)]
  simp [negEdge, unaryGate_eq_castAdd]

theorem trueFanIn_unaryRoot (C : IndexedCircuit n)
    (v : Fin (C.gateCount + 1) → Bool) :
    (negate C).trueFanIn v (unaryRoot C) =
      (if v (unaryGate C C.output) then 1 else 0) := by
  change (∑ child : Fin (C.gateCount + 1),
      if negEdge C (unaryRoot C) child && v child then 1 else 0) = _
  rw [Finset.sum_eq_single (unaryGate C C.output)]
  · simp [negEdge, unaryRoot]
  · intro child _ hne
    simp [negEdge, unaryRoot, hne]
  · simp

def negValuation (C : IndexedCircuit n) (input : Fin n → Bool)
    (q : Fin (C.gateCount + 1)) : Bool :=
  if h : q.val < C.gateCount then C.evaluation input ⟨q.val, h⟩
  else ! C.evaluation input C.output

@[simp] theorem negValuation_gate (C : IndexedCircuit n) (input : Fin n → Bool)
    (q : Fin C.gateCount) :
    negValuation C input (unaryGate C q) = C.evaluation input q := by
  simp [negValuation, unaryGate]

@[simp] theorem negValuation_root (C : IndexedCircuit n) (input : Fin n → Bool) :
    negValuation C input (unaryRoot C) = ! C.evaluation input C.output := by
  simp [negValuation, unaryRoot]

theorem negValuation_isEvaluation (C : IndexedCircuit n) (input : Fin n → Bool) :
    (negate C).IsEvaluation input (negValuation C input) := by
  intro q
  rcases unary_gate_cases C q with ⟨p, rfl⟩ | rfl
  · have h := C.evaluation_isEvaluation input p
    unfold IndexedCircuit.GateEquation at h ⊢
    rw [negate_kind_gate, negValuation_gate, trueFanIn_unaryGate]
    simpa using h
  · unfold IndexedCircuit.GateEquation
    rw [negate_kind_root, negValuation_root, trueFanIn_unaryRoot]
    cases h : C.evaluation input C.output <;> simp [h]

@[simp] theorem evaluation_negate_gate (C : IndexedCircuit n)
    (input : Fin n → Bool) (q : Fin C.gateCount) :
    (negate C).evaluation input (unaryGate C q) = C.evaluation input q := by
  have heq := (negate C).eq_of_isEvaluation
    ((negate C).evaluation_isEvaluation input) (negValuation_isEvaluation C input)
  exact (congrFun heq (unaryGate C q)).trans (negValuation_gate C input q)

@[simp] theorem evaluation_negate_output (C : IndexedCircuit n)
    (input : Fin n → Bool) :
    (negate C).evaluation input (negate C).output = ! C.evaluation input C.output := by
  have heq := (negate C).eq_of_isEvaluation
    ((negate C).evaluation_isEvaluation input) (negValuation_isEvaluation C input)
  exact (congrFun heq (unaryRoot C)).trans (negValuation_root C input)

theorem accepts_negate (C : IndexedCircuit n) (input : Fin n → Bool) :
    (negate C).Accepts input ↔ ¬ C.Accepts input := by
  rw [(negate C).accepts_iff_evaluation_output, C.accepts_iff_evaluation_output,
    evaluation_negate_output]
  cases C.evaluation input C.output <;> simp

end
end RV.Extensions.UniformTC0.Routes.Composition
