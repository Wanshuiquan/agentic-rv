module

public import Extensions.UniformTC0.Routes.Composition.Basic

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Composition

open Model Model.IndexedCircuit

noncomputable section

variable {n : Nat}

theorem trueFanIn_left (C D : IndexedCircuit n) (cutoff : Nat)
    (v : Fin (C.gateCount + D.gateCount + 1) → Bool)
    (p : Fin C.gateCount) :
    (binaryThreshold C D cutoff).trueFanIn v (leftGate C D p) =
      C.trueFanIn (fun q => v (leftGate C D q)) p := by
  change (∑ child : Fin (C.gateCount + D.gateCount + 1),
      if binaryEdge C D (leftGate C D p) child && v child then 1 else 0) =
    ∑ child : Fin C.gateCount,
      if C.edge p child && v (leftGate C D child) then 1 else 0
  rw [Fin.sum_univ_add (a := C.gateCount + D.gateCount) (b := 1)]
  rw [Fin.sum_univ_add (a := C.gateCount) (b := D.gateCount)]
  simp [binaryEdge, leftGate_eq_castAdd, rightGate_eq_castAdd_natAdd]

theorem trueFanIn_right (C D : IndexedCircuit n) (cutoff : Nat)
    (v : Fin (C.gateCount + D.gateCount + 1) → Bool)
    (p : Fin D.gateCount) :
    (binaryThreshold C D cutoff).trueFanIn v (rightGate C D p) =
      D.trueFanIn (fun q => v (rightGate C D q)) p := by
  change (∑ child : Fin (C.gateCount + D.gateCount + 1),
      if binaryEdge C D (rightGate C D p) child && v child then 1 else 0) =
    ∑ child : Fin D.gateCount,
      if D.edge p child && v (rightGate C D child) then 1 else 0
  rw [Fin.sum_univ_add (a := C.gateCount + D.gateCount) (b := 1)]
  rw [Fin.sum_univ_add (a := C.gateCount) (b := D.gateCount)]
  simp [binaryEdge, leftGate_eq_castAdd, rightGate_eq_castAdd_natAdd]

theorem card_filter_eq_and {m : Nat} (a : Fin m) (p : Fin m → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun x => x = a ∧ p x).card = if p a then 1 else 0 := by
  by_cases h : p a
  · have heq : (Finset.univ.filter fun x => x = a ∧ p x) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun hx => hx.1
      · intro hx
        subst x
        exact ⟨rfl, h⟩
    rw [heq]
    simp [h]
  · have heq : (Finset.univ.filter fun x => x = a ∧ p x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hp⟩
        subst x
        exact (h hp).elim
      · intro hx
        simpa using hx
    rw [heq]
    simp [h]

theorem trueFanIn_root (C D : IndexedCircuit n) (cutoff : Nat)
    (v : Fin (C.gateCount + D.gateCount + 1) → Bool) :
    (binaryThreshold C D cutoff).trueFanIn v (binaryRoot C D) =
      (if v (leftGate C D C.output) then 1 else 0) +
      (if v (rightGate C D D.output) then 1 else 0) := by
  change (∑ child : Fin (C.gateCount + D.gateCount + 1),
      if binaryEdge C D (binaryRoot C D) child && v child then 1 else 0) = _
  rw [Fin.sum_univ_add (a := C.gateCount + D.gateCount) (b := 1)]
  rw [Fin.sum_univ_add (a := C.gateCount) (b := D.gateCount)]
  by_cases hC : v (Fin.castAdd 1 (Fin.castAdd D.gateCount C.output)) = true <;>
    by_cases hD : v (Fin.castAdd 1 (Fin.natAdd C.gateCount D.output)) = true <;>
    simp [binaryEdge, card_filter_eq_and, leftGate_eq_castAdd,
      rightGate_eq_castAdd_natAdd, hC, hD]

def binaryValuation (C D : IndexedCircuit n) (cutoff : Nat)
    (input : Fin n → Bool)
    (q : Fin (C.gateCount + D.gateCount + 1)) : Bool :=
  if hC : q.val < C.gateCount then C.evaluation input ⟨q.val, hC⟩
  else if hD : q.val < C.gateCount + D.gateCount then
    D.evaluation input ⟨q.val - C.gateCount, by omega⟩
  else decide (cutoff ≤
    (if C.evaluation input C.output then 1 else 0) +
    (if D.evaluation input D.output then 1 else 0))

@[simp] theorem binaryValuation_left (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) (q : Fin C.gateCount) :
    binaryValuation C D cutoff input (leftGate C D q) = C.evaluation input q := by
  simp [binaryValuation, leftGate]

@[simp] theorem binaryValuation_right (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) (q : Fin D.gateCount) :
    binaryValuation C D cutoff input (rightGate C D q) = D.evaluation input q := by
  simp [binaryValuation, rightGate]

@[simp] theorem binaryValuation_castLeft (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) (q : Fin C.gateCount) :
    binaryValuation C D cutoff input (Fin.castAdd 1 (Fin.castAdd D.gateCount q)) =
      C.evaluation input q := by
  rw [← leftGate_eq_castAdd]
  exact binaryValuation_left C D cutoff input q

@[simp] theorem binaryValuation_castRight (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) (q : Fin D.gateCount) :
    binaryValuation C D cutoff input (Fin.castAdd 1 (Fin.natAdd C.gateCount q)) =
      D.evaluation input q := by
  rw [← rightGate_eq_castAdd_natAdd]
  exact binaryValuation_right C D cutoff input q

@[simp] theorem binaryValuation_root (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) :
    binaryValuation C D cutoff input (binaryRoot C D) =
      decide (cutoff ≤
        (if C.evaluation input C.output then 1 else 0) +
        (if D.evaluation input D.output then 1 else 0)) := by
  simp [binaryValuation, binaryRoot]

theorem binaryValuation_isEvaluation (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) :
    (binaryThreshold C D cutoff).IsEvaluation input
      (binaryValuation C D cutoff input) := by
  intro q
  rcases gate_cases C D q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | rfl
  · have h := C.evaluation_isEvaluation input p
    unfold IndexedCircuit.GateEquation at h ⊢
    rw [binaryThreshold_kind_left, binaryValuation_left, trueFanIn_left]
    simpa using h
  · have h := D.evaluation_isEvaluation input p
    unfold IndexedCircuit.GateEquation at h ⊢
    rw [binaryThreshold_kind_right, binaryValuation_right, trueFanIn_right]
    simpa using h
  · unfold IndexedCircuit.GateEquation
    rw [binaryThreshold_kind_root, binaryValuation_root, trueFanIn_root]
    simp

theorem evaluation_left (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) (q : Fin C.gateCount) :
    (binaryThreshold C D cutoff).evaluation input (leftGate C D q) =
      C.evaluation input q := by
  have heq := (binaryThreshold C D cutoff).eq_of_isEvaluation
    ((binaryThreshold C D cutoff).evaluation_isEvaluation input)
    (binaryValuation_isEvaluation C D cutoff input)
  exact (congrFun heq (leftGate C D q)).trans
    (binaryValuation_left C D cutoff input q)

theorem evaluation_right (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) (q : Fin D.gateCount) :
    (binaryThreshold C D cutoff).evaluation input (rightGate C D q) =
      D.evaluation input q := by
  have heq := (binaryThreshold C D cutoff).eq_of_isEvaluation
    ((binaryThreshold C D cutoff).evaluation_isEvaluation input)
    (binaryValuation_isEvaluation C D cutoff input)
  exact (congrFun heq (rightGate C D q)).trans
    (binaryValuation_right C D cutoff input q)

theorem evaluation_root (C D : IndexedCircuit n) (cutoff)
    (input : Fin n → Bool) :
    (binaryThreshold C D cutoff).evaluation input (binaryRoot C D) =
      decide (cutoff ≤
        (if C.evaluation input C.output then 1 else 0) +
        (if D.evaluation input D.output then 1 else 0)) := by
  have heq := (binaryThreshold C D cutoff).eq_of_isEvaluation
    ((binaryThreshold C D cutoff).evaluation_isEvaluation input)
    (binaryValuation_isEvaluation C D cutoff input)
  exact (congrFun heq (binaryRoot C D)).trans
    (binaryValuation_root C D cutoff input)

end
end RV.Extensions.UniformTC0.Routes.Composition
