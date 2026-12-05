module

public import Extensions.UniformTC0.Model.Evaluation
public import Extensions.UniformTC0.Model.Unroll

@[expose] public section

/-!
# Arithmetic gate blocks for indexed-circuit composition

The constructors in this file put existing circuits in consecutive numeric
intervals and append one Boolean gate.  They are circuit constructions only;
no uniformity claim is made here.
-/

namespace RV.Extensions.UniformTC0.Routes.Composition

open Model Model.IndexedCircuit

noncomputable section

variable {n : Nat}

/-- Embed the first block in `[0,C.gateCount)`. -/
def leftGate (C D : IndexedCircuit n) (q : Fin C.gateCount) :
    Fin (C.gateCount + D.gateCount + 1) :=
  ⟨q.val, by omega⟩

/-- Embed the second block immediately after the first. -/
def rightGate (C D : IndexedCircuit n) (q : Fin D.gateCount) :
    Fin (C.gateCount + D.gateCount + 1) :=
  ⟨C.gateCount + q.val, by omega⟩

/-- The newly appended Boolean gate. -/
def binaryRoot (C D : IndexedCircuit n) :
    Fin (C.gateCount + D.gateCount + 1) :=
  ⟨C.gateCount + D.gateCount, by omega⟩

@[simp] theorem leftGate_val (C D : IndexedCircuit n) (q : Fin C.gateCount) :
    (leftGate C D q).val = q.val := rfl

@[simp] theorem rightGate_val (C D : IndexedCircuit n) (q : Fin D.gateCount) :
    (rightGate C D q).val = C.gateCount + q.val := rfl

@[simp] theorem binaryRoot_val (C D : IndexedCircuit n) :
    (binaryRoot C D).val = C.gateCount + D.gateCount := rfl

theorem leftGate_injective (C D : IndexedCircuit n) :
    Function.Injective (leftGate C D) := by
  intro x y h
  apply Fin.ext
  exact congrArg (fun z => z.val) h

theorem rightGate_injective (C D : IndexedCircuit n) :
    Function.Injective (rightGate C D) := by
  intro x y h
  apply Fin.ext
  have := congrArg (fun z => z.val) h
  simpa [rightGate] using this

/-- Gate labels for two consecutive blocks and one appended root. -/
def binaryKind (C D : IndexedCircuit n) (cutoff : Nat)
    (q : Fin (C.gateCount + D.gateCount + 1)) : GateKind n :=
  if hC : q.val < C.gateCount then C.kind ⟨q.val, hC⟩
  else if hD : q.val < C.gateCount + D.gateCount then
    D.kind ⟨q.val - C.gateCount, by omega⟩
  else .threshold cutoff

/-- Edge relation for two consecutive blocks and a root connected to both
block outputs. -/
def binaryEdge (C D : IndexedCircuit n)
    (parent child : Fin (C.gateCount + D.gateCount + 1)) : Bool :=
  if hpC : parent.val < C.gateCount then
    if hcC : child.val < C.gateCount then
      C.edge ⟨parent.val, hpC⟩ ⟨child.val, hcC⟩ else false
  else if hpD : parent.val < C.gateCount + D.gateCount then
    if hcD0 : C.gateCount ≤ child.val then
      if hcD1 : child.val < C.gateCount + D.gateCount then
        D.edge ⟨parent.val - C.gateCount, by omega⟩
          ⟨child.val - C.gateCount, by omega⟩
      else false
    else false
  else decide (child = leftGate C D C.output ∨ child = rightGate C D D.output)

theorem binaryEdge_lt (C D : IndexedCircuit n) {parent child}
    (hedge : binaryEdge C D parent child = true) : child.val < parent.val := by
  unfold binaryEdge at hedge
  split at hedge
  next hpC =>
    split at hedge
    next hcC => exact C.edge_lt hedge
    next => simp at hedge
  next hpC =>
    split at hedge
    next hpD =>
      split at hedge
      next hcD0 =>
        split at hedge
        next hcD1 =>
          have hlt := D.edge_lt hedge
          change parent.val - C.gateCount > child.val - C.gateCount at hlt
          omega
        next => simp at hedge
      next => simp at hedge
    next hpD =>
      have hp : parent.val = C.gateCount + D.gateCount := by omega
      simp only [decide_eq_true_eq] at hedge
      rcases hedge with h | h <;> subst child
      · simp [leftGate]
        omega
      · simp [rightGate]
        omega

/-- Two disjoint circuit blocks followed by a threshold gate connected to the
two block outputs. Cutoff one is OR and cutoff two is AND. -/
def binaryThreshold (C D : IndexedCircuit n) (cutoff : Nat) : IndexedCircuit n where
  gateCount := C.gateCount + D.gateCount + 1
  kind := binaryKind C D cutoff
  edge := binaryEdge C D
  output := binaryRoot C D
  edge_lt := binaryEdge_lt C D

@[simp] theorem binaryThreshold_gateCount (C D : IndexedCircuit n) (cutoff : Nat) :
    (binaryThreshold C D cutoff).gateCount = C.gateCount + D.gateCount + 1 := rfl

@[simp] theorem binaryThreshold_output (C D : IndexedCircuit n) (cutoff : Nat) :
    (binaryThreshold C D cutoff).output = binaryRoot C D := rfl

@[simp] theorem binaryThreshold_kind_left (C D : IndexedCircuit n) (cutoff : Nat)
    (q : Fin C.gateCount) :
    (binaryThreshold C D cutoff).kind (leftGate C D q) = C.kind q := by
  simp [binaryThreshold, binaryKind, binaryEdge, leftGate]

@[simp] theorem binaryThreshold_kind_right (C D : IndexedCircuit n) (cutoff : Nat)
    (q : Fin D.gateCount) :
    (binaryThreshold C D cutoff).kind (rightGate C D q) = D.kind q := by
  simp [binaryThreshold, binaryKind, binaryEdge, rightGate]

@[simp] theorem binaryThreshold_kind_root (C D : IndexedCircuit n) (cutoff : Nat) :
    (binaryThreshold C D cutoff).kind (binaryRoot C D) = .threshold cutoff := by
  simp [binaryThreshold, binaryKind, binaryEdge, binaryRoot]

@[simp] theorem binaryThreshold_edge_left_left (C D : IndexedCircuit n) (cutoff : Nat)
    (p q : Fin C.gateCount) :
    (binaryThreshold C D cutoff).edge (leftGate C D p) (leftGate C D q) =
      C.edge p q := by
  simp [binaryThreshold, binaryKind, binaryEdge, leftGate]

@[simp] theorem binaryThreshold_edge_right_right (C D : IndexedCircuit n) (cutoff : Nat)
    (p q : Fin D.gateCount) :
    (binaryThreshold C D cutoff).edge (rightGate C D p) (rightGate C D q) =
      D.edge p q := by
  simp [binaryThreshold, binaryKind, binaryEdge, rightGate]

@[simp] theorem binaryThreshold_edge_left_other (C D : IndexedCircuit n) (cutoff : Nat)
    (p : Fin C.gateCount) (q : Fin (C.gateCount + D.gateCount + 1))
    (hq : C.gateCount ≤ q.val) :
    (binaryThreshold C D cutoff).edge (leftGate C D p) q = false := by
  simp [binaryThreshold, binaryEdge, leftGate, show ¬q.val < C.gateCount by omega]

@[simp] theorem binaryThreshold_edge_right_other (C D : IndexedCircuit n) (cutoff : Nat)
    (p : Fin D.gateCount) (q : Fin (C.gateCount + D.gateCount + 1))
    (hq : q.val < C.gateCount ∨ C.gateCount + D.gateCount ≤ q.val) :
    (binaryThreshold C D cutoff).edge (rightGate C D p) q = false := by
  rcases hq with hq | hq
  · simp [binaryThreshold, binaryEdge, rightGate, show ¬C.gateCount ≤ q.val by omega]
  · simp [binaryThreshold, binaryEdge, rightGate,
      show ¬q.val < C.gateCount + D.gateCount by omega]

@[simp] theorem binaryThreshold_edge_root (C D : IndexedCircuit n) (cutoff : Nat)
    (q : Fin (C.gateCount + D.gateCount + 1)) :
    (binaryThreshold C D cutoff).edge (binaryRoot C D) q = true ↔
      q = leftGate C D C.output ∨ q = rightGate C D D.output := by
  simp [binaryThreshold, binaryKind, binaryEdge, binaryRoot]

/-- Arithmetic trichotomy for a gate in the composed address interval. -/
theorem gate_cases (C D : IndexedCircuit n)
    (q : Fin (C.gateCount + D.gateCount + 1)) :
    (∃ x, q = leftGate C D x) ∨
      (∃ y, q = rightGate C D y) ∨ q = binaryRoot C D := by
  by_cases hC : q.val < C.gateCount
  · exact Or.inl ⟨⟨q.val, hC⟩, Fin.ext rfl⟩
  · by_cases hD : q.val < C.gateCount + D.gateCount
    · exact Or.inr (Or.inl ⟨⟨q.val - C.gateCount, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))

end
end RV.Extensions.UniformTC0.Routes.Composition

namespace RV.Extensions.UniformTC0.Routes.Composition

open Model

variable {n : Nat}

theorem leftGate_eq_castAdd (C D : IndexedCircuit n) (q : Fin C.gateCount) :
    leftGate C D q = Fin.castAdd 1 (Fin.castAdd D.gateCount q) := by
  apply Fin.ext
  rfl

theorem rightGate_eq_castAdd_natAdd (C D : IndexedCircuit n)
    (q : Fin D.gateCount) :
    rightGate C D q = Fin.castAdd 1 (Fin.natAdd C.gateCount q) := by
  apply Fin.ext
  rfl

end RV.Extensions.UniformTC0.Routes.Composition

namespace RV.Extensions.UniformTC0.Routes.Composition

@[simp] theorem fin_castAdd_ne_natAdd {a b : Nat} (x : Fin a) (y : Fin b) :
    Fin.castAdd b x ≠ Fin.natAdd a y := by
  intro h
  have hv := congrArg (fun z => z.val) h
  simp at hv
  omega

@[simp] theorem fin_natAdd_ne_castAdd {a b : Nat} (x : Fin b) (y : Fin a) :
    Fin.natAdd a x ≠ Fin.castAdd b y := by
  exact Ne.symm (fin_castAdd_ne_natAdd y x)

end RV.Extensions.UniformTC0.Routes.Composition
