module

public import Extensions.UniformTC0.Routes.Formula.RealSource
public import Extensions.UniformTC0.Routes.Totalization.Pad

@[expose] public section

/-!
# Explicit tree-to-indexed threshold compilation

This adapter turns the repository's existing tree-shaped threshold circuits
into numbered indexed DAGs.  It is a syntactic construction: it does not
choose a circuit from a semantic existence theorem.  Heterogeneous children
are padded to a common positive block width before a new threshold root is
added.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

namespace TreeCompiler

variable {n : Nat}

/-- Allocated gates for the explicit tree translation. -/
def gateCount : ThresholdCircuit n → Nat
  | .input _ => 1
  | .const _ => 1
  | .neg C => gateCount C + 1
  | .threshold arity _ child =>
      arity * (1 + ∑ i : Fin arity, gateCount (child i)) + 1

/-- Positive common block width at a threshold node. -/
def childWidth {arity : Nat} (child : Fin arity → ThresholdCircuit n) : Nat :=
  1 + ∑ i, gateCount (child i)

theorem childWidth_pos {arity : Nat} (child : Fin arity → ThresholdCircuit n) :
    0 < childWidth child := by
  unfold childWidth
  omega

theorem gateCount_child_le_childWidth {arity : Nat}
    (child : Fin arity → ThresholdCircuit n) (i : Fin arity) :
    gateCount (child i) ≤ childWidth child := by
  unfold childWidth
  have h : gateCount (child i) ≤ ∑ j : Fin arity, gateCount (child j) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (gateCount (child j)))
      (Finset.mem_univ i)
  omega

/-- Clamp a tree threshold without changing its truth value: a cutoff above
the number of children is equivalent to the impossible cutoff `arity+1`. -/
def effectiveCutoff (arity cutoff : Nat) : Nat := min cutoff (arity + 1)

/-- Compile the full tree into a definitionally sized indexed block. -/
def compile : (C : ThresholdCircuit n) → GateBlock n (gateCount C)
  | .input i =>
      { kind := fun _ => .input i
        edge := fun _ _ => false
        output := ⟨0, by simp [gateCount]⟩
        edge_lt := by simp }
  | .const b => GateBlock.constant n b
  | .neg C => GateBlock.neg (compile C)
  | .threshold arity cutoff child =>
      let w := childWidth child
      let blocks : Fin arity → GateBlock n w := fun i =>
        GateBlock.ofCircuit
          (pad (compile (child i)).toCircuit w
            (gateCount_child_le_childWidth child i))
      GateBlock.parallelThreshold arity (childWidth_pos child) blocks
        (effectiveCutoff arity cutoff)

@[simp] theorem gateCount_pos (C : ThresholdCircuit n) : 0 < gateCount C := by
  cases C <;> simp [gateCount] <;> omega

@[simp] theorem compile_gateCount (C : ThresholdCircuit n) :
    (compile C).toCircuit.gateCount = gateCount C := rfl

/-- The clamped cutoff has the same comparison against any Boolean sum of
`arity` terms. -/
theorem effectiveCutoff_le_sum_iff {arity cutoff : Nat} (v : Fin arity → Bool) :
    (effectiveCutoff arity cutoff ≤ ∑ i, if v i then 1 else 0) ↔
      (cutoff ≤ ∑ i, if v i then 1 else 0) := by
  have hsum : (∑ i, if v i then 1 else 0) ≤ arity := by
    calc
      (∑ i, if v i then 1 else 0) ≤ ∑ _i : Fin arity, 1 :=
        Finset.sum_le_sum (fun i _ => by cases v i <;> simp)
      _ = arity := by simp
  unfold effectiveCutoff
  omega

/-- Exact evaluation preservation at the designated output gate. -/
theorem evaluation_compile (C : ThresholdCircuit n) (input : Fin n → Bool) :
    (compile C).toCircuit.evaluation input (compile C).output = C.eval input := by
  induction C with
  | input i =>
      rw [(compile (.input i)).toCircuit.evaluation_eq input]
      rfl
  | const b => exact GateBlock.evaluation_constant n b input
  | neg C ih =>
      change (GateBlock.neg (compile C)).toCircuit.evaluation input
        (GateBlock.neg (compile C)).output = !(C.eval input)
      rw [GateBlock.evaluation_neg, ih]
  | threshold arity cutoff child ih =>
      let w := childWidth child
      let blocks : Fin arity → GateBlock n w := fun i =>
        GateBlock.ofCircuit
          (pad (compile (child i)).toCircuit w
            (gateCount_child_le_childWidth child i))
      change (GateBlock.parallelThreshold arity (childWidth_pos child) blocks
        (effectiveCutoff arity cutoff)).toCircuit.evaluation input
          (GateBlock.parallelThreshold arity (childWidth_pos child) blocks
            (effectiveCutoff arity cutoff)).output = _
      rw [GateBlock.parallelThreshold_output, GateBlock.evaluation_root]
      simp only [blocks]
      have hblock : ∀ i,
          (pad (compile (child i)).toCircuit w
            (gateCount_child_le_childWidth child i)).evaluation input
              (pad (compile (child i)).toCircuit w
                (gateCount_child_le_childWidth child i)).output =
            (child i).eval input := by
        intro i
        change (pad (compile (child i)).toCircuit w
          (gateCount_child_le_childWidth child i)).evaluation input
            (padGate (compile (child i)).toCircuit w
              (gateCount_child_le_childWidth child i) (compile (child i)).output) = _
        rw [pad_evaluation]
        exact ih i
      rw [show (∑ i, if (blocks i).toCircuit.evaluation input (blocks i).output
            then 1 else 0) =
          ∑ i, if (child i).eval input then 1 else 0 by
        apply Finset.sum_congr rfl
        intro i _
        rw [hblock i]]
      simp only [ThresholdCircuit.eval]
      exact Bool.decide_congr
        (effectiveCutoff_le_sum_iff (fun i => (child i).eval input))

/-- Acceptance is preserved exactly. -/
theorem accepts_compile (C : ThresholdCircuit n) (input : Fin n → Bool) :
    (compile C).toCircuit.Accepts input ↔ C.eval input = true := by
  rw [(compile C).toCircuit.accepts_iff_evaluation_output, evaluation_compile]

end TreeCompiler

end
end RV.Extensions.UniformTC0.Routes.Formula
