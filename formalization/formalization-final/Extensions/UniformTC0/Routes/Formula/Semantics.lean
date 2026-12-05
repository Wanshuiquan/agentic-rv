module

public import Extensions.UniformTC0.Routes.Formula.Parallel
public import Extensions.UniformTC0.Routes.FiniteSums

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit

noncomputable section

namespace GateBlock

variable {n g : Nat}

theorem embed_fixed_injective (m : Nat) (hg : 0 < g) (i : Fin m) :
    Function.Injective (fun q : Fin g => embed m i q) := by
  intro q r h
  apply Fin.ext
  simpa [embed] using congrArg Fin.val h

theorem embed_output_injective (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) :
    Function.Injective (fun i : Fin m => embed m i (B i).output) := by
  intro i j h
  have hp : (i, (B i).output) = (j, (B j).output) :=
    embed_injective m hg h
  exact congrArg Prod.fst hp

/-- Fan-in of a local gate is exactly its fan-in inside its source block. -/
theorem trueFanIn_embed (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (v : Fin (m * g + 1) → Bool) (i : Fin m) (p : Fin g) :
    (parallelThreshold m hg B cutoff).toCircuit.trueFanIn v (embed m i p) =
      (B i).toCircuit.trueFanIn (fun q => v (embed m i q)) p := by
  unfold IndexedCircuit.trueFanIn
  apply Routes.sum_embedding_support (fun q : Fin g => embed m i q)
      (embed_fixed_injective m hg i)
  · intro q
    change (if (parallelThreshold m hg B cutoff).edge (embed m i p) (embed m i q) &&
      v (embed m i q) then 1 else 0) = _
    rw [parallelThreshold_edge_embed_same]
  · intro child hout
    rcases parallel_gate_cases m hg child with ⟨j, q, rfl⟩ | rfl
    · by_cases hji : j = i
      · subst j
        exact (hout q rfl).elim
      · simp [parallelThreshold_edge_embed_cross m hg B cutoff i j p q (Ne.symm hji)]
    · simp

/-- The appended root sees precisely one output bit from every block. -/
theorem trueFanIn_root (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (v : Fin (m * g + 1) → Bool) :
    (parallelThreshold m hg B cutoff).toCircuit.trueFanIn v (root m g) =
      ∑ i : Fin m, if v (embed m i (B i).output) then 1 else 0 := by
  unfold IndexedCircuit.trueFanIn
  apply Routes.sum_embedding_support (fun i : Fin m => embed m i (B i).output)
      (embed_output_injective m hg B)
  · intro i
    have hedge : (parallelThreshold m hg B cutoff).edge (root m g)
        (embed m i (B i).output) = true :=
      (parallelThreshold_edge_root m hg B cutoff _).2 ⟨i, rfl⟩
    simp [hedge]
  · intro child hout
    have hedge : (parallelThreshold m hg B cutoff).edge (root m g) child = false := by
      cases h : (parallelThreshold m hg B cutoff).edge (root m g) child
      · rfl
      · exfalso
        obtain ⟨i, hi⟩ := (parallelThreshold_edge_root m hg B cutoff child).1 h
        exact hout i hi.symm
    simp [hedge]

/-- Restricting the canonical valuation to one block gives that block's
canonical valuation. -/
theorem evaluation_embed (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (input : Fin n → Bool) (i : Fin m) (q : Fin g) :
    (parallelThreshold m hg B cutoff).toCircuit.evaluation input (embed m i q) =
      (B i).toCircuit.evaluation input q := by
  have hrestricted : (B i).toCircuit.IsEvaluation input
      (fun r : Fin g => (parallelThreshold m hg B cutoff).toCircuit.evaluation input
        (embed m i r)) := by
    intro r
    have h := (parallelThreshold m hg B cutoff).toCircuit.evaluation_isEvaluation
      input (embed m i r)
    unfold IndexedCircuit.GateEquation at h ⊢
    simpa only [parallelThreshold_kind_embed, trueFanIn_embed] using h
  have heq := (B i).toCircuit.eq_of_isEvaluation hrestricted
    ((B i).toCircuit.evaluation_isEvaluation input)
  exact congrFun heq q

/-- Evaluation of the root is its threshold predicate over block outputs. -/
theorem evaluation_root (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (input : Fin n → Bool) :
    (parallelThreshold m hg B cutoff).toCircuit.evaluation input (root m g) =
      decide (cutoff ≤ ∑ i : Fin m,
        if (B i).toCircuit.evaluation input (B i).output then 1 else 0) := by
  have h := (parallelThreshold m hg B cutoff).toCircuit.evaluation_isEvaluation
    input (root m g)
  unfold IndexedCircuit.GateEquation at h
  simpa only [parallelThreshold_kind_root, trueFanIn_root, evaluation_embed] using h

/-- Acceptance is the finite threshold predicate over the child output bits. -/
theorem accepts_parallelThreshold_iff (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (input : Fin n → Bool) :
    (parallelThreshold m hg B cutoff).toCircuit.Accepts input ↔
      cutoff ≤ ∑ i : Fin m,
        if (B i).toCircuit.evaluation input (B i).output then 1 else 0 := by
  rw [(parallelThreshold m hg B cutoff).toCircuit.accepts_iff_evaluation_output]
  change (parallelThreshold m hg B cutoff).toCircuit.evaluation input (root m g) = true ↔ _
  rw [evaluation_root]
  simp

end GateBlock

end
end RV.Extensions.UniformTC0.Routes.Formula
