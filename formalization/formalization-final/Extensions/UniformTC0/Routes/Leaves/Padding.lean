module

public import Extensions.UniformTC0.Routes.Leaves.ExplicitUsed
public import Extensions.UniformTC0.Routes.Leaves.FieldEquality
public import Extensions.UniformTC0.Routes.Leaves.InputBit

@[expose] public section

/-!
# Actual indexed circuit for canonical tuple padding

There are two gates per tuple coordinate and one final AND gate.  A semantic
coordinate contributes a two-gate true block; every other coordinate
contributes the explicit fixed-port zero test.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.Padding

open Structured Layout Model Model.IndexedCircuit
open Formula Formula.GateBlock

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

/-- A definitionally two-gate always-true block. -/
abbrev pass (N : Nat) : IndexedCircuit N where
  gateCount := 2
  kind _ := .const true
  edge _ _ := false
  output := 1
  edge_lt := by simp

@[simp] theorem pass_wellFormed (N : Nat) : (pass N).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gate index h
    simp [pass] at h
  · simp [pass]
  · intro gate h
    simp [pass] at h
  · intro gate cutoff h
    simp [pass] at h

theorem pass_depthAtMost (N : Nat) : (pass N).DepthAtMost 0 := by
  intro parent child path
  obtain ⟨middle, hedge, _⟩ :=
    RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
  simp [pass] at hedge

@[simp] theorem pass_evaluation_output (N : Nat) (input : Fin N → Bool) :
    (pass N).evaluation input (pass N).output = true := by
  rw [(pass N).evaluation_eq]

/-- Local block selected only by explicit tuple-field arithmetic. -/
abbrev passBlock (N : Nat) : GateBlock N 2 where
  kind := (pass N).kind
  edge := (pass N).edge
  output := (pass N).output
  edge_lt := (pass N).edge_lt

abbrev falseBlock (N : Nat) (i : Fin N) : GateBlock N 2 where
  kind := (InputBit.isFalse N i).kind
  edge := (InputBit.isFalse N i).edge
  output := (InputBit.isFalse N i).output
  edge_lt := (InputBit.isFalse N i).edge_lt

noncomputable def block (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) : GateBlock (width σ n k) 2 := by
  classical
  exact if ExplicitUsed order (unrank i) then
    passBlock (width σ n k)
  else falseBlock (width σ n k) i

@[simp] theorem block_eq_pass
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Fin (width σ n k))
    (h : ExplicitUsed order (unrank i)) :
    block order i = passBlock (width σ n k) := by
  classical
  unfold block
  exact if_pos h

@[simp] theorem block_eq_false
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Fin (width σ n k))
    (h : ¬ ExplicitUsed order (unrank i)) :
    block order i = falseBlock (width σ n k) i := by
  classical
  unfold block
  exact if_neg h

@[simp] theorem passBlock_toCircuit (N : Nat) : (passBlock N).toCircuit = pass N := rfl
@[simp] theorem falseBlock_toCircuit (N : Nat) (i : Fin N) :
    (falseBlock N i).toCircuit = InputBit.isFalse N i := rfl

@[simp] theorem block_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) : (block order i).toCircuit.WellFormed := by
  classical
  by_cases h : ExplicitUsed order (unrank i)
  · rw [block_eq_pass order i h, passBlock_toCircuit]
    exact pass_wellFormed (width σ n k)
  · rw [block_eq_false order i h, falseBlock_toCircuit]
    exact InputBit.isFalse_wellFormed _ i

theorem block_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) : (block order i).toCircuit.DepthAtMost 1 := by
  classical
  by_cases h : ExplicitUsed order (unrank i)
  · have hz := pass_depthAtMost (width σ n k)
    have hm := RV.Extensions.UniformTC0.Routes.Composition.depthAtMost_mono
      (pass (width σ n k)) hz (by omega : 0 ≤ 1)
    rw [block_eq_pass order i h, passBlock_toCircuit]
    exact hm
  · rw [block_eq_false order i h, falseBlock_toCircuit]
    exact InputBit.isFalse_depthAtMost _ i

@[simp] theorem block_evaluation_output_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) (bits : Fin (width σ n k) → Bool) :
    (block order i).toCircuit.evaluation bits (block order i).output = true ↔
      ExplicitUsed order (unrank i) ∨ bits i = false := by
  classical
  by_cases h : ExplicitUsed order (unrank i)
  · rw [block_eq_pass order i h]
    change (pass (width σ n k)).evaluation bits (pass (width σ n k)).output = true ↔ _
    rw [pass_evaluation_output]
    simp [h]
  · rw [block_eq_false order i h]
    change (InputBit.isFalse (width σ n k) i).evaluation bits
      (InputBit.isFalse (width σ n k) i).output = true ↔ _
    rw [InputBit.isFalse_evaluation_output]
    simp [h]

/-- Actual padding recognizer with arithmetic block addresses `2*i+q`. -/
abbrev circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedCircuit (width σ n k) :=
  (parallelThreshold (width σ n k) (by omega) (block order) (width σ n k)).toCircuit

@[simp] theorem circuit_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).gateCount = 2 * width σ n k + 1 := by
  simp [circuit, Nat.mul_comm]

@[simp] theorem circuit_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).WellFormed := by
  apply parallelThreshold_wellFormed
  · exact block_wellFormed order
  · omega

theorem circuit_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (circuit (n := n) (k := k) order).DepthAtMost 2 := by
  simpa using parallelThreshold_depthAtMost (width σ n k) (by omega)
    (block order) (width σ n k) 1 (block_depthAtMost order)

@[simp] theorem accepts_iff_canonicalPadding
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (bits : Fin (width σ n k) → Bool) :
    (circuit (n := n) (k := k) order).Accepts bits ↔ CanonicalPadding order bits := by
  rw [accepts_parallelThreshold_iff, FieldEquality.sum_bool_all]
  constructor
  · intro h i hi
    have hb := (block_evaluation_output_iff order i bits).mp (h i)
    rcases hb with hu | hz
    · exact (hi ((explicitUsed_iff_used order (unrank i)).mp hu)).elim
    · exact hz
  · intro h i
    apply (block_evaluation_output_iff order i bits).mpr
    by_cases hu : ExplicitUsed order (unrank i)
    · exact Or.inl hu
    · exact Or.inr (h i (fun hused =>
        hu ((explicitUsed_iff_used order (unrank i)).mpr hused)))

end

end RV.Extensions.UniformTC0.Routes.Leaves.Padding
