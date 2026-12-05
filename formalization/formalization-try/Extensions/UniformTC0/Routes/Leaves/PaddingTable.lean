module

public import Extensions.UniformTC0.Routes.Leaves.Padding
public import Extensions.UniformTC0.Routes.Totalization.WidthFamily

@[expose] public section

/-!
# Closed arithmetic local table for the padding circuit

Gate `2*i+q` is local gate `q` of coordinate `i`; gate `2*N` is the
universal threshold root.  This file exposes that numbering without a hidden
finite enumeration, ready for a timed arithmetic-query implementation.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.PaddingTable

open Structured Layout Model
open RV.Extensions.UniformTC0.Routes.Formula.GateBlock
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

abbrev inputWidth (σ : Vocabulary) (n k : Nat) : Nat := width σ n k

/-- Total semantic-coordinate test on a natural block number. -/
noncomputable def usedAt (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Nat) : Bool := by
  classical
  exact if h : i < inputWidth σ n k then
    decide (ExplicitUsed order (unrank ⟨i, h⟩))
  else false

@[simp] theorem usedAt_eq_true_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Nat) :
    usedAt (n := n) (k := k) order i = true ↔
      ∃ h : i < inputWidth σ n k,
        ExplicitUsed order (unrank ⟨i, h⟩) := by
  classical
  unfold usedAt
  split <;> simp_all

/-- Closed seven-tag table.  All divisions are by the fixed local block size
two; the only schema-dependent atom is `usedAt`. -/
def answer (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : LocalQuery → Bool
  | .gateExists _ gate => decide (gate < 2 * inputWidth σ n k + 1)
  | .isOutput _ gate => decide (gate = 2 * inputWidth σ n k)
  | .isInput _ gate input => decide
      (gate < 2 * inputWidth σ n k ∧ gate % 2 = 0 ∧ usedAt (n := n) (k := k) order (gate / 2) = false ∧
        input = gate / 2)
  | .isConst _ gate value => decide
      (gate < 2 * inputWidth σ n k ∧ usedAt (n := n) (k := k) order (gate / 2) = true ∧ value = true)
  | .isNeg _ gate => decide
      (gate < 2 * inputWidth σ n k ∧ gate % 2 = 1 ∧ usedAt (n := n) (k := k) order (gate / 2) = false)
  | .isThreshold _ gate cutoff => decide (gate = 2 * inputWidth σ n k ∧ cutoff = inputWidth σ n k)
  | .edge _ parent child => decide
      ((parent = 2 * inputWidth σ n k ∧ child < 2 * inputWidth σ n k ∧ child % 2 = 1) ∨
       (parent < 2 * inputWidth σ n k ∧ child < 2 * inputWidth σ n k ∧ parent / 2 = child / 2 ∧
        parent % 2 = 1 ∧ child % 2 = 0 ∧ usedAt (n := n) (k := k) order (parent / 2) = false))

@[simp] theorem answer_gateExists
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (length gate : Nat) :
    answer (n := n) (k := k) order (.gateExists length gate) =
      decide (gate < 2 * inputWidth σ n k + 1) := rfl

@[simp] theorem answer_isOutput
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (length gate : Nat) :
    answer (n := n) (k := k) order (.isOutput length gate) =
      decide (gate = 2 * inputWidth σ n k) := rfl


@[simp] theorem kind_even_used
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) (h : ExplicitUsed order (unrank i)) :
    (Padding.circuit order).kind
      (embed (width σ n k) i (0 : Fin 2)) = GateKind.const true := by
  rw [show (Padding.circuit order).kind (embed (width σ n k) i (0 : Fin 2)) =
      (Padding.block order i).kind (0 : Fin 2) by
        exact parallelThreshold_kind_embed _ _ _ _ _ _,
    Padding.block_eq_pass order i h]

@[simp] theorem kind_even_unused
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) (h : ¬ ExplicitUsed order (unrank i)) :
    (Padding.circuit order).kind
      (embed (width σ n k) i (0 : Fin 2)) = GateKind.input i := by
  rw [show (Padding.circuit order).kind (embed (width σ n k) i (0 : Fin 2)) =
      (Padding.block order i).kind (0 : Fin 2) by
        exact parallelThreshold_kind_embed _ _ _ _ _ _,
    Padding.block_eq_false order i h]

@[simp] theorem kind_odd_used
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) (h : ExplicitUsed order (unrank i)) :
    (Padding.circuit order).kind
      (embed (width σ n k) i (1 : Fin 2)) = GateKind.const true := by
  rw [show (Padding.circuit order).kind (embed (width σ n k) i (1 : Fin 2)) =
      (Padding.block order i).kind (1 : Fin 2) by
        exact parallelThreshold_kind_embed _ _ _ _ _ _,
    Padding.block_eq_pass order i h]

@[simp] theorem kind_odd_unused
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) (h : ¬ ExplicitUsed order (unrank i)) :
    (Padding.circuit order).kind
      (embed (width σ n k) i (1 : Fin 2)) = GateKind.neg := by
  rw [show (Padding.circuit order).kind (embed (width σ n k) i (1 : Fin 2)) =
      (Padding.block order i).kind (1 : Fin 2) by
        exact parallelThreshold_kind_embed _ _ _ _ _ _,
    Padding.block_eq_false order i h]



@[simp] theorem edge_odd_even_unused
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) (h : ¬ ExplicitUsed order (unrank i)) :
    (Padding.circuit order).edge
      (embed (width σ n k) i (1 : Fin 2))
      (embed (width σ n k) i (0 : Fin 2)) = true := by
  rw [show (Padding.circuit order).edge
      (embed (width σ n k) i (1 : Fin 2))
      (embed (width σ n k) i (0 : Fin 2)) =
      (Padding.block order i).edge (1 : Fin 2) (0 : Fin 2) by
        exact parallelThreshold_edge_embed_same
          (width σ n k) (by omega) (Padding.block order) (width σ n k) i 1 0,
    Padding.block_eq_false order i h]
  rfl

@[simp] theorem edge_root_odd
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i : Fin (width σ n k)) :
    (Padding.circuit order).edge
      (root (width σ n k) 2)
      (embed (width σ n k) i (1 : Fin 2)) = true := by
  rw [parallelThreshold_edge_root]
  refine ⟨i, ?_⟩
  by_cases h : ExplicitUsed order (unrank i)
  · rw [Padding.block_eq_pass order i h]
  · rw [Padding.block_eq_false order i h]

end

end RV.Extensions.UniformTC0.Routes.Leaves.PaddingTable
