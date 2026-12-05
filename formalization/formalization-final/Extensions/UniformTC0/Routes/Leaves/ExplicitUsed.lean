module

public import Extensions.UniformTC0.Layout.Completion

@[expose] public section

/-!
# Arithmetic characterization of semantic tuple coordinates

This removes the existential old-wire test from the padding table.  Membership
is decided from the eight displayed tuple fields and the fixed schema table.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves

open Structured Layout

noncomputable section

variable {σ : Vocabulary} {n k : Nat}

def RatShape (a : Address σ n k) : Prop :=
  (a.ratPart.val = 0 ∧ a.bit.val = 0) ∨
    a.ratPart.val = 1 ∨ a.ratPart.val = 2

def ExplicitUsed (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (a : Address σ n k) : Prop :=
  (a.tag.val = 0 ∧ a.relation.val = 0 ∧ a.row.val = 0 ∧
    a.argument.val = 0 ∧ a.ratPart.val = 0 ∧ a.bit.val = 0 ∧
    a.freeVar.val = 0) ∨
  (a.tag.val = 1 ∧ a.relation.val = 0 ∧ a.row.val = 0 ∧
    a.argument.val = 0 ∧ a.freeVar.val = 0 ∧ RatShape a) ∨
  (a.tag.val = 2 ∧ a.relation.val < Fintype.card σ.Rel ∧
    a.argument.val = 0 ∧ a.ratPart.val = 0 ∧ a.bit.val = 0 ∧
    a.freeVar.val = 0) ∨
  (a.tag.val = 3 ∧
    ∃ hr : a.relation.val < Fintype.card σ.Rel,
      a.argument.val < σ.arity (order ⟨a.relation.val, hr⟩) ∧
      a.freeVar.val = 0 ∧ RatShape a) ∨
  (a.tag.val = 4 ∧ a.relation.val = 0 ∧ a.row.val = 0 ∧
    a.argument.val = 0 ∧ a.ratPart.val = 0 ∧ a.bit.val = 0 ∧
    a.freeVar.val = 0) ∨
  (a.tag.val = 5 ∧ a.time.val = 0 ∧ a.relation.val = 0 ∧
    a.row.val = 0 ∧ a.argument.val = 0 ∧ a.freeVar.val < n ∧ RatShape a)

private theorem address_ext_val {a b : Address σ n k}
    (htag : a.tag.val = b.tag.val) (htime : a.time.val = b.time.val)
    (hrel : a.relation.val = b.relation.val) (hrow : a.row.val = b.row.val)
    (harg : a.argument.val = b.argument.val) (hpart : a.ratPart.val = b.ratPart.val)
    (hbit : a.bit.val = b.bit.val) (hvar : a.freeVar.val = b.freeVar.val) : a = b := by
  cases a
  cases b
  simp_all [Fin.ext_iff]

@[simp] private theorem zCapacity_val : (zCapacity (k := k)).val = 0 := rfl
@[simp] private theorem zRelation_val : (zRelation (σ := σ)).val = 0 := rfl
@[simp] private theorem zArgument_val : (zArgument (σ := σ)).val = 0 := rfl
@[simp] private theorem zVariable_val : (zVariable (n := n)).val = 0 := rfl

@[simp] private lemma relationIndex_val
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (r : σ.Rel) :
    (relationIndex order r).val = (order.symm r).val := rfl

@[simp] private lemma argumentIndex_val {r : σ.Rel} (i : Fin (σ.arity r)) :
    (argumentIndex (r := r) i).val = i.val := rfl

@[simp] private lemma variableIndex_val (v : Fin n) :
    (variableIndex v).val = v.val := rfl

theorem explicitUsed_iff_used
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (a : Address σ n k) :
    ExplicitUsed order a ↔ Used order a := by
  constructor
  · intro h
    unfold Used
    unfold ExplicitUsed at h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5
    · rcases h0 with ⟨htag, hrel, hrow, harg, hrat, hbit, hfree⟩
      refine ⟨Sum.inl a.time, ?_⟩
      apply address_ext_val <;>
        simp_all [wireAddress, baseAddress]
    · rcases h1 with ⟨htag, hrel, hrow, harg, hfree, hRat⟩
      unfold RatShape at hRat
      rcases hRat with hR0 | hR12
      · rcases hR0 with ⟨hrat, hbit⟩
        refine ⟨Sum.inr (Sum.inl (Sum.inl a.time,
          (Sum.inl default : RatWire (capacity k)))), ?_⟩
        apply address_ext_val <;>
          simp_all [wireAddress, cellAddress, ratAddress, baseAddress]
      · rcases hR12 with hR1 | hR2
        · refine ⟨Sum.inr (Sum.inl (Sum.inl a.time,
            Sum.inr (Sum.inl a.bit))), ?_⟩
          apply address_ext_val <;>
            simp_all [wireAddress, cellAddress, ratAddress, baseAddress]
        · refine ⟨Sum.inr (Sum.inl (Sum.inl a.time,
            Sum.inr (Sum.inr a.bit))), ?_⟩
          apply address_ext_val <;>
            simp_all [wireAddress, cellAddress, ratAddress, baseAddress]
    · rcases h2 with ⟨htag, hrelLt, harg, hrat, hbit, hfree⟩
      refine ⟨Sum.inr (Sum.inr (Sum.inl
        ⟨order ⟨a.relation.val, hrelLt⟩, a.time, a.row⟩)), ?_⟩
      apply address_ext_val <;>
        simp_all [wireAddress, baseAddress, relationIndex,
          order.symm_apply_apply]
    · rcases h3 with ⟨htag, hrelLt, hargLt, hfree, hRat⟩
      unfold RatShape at hRat
      rcases hRat with hR0 | hR12
      · rcases hR0 with ⟨hrat, hbit⟩
        refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl
          ⟨order ⟨a.relation.val, hrelLt⟩, a.time, a.row,
            ⟨a.argument.val, hargLt⟩⟩),
          (Sum.inl default : RatWire (capacity k)))), ?_⟩
        apply address_ext_val <;>
          simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
            relationIndex, argumentIndex, order.symm_apply_apply]
      · rcases hR12 with hR1 | hR2
        · refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl
            ⟨order ⟨a.relation.val, hrelLt⟩, a.time, a.row,
              ⟨a.argument.val, hargLt⟩⟩),
            Sum.inr (Sum.inl a.bit))), ?_⟩
          apply address_ext_val <;>
            simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
              relationIndex, argumentIndex, order.symm_apply_apply]
        · refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl
            ⟨order ⟨a.relation.val, hrelLt⟩, a.time, a.row,
              ⟨a.argument.val, hargLt⟩⟩),
            Sum.inr (Sum.inr a.bit))), ?_⟩
          apply address_ext_val <;>
            simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
              relationIndex, argumentIndex, order.symm_apply_apply]
    · rcases h4 with ⟨htag, hrel, hrow, harg, hrat, hbit, hfree⟩
      refine ⟨Sum.inr (Sum.inr (Sum.inr a.time)), ?_⟩
      apply address_ext_val <;>
        simp_all [wireAddress, baseAddress]
    · rcases h5 with ⟨htag, htime, hrel, hrow, harg, hfreeLt, hRat⟩
      unfold RatShape at hRat
      rcases hRat with hR0 | hR12
      · rcases hR0 with ⟨hrat, hbit⟩
        refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr
          ⟨a.freeVar.val, hfreeLt⟩),
          (Sum.inl default : RatWire (capacity k)))), ?_⟩
        apply address_ext_val <;>
          simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
            variableIndex]
      · rcases hR12 with hR1 | hR2
        · refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr
            ⟨a.freeVar.val, hfreeLt⟩),
            Sum.inr (Sum.inl a.bit))), ?_⟩
          apply address_ext_val <;>
            simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
              variableIndex]
        · refine ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr
            ⟨a.freeVar.val, hfreeLt⟩),
            Sum.inr (Sum.inr a.bit))), ?_⟩
          apply address_ext_val <;>
            simp_all [wireAddress, cellAddress, ratAddress, baseAddress,
              variableIndex]
  · intro h
    unfold Used at h
    rcases h with ⟨w, rfl⟩
    rcases w with i | w
    · simp [ExplicitUsed, wireAddress, baseAddress]
    · rcases w with ⟨c, b⟩ | w
      · rcases c with i | c
        · rcases b with u | b
          · simp [ExplicitUsed, RatShape, wireAddress, cellAddress,
                  ratAddress, baseAddress]
          · rcases b with i' | i' <;>
              simp [ExplicitUsed, RatShape, wireAddress, cellAddress,
                    ratAddress, baseAddress]
        · rcases c with ⟨r, i, j, arg⟩ | v
          · have htag3 :
                ExplicitUsed (n := n) order
                  (cellAddress (n := n) order (Sum.inr (Sum.inl ⟨r, i, j, arg⟩)) b) := by
              have hfin :
                  (⟨(order.symm r).val, (order.symm r).isLt⟩ :
                    Fin (Fintype.card σ.Rel)) = order.symm r :=
                Fin.ext rfl
              rcases b with u | b
              · dsimp [ExplicitUsed]
                right; right; right; left
                constructor
                · simp [cellAddress, ratAddress, baseAddress]
                · refine ⟨(order.symm r).isLt, ?_⟩
                  constructor
                  · simpa [cellAddress, ratAddress, baseAddress,
                      relationIndex, argumentIndex, hfin,
                      order.apply_symm_apply] using arg.isLt
                  · constructor
                    · simp [cellAddress, ratAddress, baseAddress]
                    · simp [RatShape, cellAddress, ratAddress, baseAddress]
              · rcases b with i' | i'
                all_goals
                  dsimp [ExplicitUsed]
                  right; right; right; left
                  constructor
                  · simp [cellAddress, ratAddress, baseAddress]
                  · refine ⟨(order.symm r).isLt, ?_⟩
                    constructor
                    · simpa [cellAddress, ratAddress, baseAddress,
                        relationIndex, argumentIndex, hfin,
                        order.apply_symm_apply] using arg.isLt
                    · constructor
                      · simp [cellAddress, ratAddress, baseAddress]
                      · simp [RatShape, cellAddress, ratAddress, baseAddress]
            simpa [wireAddress] using htag3
          · rcases b with u | b
            · simp [ExplicitUsed, RatShape, wireAddress, cellAddress,
                    ratAddress, baseAddress, variableIndex, v.isLt]
            · rcases b with i' | i' <;>
                simp [ExplicitUsed, RatShape, wireAddress, cellAddress,
                      ratAddress, baseAddress, variableIndex, v.isLt]
      · rcases w with ⟨r, i, j⟩ | i
        · dsimp [ExplicitUsed]
          right; right; left
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [wireAddress, baseAddress]
          · simpa [wireAddress, baseAddress, relationIndex] using
              (order.symm r).isLt
          · simp [wireAddress, baseAddress]
          · simp [wireAddress, baseAddress]
          · simp [wireAddress, baseAddress]
          · simp [wireAddress, baseAddress]
        · simp [ExplicitUsed, wireAddress, baseAddress]

end

end RV.Extensions.UniformTC0.Routes.Leaves
