module

public import Extensions.UniformTC0.Routes.Leaves.DatabaseBit
public import Extensions.UniformTC0.Routes.Formula.TreeCompiler

@[expose] public section

/-!
# Explicit validator loop nests

These loop combinators replace the three size-dependent uses of
`Fintype.equivFin` in the legacy validator. Relations use the one fixed schema
order. Row-cell arguments range over the fixed padded argument block and
out-of-arity coordinates contribute `true`, so every loop has a rectangular
arithmetic shape.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitLoops

open Structured ThresholdCircuit
open RV.Extensions.UniformTC0.Layout

variable {σ : Vocabulary} {n N width : Nat}

/-- Explicit rectangular loop over every physical rational cell. -/
def allCells (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (cell : RatCell σ n N → ThresholdCircuit width) : ThresholdCircuit width :=
  and2
    (andMany fun i : Fin N => cell (.inl i))
    (and2
      (andMany fun ri : Fin (Fintype.card σ.Rel) =>
        andMany fun i : Fin N =>
          andMany fun j : Fin N =>
            andMany fun a : Fin (argumentSlots σ) =>
              if ha : a.val < σ.arity (order ri) then
                cell (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
              else .const true)
      (andMany fun v : Fin n => cell (.inr (.inr v))))

/-- The rectangular cell loop is exact: padding coordinates impose no
condition, and every genuine timestamp, row-coordinate, and free-value cell
appears. -/
theorem eval_allCells_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (cell : RatCell σ n N → ThresholdCircuit width)
    (input : Fin width → Bool) (P : RatCell σ n N → Prop)
    (hcell : ∀ c, (cell c).eval input = true ↔ P c) :
    (allCells order cell).eval input = true ↔ ∀ c, P c := by
  simp only [allCells, eval_and2, eval_andMany]
  constructor
  · rintro ⟨ht, hr, hv⟩ c
    rcases c with i | c
    · exact (hcell (.inl i)).mp (ht i)
    · rcases c with q | v
      · rcases q with ⟨r, i, j, a⟩
        let ri : Fin (Fintype.card σ.Rel) := order.symm r
        have hri : order ri = r := order.apply_symm_apply r
        let a' : Fin (σ.arity (order ri)) :=
          cast (congrArg (fun s => Fin (σ.arity s)) hri.symm) a
        let ap : Fin (argumentSlots σ) := argumentIndex a'
        have hap : ap.val < σ.arity (order ri) := a'.isLt
        have he := hr ri i j ap
        rw [dif_pos hap] at he
        have haa : (⟨ap.val, hap⟩ : Fin (σ.arity (order ri))) = a' := by
          apply Fin.ext
          rfl
        have hsnd : a' ≍ a := by
          dsimp [a']
          exact cast_heq (congrArg (fun s => Fin (σ.arity s)) hri.symm) a
        have hpair :
            (⟨order ri, a'⟩ : Σ s, Fin (σ.arity s)) = ⟨r, a⟩ :=
          Sigma.ext hri hsnd
        have hc :
            (.inr (.inl ⟨order ri, i, j, ⟨ap.val, hap⟩⟩) : RatCell σ n N) =
              .inr (.inl ⟨r, i, j, a⟩) := by
          rw [haa]
          exact congrArg
            (fun q : Σ s, Fin (σ.arity s) =>
              (.inr (.inl ⟨q.1, i, j, q.2⟩) : RatCell σ n N)) hpair
        rw [hc] at he
        exact (hcell _).mp he
      · exact (hcell (.inr (.inr v))).mp (hv v)
  · intro h
    refine ⟨fun i => (hcell (.inl i)).mpr (h (.inl i)), ?_,
      fun v => (hcell (.inr (.inr v))).mpr (h (.inr (.inr v)))⟩
    intro ri i j a
    split
    · exact (hcell _).mpr (h _)
    · simp [ThresholdCircuit.eval]

/-- Explicit relation/time/row loop for the row-owner implication. -/
def rowOwners (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (rowOwner : (r : σ.Rel) → Fin N → Fin N → ThresholdCircuit width) :
    ThresholdCircuit width :=
  andMany fun ri : Fin (Fintype.card σ.Rel) =>
    andMany fun i : Fin N =>
      andMany fun j : Fin N => rowOwner (order ri) i j

theorem eval_rowOwners_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (rowOwner : (r : σ.Rel) → Fin N → Fin N → ThresholdCircuit width)
    (input : Fin width → Bool)
    (P : (r : σ.Rel) → Fin N → Fin N → Prop)
    (hrow : ∀ r i j, (rowOwner r i j).eval input = true ↔ P r i j) :
    (rowOwners order rowOwner).eval input = true ↔ ∀ r i j, P r i j := by
  simp only [rowOwners, eval_andMany]
  constructor
  · intro h r i j
    exact (hrow r i j).mp (by simpa using h (order.symm r) i j)
  · intro h ri i j
    exact (hrow (order ri) i j).mpr (h (order ri) i j)

/-- Explicit square loop over all timestamp pairs. -/
def timestampPairs
    (pair : Fin N → Fin N → ThresholdCircuit width) : ThresholdCircuit width :=
  andMany fun i : Fin N => andMany fun j : Fin N => pair i j

theorem eval_timestampPairs_iff
    (pair : Fin N → Fin N → ThresholdCircuit width)
    (input : Fin width → Bool) (P : Fin N → Fin N → Prop)
    (hpair : ∀ i j, (pair i j).eval input = true ↔ P i j) :
    (timestampPairs pair).eval input = true ↔ ∀ i j, P i j := by
  simp only [timestampPairs, eval_andMany]
  constructor
  · intro h i j
    exact (hpair i j).mp (h i j)
  · intro h i j
    exact (hpair i j).mpr (h i j)

end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitLoops
