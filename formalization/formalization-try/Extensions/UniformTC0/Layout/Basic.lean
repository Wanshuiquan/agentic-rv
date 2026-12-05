module

public import Extensions.Structured.Wires

@[expose] public section

/-!
# An arithmetic tuple layout for uniform constructions

The older structured encoding indexes its wires by sums and dependent sums and
then invokes `Fintype.equivFin`.  That is convenient for nonuniform circuits,
but does not expose the address arithmetic to a direct-connection machine.
This file gives a rectangular, power-of-two padded address space.  Its rank and
unrank maps are the standard mixed-radix maps (`*`/`+` and `/`/`%`) supplied by
`finProdFinEquiv`; no enumeration of a finite type occurs on this path.
-/

namespace RV.Extensions.UniformTC0.Layout

open Structured

/-- The public rectangular capacity represented by `k` address bits. -/
def capacity (k : Nat) : Nat := 2 ^ k

@[simp] theorem capacity_pos (k : Nat) : 0 < capacity k := by
  simp [capacity]

/-- Fixed power-of-two padding for the relation coordinate. -/
def relationSlots (σ : Vocabulary) : Nat := 2 ^ Fintype.card σ.Rel

/-- A fixed exponent large enough for every argument coordinate. -/
def argumentExponent (σ : Vocabulary) : Nat :=
  1 + ∑ r : σ.Rel, σ.arity r

/-- Fixed power-of-two padding for argument coordinates. -/
def argumentSlots (σ : Vocabulary) : Nat := 2 ^ argumentExponent σ

/-- Fixed power-of-two padding for free-variable coordinates. -/
def variableSlots (n : Nat) : Nat := 2 ^ n

@[simp] theorem relationSlots_pos (σ : Vocabulary) : 0 < relationSlots σ := by
  simp [relationSlots]

@[simp] theorem argumentSlots_pos (σ : Vocabulary) : 0 < argumentSlots σ := by
  simp [argumentSlots]

@[simp] theorem variableSlots_pos (n : Nat) : 0 < variableSlots n := by
  simp [variableSlots]

/-- Eight explicit fields: a three-bit tag, time, relation, row, argument,
two-bit rational part, rational bit, and free-variable index. -/
structure Address (σ : Vocabulary) (n k : Nat) where
  tag : Fin 8
  time : Fin (capacity k)
  relation : Fin (relationSlots σ)
  row : Fin (capacity k)
  argument : Fin (argumentSlots σ)
  ratPart : Fin 4
  bit : Fin (capacity k)
  freeVar : Fin (variableSlots n)
deriving DecidableEq

/-- The exact rectangular input width. -/
def width (σ : Vocabulary) (n k : Nat) : Nat :=
  8 * capacity k * relationSlots σ * capacity k * argumentSlots σ *
    4 * capacity k * variableSlots n

/-- Fixed schema coefficient in the cubic width formula. -/
def widthCoefficient (σ : Vocabulary) (n : Nat) : Nat :=
  32 * relationSlots σ * argumentSlots σ * variableSlots n

theorem width_eq_coefficient_mul_cube (σ : Vocabulary) (n k : Nat) :
    width σ n k = widthCoefficient σ n * (capacity k) ^ 3 := by
  simp only [width, widthCoefficient]
  ring

theorem capacity_le_width (σ : Vocabulary) (n k : Nat) :
    capacity k ≤ width σ n k := by
  rw [width_eq_coefficient_mul_cube]
  have hc : 0 < capacity k := capacity_pos k
  have hcoef : 0 < widthCoefficient σ n := by
    simp [widthCoefficient]
  have hcube : capacity k ≤ (capacity k) ^ 3 := Nat.le_pow (by omega)
  calc
    capacity k ≤ (capacity k) ^ 3 := hcube
    _ ≤ widthCoefficient σ n * (capacity k) ^ 3 := by
      exact Nat.le_mul_of_pos_left _ hcoef

/-- Increasing the public address-bit parameter strictly increases capacity. -/
theorem capacity_strictMono : StrictMono capacity := by
  intro k l hkl
  exact Nat.pow_lt_pow_right (by omega) hkl

/-- The tuple width uniquely determines its public address-bit parameter. -/
theorem width_strictMono (σ : Vocabulary) (n : Nat) :
    StrictMono (width σ n) := by
  intro k l hkl
  rw [width_eq_coefficient_mul_cube, width_eq_coefficient_mul_cube]
  have hc := capacity_strictMono hkl
  have hp : capacity k ^ 3 < capacity l ^ 3 := by
    exact Nat.pow_lt_pow_left hc (by omega)
  exact Nat.mul_lt_mul_of_pos_left hp (by simp [widthCoefficient])

theorem width_injective (σ : Vocabulary) (n : Nat) :
    Function.Injective (width σ n) :=
  (width_strictMono σ n).injective

/-! ## Explicit mixed-radix flattening -/

abbrev Tail₆ (σ : Vocabulary) (n k : Nat) :=
  Fin (capacity k) × (Fin (relationSlots σ) ×
    (Fin (capacity k) × (Fin (argumentSlots σ) ×
      (Fin 4 × (Fin (capacity k) × Fin (variableSlots n))))))

def toProduct {σ : Vocabulary} {n k : Nat} (a : Address σ n k) :
    Fin 8 × Tail₆ σ n k :=
  (a.tag, (a.time, (a.relation, (a.row,
    (a.argument, (a.ratPart, (a.bit, a.freeVar)))))))

def ofProduct {σ : Vocabulary} {n k : Nat}
    (a : Fin 8 × Tail₆ σ n k) : Address σ n k :=
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1,
    a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2⟩

@[simp] theorem ofProduct_toProduct {σ : Vocabulary} {n k : Nat}
    (a : Address σ n k) : ofProduct (toProduct a) = a := by
  cases a
  rfl

@[simp] theorem toProduct_ofProduct {σ : Vocabulary} {n k : Nat}
    (a : Fin 8 × Tail₆ σ n k) : toProduct (ofProduct a) = a := by
  rcases a with ⟨tag, time, relation, row, argument, part, bit, freeVar⟩
  rfl

def tailEquiv {σ : Vocabulary} {n k : Nat} :
    Tail₆ σ n k ≃ Fin (capacity k * (relationSlots σ *
      (capacity k * (argumentSlots σ * (4 * (capacity k * variableSlots n)))))) :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Equiv.prodCongr (Equiv.refl _) <|
      (Equiv.prodCongr (Equiv.refl _) <|
        (Equiv.prodCongr (Equiv.refl _) <|
          (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
        ).trans finProdFinEquiv
      ).trans finProdFinEquiv
    ).trans finProdFinEquiv
  ).trans finProdFinEquiv

def tupleEquiv {σ : Vocabulary} {n k : Nat} :
    (Fin 8 × Tail₆ σ n k) ≃ Fin (width σ n k) :=
  ((Equiv.prodCongr (Equiv.refl _) tailEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp only [width]; ring))

/-- Arithmetic mixed-radix rank. -/
def rank {σ : Vocabulary} {n k : Nat} (a : Address σ n k) : Fin (width σ n k) :=
  tupleEquiv (toProduct a)

/-- Arithmetic mixed-radix decode.  Operationally the inverse repeatedly uses
division and remainder by the displayed positive radices. -/
def unrank {σ : Vocabulary} {n k : Nat} (i : Fin (width σ n k)) : Address σ n k :=
  ofProduct (tupleEquiv.symm i)

@[simp] theorem unrank_rank {σ : Vocabulary} {n k : Nat} (a : Address σ n k) :
    unrank (rank a) = a := by
  simp [rank, unrank]

@[simp] theorem rank_unrank {σ : Vocabulary} {n k : Nat}
    (i : Fin (width σ n k)) : rank (unrank i) = i := by
  simp [rank, unrank]

theorem rank_injective {σ : Vocabulary} {n k : Nat} :
    Function.Injective (rank : Address σ n k → Fin (width σ n k)) := by
  intro a b h
  simpa using congrArg unrank h

theorem unrank_injective {σ : Vocabulary} {n k : Nat} :
    Function.Injective (unrank : Fin (width σ n k) → Address σ n k) := by
  intro i j h
  simpa using congrArg rank h

/-- The flattened value is the usual left-to-right Horner evaluation.  This
lemma is the concrete address formula used by local-query implementations. -/
theorem rank_val {σ : Vocabulary} {n k : Nat} (a : Address σ n k) :
    (rank a).val =
      (((((((a.tag.val * capacity k + a.time.val) * relationSlots σ +
        a.relation.val) * capacity k + a.row.val) * argumentSlots σ +
        a.argument.val) * 4 + a.ratPart.val) * capacity k + a.bit.val) *
        variableSlots n + a.freeVar.val) := by
  simp [rank, tupleEquiv, tailEquiv, toProduct, finProdFinEquiv]
  ring
end RV.Extensions.UniformTC0.Layout
