module

public import Extensions.Route2.Encoding

@[expose] public section

/-!
# Polynomial-size occurrence padding

This file records the finite combinatorics behind a padded relational input.
An input position can serve as an occurrence index, so no active-domain
deduplication is needed.  A validity predicate can guard unused indices, and
equality of decoded values (rather than equality of indices) handles repeated
occurrences.

These lemmas establish polynomial expansion for a fixed vocabulary and a
fixed formula.  They do not construct a threshold circuit that finds the
occurrence boundaries in `RationalInput.encode`.
-/

namespace RV.Extensions.TC0Investigation.EncodingReduction

/-- Slots for one tuple of a fixed relation arity. -/
abbrev TupleSlot (N arity : Nat) := Fin arity → Fin N

/-- A dense database cell consists of a time occurrence and a tuple slot.
For a nullary relation, the tuple component is the unique empty function, so
there remains exactly one cell per time occurrence. -/
abbrev RelationCell (N arity : Nat) := Fin N × TupleSlot N arity

/-- Simultaneous choices for `quantifiers` fixed formula variables. -/
abbrev QuantifierSlots (N quantifiers : Nat) := Fin quantifiers → Fin N

@[simp] theorem card_tupleSlot (N arity : Nat) :
    Fintype.card (TupleSlot N arity) = N ^ arity := by
  simp [TupleSlot]

@[simp] theorem card_relationCell (N arity : Nat) :
    Fintype.card (RelationCell N arity) = N ^ (arity + 1) := by
  simp [RelationCell, TupleSlot, pow_succ, Nat.mul_comm]

/-- In particular, nullary relations require a time-indexed presence bit; they
do not disappear from the padded representation. -/
@[simp] theorem card_relationCell_zero (N : Nat) :
    Fintype.card (RelationCell N 0) = N := by
  simp

@[simp] theorem card_quantifierSlots (N quantifiers : Nat) :
    Fintype.card (QuantifierSlots N quantifiers) = N ^ quantifiers := by
  simp [QuantifierSlots]

/-- Adding any decidable validity guard can only reduce the number of
quantifier assignments. -/
theorem card_guardedQuantifierSlots_le (N quantifiers : Nat)
    (valid : Fin N → Prop) [DecidablePred valid] :
    Fintype.card
        {ρ : QuantifierSlots N quantifiers // ∀ i, valid (ρ i)} ≤
      N ^ quantifiers := by
  simpa using Fintype.card_subtype_le
    (fun ρ : QuantifierSlots N quantifiers => ∀ i, valid (ρ i))

/-- Dense cell positions for every relation of a fixed vocabulary, using
`N + 1` padded occurrence indices. -/
abbrev DatabaseCell (σ : Vocabulary) (N : Nat) :=
  Σ r : σ.Rel, RelationCell (N + 1) (σ.arity r)

@[simp] theorem card_databaseCell (σ : Vocabulary) (N : Nat) :
    Fintype.card (DatabaseCell σ N) =
      ∑ r : σ.Rel, (N + 1) ^ (σ.arity r + 1) := by
  rw [Fintype.card_sigma]
  simp only [card_relationCell]

/-- The largest relation arity of the fixed vocabulary.  It is zero when the
vocabulary has no relation symbols. -/
def maxArity (σ : Vocabulary) : Nat :=
  Finset.univ.sup σ.arity

theorem arity_le_maxArity (σ : Vocabulary) (r : σ.Rel) :
    σ.arity r ≤ maxArity σ := by
  exact Finset.le_sup (f := σ.arity) (Finset.mem_univ r)

/-- The complete dense relation table has polynomial size in the occurrence
bound.  The exponent and coefficient depend only on the fixed vocabulary. -/
theorem card_databaseCell_le_polynomial (σ : Vocabulary) (N : Nat) :
    Fintype.card (DatabaseCell σ N) ≤
      Fintype.card σ.Rel * (N + 1) ^ (maxArity σ + 1) := by
  rw [card_databaseCell]
  calc
    (∑ r : σ.Rel, (N + 1) ^ (σ.arity r + 1)) ≤
        ∑ _r : σ.Rel, (N + 1) ^ (maxArity σ + 1) := by
      apply Finset.sum_le_sum
      intro r _hr
      exact pow_le_pow_right' (by omega)
        (Nat.add_le_add_right (arity_le_maxArity σ r) 1)
    _ = Fintype.card σ.Rel * (N + 1) ^ (maxArity σ + 1) := by
      simp

section Occurrences

variable {α : Type*} [DecidableEq α]

/-- Enumerating a list of occurrences is equivalent to quantifying over the
deduplicated finite set for existential formulas.  Repeated values create
extra indices but do not change truth. -/
theorem exists_mem_toFinset_iff_exists_occurrence (xs : List α) (P : α → Prop) :
    (∃ x, x ∈ xs.toFinset ∧ P x) ↔
      ∃ i : Fin xs.length, P (xs.get i) := by
  simp only [List.mem_toFinset, List.exists_mem_iff_get]

/-- The corresponding universal equivalence.  This is what permits guarded
unrolling over all occurrences even in the presence of duplicates. -/
theorem forall_mem_toFinset_iff_forall_occurrence (xs : List α) (P : α → Prop) :
    (∀ x, x ∈ xs.toFinset → P x) ↔
      ∀ i : Fin xs.length, P (xs.get i) := by
  simp only [List.mem_toFinset, List.forall_mem_iff_get]

end Occurrences

/-- A concatenation of positive-width records contains no more records than
bits.  This is the basic reason an occurrence-index universe can have linear
size once the actual record boundaries are available. -/
theorem length_le_flatMap_length {α : Type*} (code : α → List Bool)
    (xs : List α) (positive : ∀ x, 0 < (code x).length) :
    xs.length ≤ (xs.flatMap code).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have hx := positive x
      omega

/-- Canonical natural-number records are a concrete positive-width instance. -/
theorem number_nat_fields_le_encoded_length (xs : List Nat) :
    xs.length ≤ (xs.flatMap encodeNat).length := by
  exact length_le_flatMap_length encodeNat xs encodeNat_length_pos

end RV.Extensions.TC0Investigation.EncodingReduction
