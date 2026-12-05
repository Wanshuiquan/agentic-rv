module

public import Extensions.Route3.BitEquality

@[expose] public section

/-!
# Finite tuple lookup from already-extracted fields

This module deliberately starts after bit extraction.  A caller supplies the
original-input positions of each fixed-width field and a validity circuit for
each candidate row.  Lookup is then a genuine unweighted threshold formula:
field equality, tuple conjunction, and a row disjunction.

This compares raw bit fields. It is not rational-value equality: unreduced
representations such as 1/2 and 2/4 require cross-product comparison instead.
Consequently this module does not yet prove relational-atom correctness for
`RationalInput.toEvent`.
-/

namespace RV.Extensions.TC0Investigation.Arithmetic

open ThresholdCircuit

variable {n width arity rows : Nat}

/-- Equality of two fixed-arity tuples of fixed-width bit fields. -/
def tupleEq
    (left right : Fin arity → Fin width → Fin n) : ThresholdCircuit n :=
  andMany (fun field => equalBits (left field) (right field))

@[simp] theorem eval_tupleEq (x : Fin n → Bool)
    (left right : Fin arity → Fin width → Fin n) :
    (tupleEq left right).eval x = true ↔
      ∀ field bit, x (left field bit) = x (right field bit) := by
  simp [tupleEq]

@[simp] theorem size_tupleEq
    (left right : Fin arity → Fin width → Fin n) :
    (tupleEq left right).size = 1 + arity * (1 + 9 * width) := by
  simp [tupleEq, size_andMany, Finset.sum_const]

theorem depth_tupleEq_le
    (left right : Fin arity → Fin width → Fin n) :
    (tupleEq left right).depth ≤ 5 := by
  rw [tupleEq, depth_andMany]
  have hsup :
      Finset.univ.sup (fun field =>
        (equalBits (left field) (right field)).depth) ≤ 4 :=
    Finset.sup_le fun field _ => depth_equalBits_le _ _
  omega

/-- Does the query tuple equal some valid row?  All field selectors point
directly into the original input, so no decoded values or oracle bits are
introduced. -/
def tupleLookup
    (rowValid : Fin rows → ThresholdCircuit n)
    (row : Fin rows → Fin arity → Fin width → Fin n)
    (query : Fin arity → Fin width → Fin n) : ThresholdCircuit n :=
  orMany (fun r => and2 (rowValid r) (tupleEq (row r) query))

@[simp] theorem eval_tupleLookup (x : Fin n → Bool)
    (rowValid : Fin rows → ThresholdCircuit n)
    (row : Fin rows → Fin arity → Fin width → Fin n)
    (query : Fin arity → Fin width → Fin n) :
    (tupleLookup rowValid row query).eval x = true ↔
      ∃ r, (rowValid r).eval x = true ∧
        ∀ field bit, x (row r field bit) = x (query field bit) := by
  simp [tupleLookup]

/-- Lookup adds only two formula levels above the larger of row validity and
fixed-width tuple equality. -/
theorem depth_tupleLookup_le (d : Nat)
    (rowValid : Fin rows → ThresholdCircuit n)
    (row : Fin rows → Fin arity → Fin width → Fin n)
    (query : Fin arity → Fin width → Fin n)
    (hvalid : ∀ r, (rowValid r).depth ≤ d) :
    (tupleLookup rowValid row query).depth ≤ 2 + max d 5 := by
  rw [tupleLookup, depth_orMany]
  have hchild : ∀ r,
      (and2 (rowValid r) (tupleEq (row r) query)).depth ≤
        1 + max d 5 := by
    intro r
    exact (depth_and2_le _ _).trans <|
      Nat.add_le_add_left
        (max_le_max (hvalid r) (depth_tupleEq_le _ _)) 1
  have hsup : Finset.univ.sup (fun r =>
      (and2 (rowValid r) (tupleEq (row r) query)).depth) ≤
        1 + max d 5 :=
    Finset.sup_le fun r _ => hchild r
  omega

/-- Polynomial size is explicit: lookup duplicates each supplied row-validity
formula once and adds linear work in rows, tuple arity, and field width. -/
theorem size_tupleLookup_le (B : Nat)
    (rowValid : Fin rows → ThresholdCircuit n)
    (row : Fin rows → Fin arity → Fin width → Fin n)
    (query : Fin arity → Fin width → Fin n)
    (hvalid : ∀ r, (rowValid r).size ≤ B) :
    (tupleLookup rowValid row query).size ≤
      1 + rows * (2 + B + arity * (1 + 9 * width)) := by
  rw [tupleLookup, size_orMany]
  have hsum :
      (∑ r, (and2 (rowValid r) (tupleEq (row r) query)).size) ≤
        ∑ _r : Fin rows, (2 + B + arity * (1 + 9 * width)) := by
    apply Finset.sum_le_sum
    intro r _
    rw [size_and2, size_tupleEq]
    have hr := hvalid r
    omega
  calc
    1 + ∑ r, (and2 (rowValid r) (tupleEq (row r) query)).size ≤
        1 + ∑ _r : Fin rows, (2 + B + arity * (1 + 9 * width)) :=
      Nat.add_le_add_left hsum 1
    _ = 1 + rows * (2 + B + arity * (1 + 9 * width)) := by simp

end RV.Extensions.TC0Investigation.Arithmetic
