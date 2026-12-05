module

public import Extensions.Targets

@[expose] public section

/-!
# Nullary relation rows

Rows of arity zero consume no bits after their count.  Their list multiplicity
collapses to a zero/nonzero test only when the snapshot is converted to a
`Finset`.  These semantic lemmas justify treating the nullary case separately;
they do not construct the complete typed parser or a circuit for it.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Construction

open RV.Extensions

def nullaryRealRow : Fin 0 → ℝ := fun i => Fin.elim0 i

theorem nullary_row_ext {α : Type} (row : Fin 0 → α) :
    row = fun i => Fin.elim0 i := by
  funext i
  exact Fin.elim0 i

theorem nullary_encoded_row_empty (row : Fin 0 → BinaryRat) :
    (List.ofFn fun k : Fin 0 => (row k).encode).flatten = [] := by
  simp

theorem nullary_encoded_rows_empty (rows : List (Fin 0 → BinaryRat)) :
    (rows.map fun row =>
      (List.ofFn fun k : Fin 0 => (row k).encode).flatten).flatten = [] := by
  induction rows with
  | nil => simp
  | cons row rows ih => simp

private theorem nullary_real_rows_replicate
    (rows : List (Fin 0 → BinaryRat)) :
    rows.map (fun row => fun j => ((row j).value : ℝ)) =
      List.replicate rows.length nullaryRealRow := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      have hrow : (fun j => ((row j).value : ℝ)) = nullaryRealRow := by
        funext j
        exact Fin.elim0 j
      simp [hrow, ih, List.replicate_succ]

private theorem replicate_toFinset_succ {α : Type} [DecidableEq α]
    (x : α) (n : Nat) :
    (List.replicate (n + 1) x).toFinset = {x} := by
  ext y
  simp

theorem nullary_snapshot_toFinset
    (rows : List (Fin 0 → BinaryRat)) :
    (rows.map (fun row => fun j => ((row j).value : ℝ))).toFinset =
      if rows = [] then ∅ else {nullaryRealRow} := by
  classical
  rw [nullary_real_rows_replicate]
  cases rows with
  | nil => simp
  | cons row rows =>
      simp only [List.length_cons, List.cons_ne_nil, ↓reduceIte]
      exact replicate_toFinset_succ nullaryRealRow rows.length

theorem nullary_snapshot_eq_of_nonempty
    {left right : List (Fin 0 → BinaryRat)}
    (hl : left ≠ []) (hr : right ≠ []) :
    (left.map (fun row => fun j => ((row j).value : ℝ))).toFinset =
      (right.map (fun row => fun j => ((row j).value : ℝ))).toFinset := by
  classical
  rw [nullary_snapshot_toFinset, nullary_snapshot_toFinset]
  simp [hl, hr]

end RV.Extensions.TC0Investigation.BoundaryVerification.Construction
