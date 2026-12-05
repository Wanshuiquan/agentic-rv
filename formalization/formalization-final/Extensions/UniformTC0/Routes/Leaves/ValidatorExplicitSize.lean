module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitBounds

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

open Structured ThresholdCircuit Layout
open RV.Extensions

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

private theorem size_andMany_le {w m B : Nat}
    (child : Fin m → ThresholdCircuit w) (h : ∀ i, (child i).size ≤ B) :
    (andMany child).size ≤ 1 + m * B := by
  rw [size_andMany]
  apply Nat.add_le_add_left
  calc
    (∑ i, (child i).size) ≤ ∑ _i : Fin m, B :=
      Finset.sum_le_sum fun i _ => h i
    _ = m * B := by simp

private theorem size_orMany_le {w m B : Nat}
    (child : Fin m → ThresholdCircuit w) (h : ∀ i, (child i).size ≤ B) :
    (orMany child).size ≤ 1 + m * B := by
  rw [size_orMany]
  apply Nat.add_le_add_left
  calc
    (∑ i, (child i).size) ≤ ∑ _i : Fin m, B :=
      Finset.sum_le_sum fun i _ => h i
    _ = m * B := by simp

/-- Size of one explicit canonical rational-cell check. -/
def cellSize (N : Nat) : Nat := 6 + 2 * N

/-- Size budget for all explicitly padded rational-cell loops. -/
def allCellsSize (σ : Vocabulary) (n N : Nat) : Nat :=
  let C := cellSize N
  let A := argumentSlots σ
  let R := Fintype.card σ.Rel
  let args := 1 + A * C
  let rows := 1 + N * args
  let times := 1 + N * rows
  let relations := 1 + R * times
  let timestamps := 1 + N * C
  let free := 1 + n * C
  2 + timestamps + relations + free

/-- Full explicit validator-tree size budget. -/
def sizeBudget (σ : Vocabulary) (n N : Nat) : Nat :=
  let R := Fintype.card σ.Rel
  let query := 4 + 2 * N
  let nonempty := 1 + N
  let owners := 1 + R * (1 + N * (1 + N * 4))
  let active := 1 + N * 3
  let distinct := 1 + N * (1 + N * (6 + rationalEqualitySize N))
  1 + allCellsSize σ n N + query + nonempty + owners + active + distinct

@[simp] theorem size_cellCanonical
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (c : RatCell σ n (capacity k)) :
    (cellCanonical (n := n) (k := k) order c).size = cellSize (capacity k) := by
  simp [cellCanonical, cellSize, inputWire, size_and2, size_or2,
    size_orMany, ThresholdCircuit.size]
  ring

private theorem size_refBit_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (capacity k)) (b : RatWire (capacity k)) :
    (refBit order r b).size ≤ 1 + 3 * capacity k := by
  cases r with
  | inl c => simp [refBit, inputWire, ThresholdCircuit.size]
  | inr u =>
      simp [refBit, inputWire, size_orMany, size_and2, ThresholdCircuit.size]
      ring_nf
      omega

private theorem size_componentBit_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (capacity k)) (c : NumericComponent)
    (b : Fin (capacity k)) :
    (componentBit order r c b).size ≤ 4 + 6 * capacity k := by
  have hs := size_refBit_le order r (.inl ())
  have hn := size_refBit_le order r (.inr (.inl b))
  have hd := size_refBit_le order r (.inr (.inr b))
  cases c <;> simp only [componentBit, ThresholdCircuit.size, size_and2] <;> omega

private theorem size_numericFeed_le {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ρ : Fin m → ValueRef σ n (capacity k))
    (q : Fin ((m * 3) * capacity k)) :
    (numericFeed order ρ q).size ≤ 4 + 6 * capacity k := by
  simp only [numericFeed]
  exact size_componentBit_le _ _ _ _

 theorem size_timestampEquality_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) :
    (timestampEquality (n := n) (k := k) order i j).size ≤
      rationalEqualitySize (capacity k) := by
  let ρ : Fin 2 → ValueRef σ n (capacity k) :=
    ![Sum.inl (.inl i), Sum.inl (.inl j)]
  change (subst (numericFeed order ρ)
    ((atomFamily equalityAtom).circuit (capacity k))).size ≤ _
  have hs := size_subst_le (numericFeed order ρ)
    ((atomFamily equalityAtom).circuit (capacity k)) (4 + 6 * capacity k)
    (by omega) (size_numericFeed_le order ρ)
  exact hs.trans (by
    unfold rationalEqualitySize
    have ha := (atomFamily equalityAtom).size_le (capacity k)
    nlinarith)

private theorem size_allCellsCanonical_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (allCellsCanonical (n := n) (k := k) order).size ≤
      allCellsSize σ n (capacity k) := by
  let N := capacity k
  let C := cellSize N
  let A := argumentSlots σ
  let R := Fintype.card σ.Rel
  have hcell (c : RatCell σ n N) : (cellCanonical (n := n) (k := k) order c).size ≤ C := by
    simpa [N, C] using le_of_eq (size_cellCanonical (n := n) (k := k) order c)
  have htime : (andMany fun i : Fin N =>
      cellCanonical (n := n) (k := k) order (.inl i)).size ≤ 1 + N * C :=
    size_andMany_le _ fun i => hcell _
  have hargs (ri : Fin R) (i j : Fin N) :
      (andMany fun a : Fin A =>
        if ha : a.val < σ.arity (order ri) then
          cellCanonical (n := n) (k := k) order (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
        else .const true).size ≤ 1 + A * C := by
    apply size_andMany_le
    intro a
    split
    · exact hcell _
    · simp [ThresholdCircuit.size]
      dsimp [C, cellSize]
      omega
  have hj (ri : Fin R) (i : Fin N) :
      (andMany fun j : Fin N => andMany fun a : Fin A =>
        if ha : a.val < σ.arity (order ri) then
          cellCanonical (n := n) (k := k) order (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
        else .const true).size ≤ 1 + N * (1 + A * C) :=
    size_andMany_le _ fun j => hargs ri i j
  have hi (ri : Fin R) :
      (andMany fun i : Fin N => andMany fun j : Fin N => andMany fun a : Fin A =>
        if ha : a.val < σ.arity (order ri) then
          cellCanonical (n := n) (k := k) order (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
        else .const true).size ≤ 1 + N * (1 + N * (1 + A * C)) :=
    size_andMany_le _ fun i => hj ri i
  have hrel : (andMany fun ri : Fin R =>
      andMany fun i : Fin N => andMany fun j : Fin N => andMany fun a : Fin A =>
        if ha : a.val < σ.arity (order ri) then
          cellCanonical (n := n) (k := k) order (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
        else .const true).size ≤
      1 + R * (1 + N * (1 + N * (1 + A * C))) :=
    size_andMany_le _ hi
  have hfree : (andMany fun v : Fin n =>
      cellCanonical (n := n) (k := k) order (.inr (.inr v))).size ≤ 1 + n * C :=
    size_andMany_le _ fun v => hcell _
  unfold allCellsCanonical ValidatorExplicitLoops.allCells
  rw [size_and2, size_and2]
  dsimp [allCellsSize, N, C, A, R] at *
  omega

private theorem size_uniqueQuery_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (uniqueQuery (n := n) (k := k) order).size ≤ 4 + 2 * capacity k := by
  simp [uniqueQuery, inputWire, size_and2, ThresholdCircuit.size]
  omega

private theorem size_nonempty_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (nonempty (n := n) (k := k) order).size ≤ 1 + capacity k := by
  simp [nonempty, inputWire, size_orMany, ThresholdCircuit.size]

private theorem size_rowOwner_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (rowOwner (n := n) (k := k) order).size ≤
      1 + Fintype.card σ.Rel * (1 + capacity k * (1 + capacity k * 4)) := by
  let N := capacity k
  have hat (ri : Fin (Fintype.card σ.Rel)) (i j : Fin N) :
      (rowOwnerAt (n := n) (k := k) order (order ri) i j).size ≤ 4 := by
    simp [rowOwnerAt, inputWire, size_or2, ThresholdCircuit.size]
  unfold rowOwner ValidatorExplicitLoops.rowOwners
  apply size_andMany_le
  intro ri
  apply size_andMany_le
  intro i
  apply size_andMany_le
  intro j
  exact hat ri i j

private theorem size_queryActive_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (queryActive (n := n) (k := k) order).size ≤ 1 + capacity k * 3 := by
  unfold queryActive
  apply size_orMany_le
  intro i
  simp [inputWire, size_and2, ThresholdCircuit.size]

private theorem size_timestampDistinctAt_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i j : Fin (capacity k)) :
    (timestampDistinctAt (n := n) (k := k) order i j).size ≤
      6 + rationalEqualitySize (capacity k) := by
  by_cases hij : i = j
  · simp [timestampDistinctAt, hij, ThresholdCircuit.size]
    omega
  · rw [timestampDistinctAt, if_neg hij, size_orMany]
    simp [Fin.sum_univ_succ, inputWire, ThresholdCircuit.size,
      size_timestampEquality_le order i j]
    have h := size_timestampEquality_le (n := n) order i j
    omega

private theorem size_timestampsDistinct_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (timestampsDistinct (n := n) (k := k) order).size ≤
      1 + capacity k * (1 + capacity k *
        (6 + rationalEqualitySize (capacity k))) := by
  unfold timestampsDistinct ValidatorExplicitLoops.timestampPairs
  apply size_andMany_le
  intro i
  apply size_andMany_le
  intro j
  exact size_timestampDistinctAt_le order i j

/-- The six-way explicit validator has the advertised polynomial tree-size budget. -/
theorem size_validator_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (validator (n := n) (k := k) order).size ≤
      sizeBudget σ n (capacity k) := by
  have h₁ := size_allCellsCanonical_le (n := n) (k := k) order
  have h₂ := size_uniqueQuery_le (n := n) (k := k) order
  have h₃ := size_nonempty_le (n := n) (k := k) order
  have h₄ := size_rowOwner_le (n := n) (k := k) order
  have h₅ := size_queryActive_le (n := n) (k := k) order
  have h₆ := size_timestampsDistinct_le (n := n) (k := k) order
  calc
    (validator (n := n) (k := k) order).size =
        1 + (allCellsCanonical order).size + (uniqueQuery order).size +
          (nonempty order).size + (rowOwner order).size +
          (queryActive order).size + (timestampsDistinct order).size := by
      simp [validator, size_andMany, Fin.sum_univ_succ]
      ring
    _ ≤ 1 + allCellsSize σ n (capacity k) + (4 + 2 * capacity k) +
          (1 + capacity k) +
          (1 + Fintype.card σ.Rel *
            (1 + capacity k * (1 + capacity k * 4))) +
          (1 + capacity k * 3) +
          (1 + capacity k * (1 + capacity k *
            (6 + rationalEqualitySize (capacity k)))) := by
      gcongr
    _ = sizeBudget σ n (capacity k) := by
      dsimp [sizeBudget]


/-- The explicit budget is polynomial in the dyadic capacity. -/
theorem sizeBudget_poly (σ : Vocabulary) (n : Nat) :
    Arithmetic.PolyBound (sizeBudget σ n) := by
  let R := Fintype.card σ.Rel
  let A := argumentSlots σ
  have hN := Arithmetic.PolyBound.id
  have hC : Arithmetic.PolyBound cellSize :=
    Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6)
      (Arithmetic.PolyBound.scale 2 hN)
  have hargs : Arithmetic.PolyBound (fun N => 1 + A * cellSize N) :=
    Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.scale A hC)
  have hrows : Arithmetic.PolyBound (fun N => 1 + N * (1 + A * cellSize N)) :=
    Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul hN hargs)
  have htimes : Arithmetic.PolyBound
      (fun N => 1 + N * (1 + N * (1 + A * cellSize N))) :=
    Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul hN hrows)
  have hrelations : Arithmetic.PolyBound
      (fun N => 1 + R * (1 + N * (1 + N * (1 + A * cellSize N)))) :=
    Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.scale R htimes)
  have hall : Arithmetic.PolyBound (allCellsSize σ n) := by
    unfold allCellsSize
    exact Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.add
        (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 2)
          (Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul hN hC)))
        hrelations)
      (Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.scale n hC))
  have hquery := Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 4)
    (Arithmetic.PolyBound.scale 2 hN)
  have howner : Arithmetic.PolyBound
      (fun N => 1 + R * (1 + N * (1 + N * 4))) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Arithmetic.PolyBound.one_add
        (Arithmetic.PolyBound.scale R
          (Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul hN
            (Arithmetic.PolyBound.one_add
              (Arithmetic.PolyBound.scale 4 hN)))))
  have hdistinct := Arithmetic.PolyBound.one_add
    (Arithmetic.PolyBound.mul hN (Arithmetic.PolyBound.one_add
      (Arithmetic.PolyBound.mul hN
        (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 6)
          rationalEqualitySize_poly))))
  unfold sizeBudget
  exact Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.add
        (Arithmetic.PolyBound.add
          (Arithmetic.PolyBound.add
            (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 1) hall)
              hquery)
            (Arithmetic.PolyBound.one_add hN))
          howner)
        (by simpa [Nat.mul_comm] using
          Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.scale 3 hN)))
      hdistinct

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit
