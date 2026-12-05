module

public import Extensions.UniformTC0.NRA.Image
public import Extensions.Structured.RationalEquality

@[expose] public section

namespace RV.Extensions.UniformTC0.NRA

open RV.Extensions Structured Structured.Arithmetic ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

def validatorSizeBudget (σ : Vocabulary) (n N : Nat) : Nat :=
  let A := ∑ r : σ.Rel, σ.arity r
  let R := Fintype.card σ.Rel
  1 + (1 + (N + A*N*N + n) * (6 + 2*N)) +
    (4 + 2*N) + (1 + N) + (1 + 4*(R*N*N)) + (1 + 3*N) +
    (1 + N*N*(6 + rationalEqualitySize N))

theorem size_timestampEquality_le (i j : Fin N) :
    (timestampEquality (σ := σ) (n := n) i j).size ≤ rationalEqualitySize N := by
  exact size_compileAtom_le equalityAtom
    ![(Sum.inl (.inl i)), (Sum.inl (.inl j))]

theorem size_cellCanonicalCircuit (c : RatCell σ n N) :
    (cellCanonicalCircuit c).size = 6 + 2*N := by
  simp [cellCanonicalCircuit, denominatorPositiveCircuit, canonicalSignCircuit,
    inputAt, size_and2, size_or2, size_orMany, ThresholdCircuit.size]
  ring

theorem size_allCellsCanonicalCircuit :
    (allCellsCanonicalCircuit (σ := σ) (n := n) (N := N)).size =
      1 + (N + (∑ r : σ.Rel, σ.arity r)*N*N + n) * (6 + 2*N) := by
  simp [allCellsCanonicalCircuit, size_cellCanonicalCircuit (σ := σ) (n := n), RatCell,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
  rw [Finset.sum_mul, Finset.sum_mul]
  have hsum : (∑ r : σ.Rel, N * (N * σ.arity r)) =
      ∑ r : σ.Rel, σ.arity r * N * N := by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsum]
  omega

theorem size_uniqueQueryCircuit :
    (uniqueQueryCircuit (σ := σ) (n := n) (N := N)).size = 4 + 2*N := by
  simp [uniqueQueryCircuit, inputAt, size_and2, ThresholdCircuit.size]
  ring

theorem size_nonemptyCircuit :
    (nonemptyCircuit (σ := σ) (n := n) (N := N)).size = 1 + N := by
  simp [nonemptyCircuit, inputAt, size_orMany, ThresholdCircuit.size]

theorem size_rowOwnerCircuit :
    (rowOwnerCircuit (σ := σ) (n := n) (N := N)).size =
      1 + 4 * (Fintype.card σ.Rel * N * N) := by
  simp [rowOwnerCircuit, RowSlot, inputAt, size_andMany, size_or2,
    ThresholdCircuit.size, Fintype.card_sigma, Fintype.card_prod]
  ring

theorem size_queryActiveCircuit :
    (queryActiveCircuit (σ := σ) (n := n) (N := N)).size = 1 + 3*N := by
  simp [queryActiveCircuit, inputAt, size_orMany, size_and2, ThresholdCircuit.size]
  ring

theorem size_timestampDistinctPairCircuit_le (i j : Fin N) :
    (timestampDistinctPairCircuit (σ := σ) (n := n) i j).size ≤
      6 + rationalEqualitySize N := by
  by_cases h : i = j
  · simp [timestampDistinctPairCircuit, h, ThresholdCircuit.size]
    omega
  · have hs : (timestampDistinctPairCircuit (σ := σ) (n := n) i j).size =
        6 + (timestampEquality (σ := σ) (n := n) i j).size := by
      simp [timestampDistinctPairCircuit, h, size_orMany,
        Fin.sum_univ_succ, ThresholdCircuit.size, inputAt]
      omega
    rw [hs]
    have heq := size_timestampEquality_le (σ := σ) (n := n) i j
    omega

theorem size_timestampsDistinctCircuit_le :
    (timestampsDistinctCircuit (σ := σ) (n := n) (N := N)).size ≤
      1 + N*N*(6 + rationalEqualitySize N) := by
  simp only [timestampsDistinctCircuit, size_andMany]
  calc
    1 + ∑ k : Fin (Fintype.card (Fin N × Fin N)),
        (timestampDistinctPairCircuit (σ := σ) (n := n)
          ((Fintype.equivFin (Fin N × Fin N)).symm k).1
          ((Fintype.equivFin (Fin N × Fin N)).symm k).2).size ≤
      1 + ∑ _k : Fin (Fintype.card (Fin N × Fin N)),
        (6 + rationalEqualitySize N) := by
          gcongr with k
          exact size_timestampDistinctPairCircuit_le (σ := σ) (n := n) _ _
    _ = 1 + N*N*(6 + rationalEqualitySize N) := by simp

theorem size_validator_le :
    (validator (σ := σ) (n := n) (N := N)).size ≤ validatorSizeBudget σ n N := by
  rw [validator, size_andMany]
  simp [Fin.sum_univ_succ]
  rw [size_allCellsCanonicalCircuit (σ := σ) (n := n) (N := N),
    size_uniqueQueryCircuit (σ := σ) (n := n) (N := N),
    size_nonemptyCircuit (σ := σ) (n := n) (N := N),
    size_rowOwnerCircuit (σ := σ) (n := n) (N := N),
    size_queryActiveCircuit (σ := σ) (n := n) (N := N)]
  have hd := size_timestampsDistinctCircuit_le (σ := σ) (n := n) (N := N)
  dsimp [validatorSizeBudget]
  omega

theorem validatorSizeBudget_poly (σ : Vocabulary) (n : Nat) :
    PolyBound (validatorSizeBudget σ n) := by
  let A := ∑ r : σ.Rel, σ.arity r
  let R := Fintype.card σ.Rel
  have hN := PolyBound.id
  have hN2 : PolyBound (fun N => N*N) := PolyBound.mul hN hN
  have hrat := rationalEqualitySize_poly
  have hAN2 : PolyBound (fun N => A*N*N) := by
    simpa [Nat.mul_assoc] using PolyBound.scale A hN2
  have hRN2 : PolyBound (fun N => 4*(R*N*N)) := by
    have := PolyBound.scale (4*R) hN2
    simpa [Nat.mul_assoc] using this
  unfold validatorSizeBudget
  exact PolyBound.add
    (PolyBound.add
      (PolyBound.add
        (PolyBound.add
          (PolyBound.add
            (PolyBound.add (PolyBound.const 1)
              (PolyBound.one_add
                (PolyBound.mul
                  (PolyBound.add
                    (PolyBound.add hN hAN2)
                    (PolyBound.const n))
                  (PolyBound.add (PolyBound.const 6) (PolyBound.scale 2 hN)))))
            (PolyBound.add (PolyBound.const 4) (PolyBound.scale 2 hN)))
          (PolyBound.one_add hN))
        (PolyBound.one_add hRN2))
      (PolyBound.one_add (PolyBound.scale 3 hN)))
    (PolyBound.one_add
      (PolyBound.mul hN2 (PolyBound.add (PolyBound.const 6) hrat)))

def validatorDepth : Nat := rationalEqualityDepth + 10

theorem depth_timestampEquality_le (i j : Fin N) :
    (timestampEquality (σ := σ) (n := n) i j).depth ≤ rationalEqualityDepth :=
  depth_compileAtom_le equalityAtom
    ![(Sum.inl (.inl i)), (Sum.inl (.inl j))]

theorem depth_validator_le :
    (validator (σ := σ) (n := n) (N := N)).depth ≤ validatorDepth := by
  have hor {m d : Nat} (child : Fin m →
      ThresholdCircuit (Fintype.card (Wire σ n N)))
      (hchild : ∀ i, (child i).depth ≤ d) :
      (orMany child).depth ≤ 1 + d := by
    rw [depth_orMany]
    apply Nat.add_le_add_left
    exact Finset.sup_le fun i _ => hchild i
  have hand {m d : Nat} (child : Fin m →
      ThresholdCircuit (Fintype.card (Wire σ n N)))
      (hchild : ∀ i, (child i).depth ≤ d) :
      (andMany child).depth ≤ 1 + d := by
    rw [depth_andMany]
    apply Nat.add_le_add_left
    exact Finset.sup_le fun i _ => hchild i
  have hin (w : Wire σ n N) : (inputAt w).depth ≤ 0 := by
    simp [inputAt, ThresholdCircuit.depth]
  have hneg (w : Wire σ n N) : ((inputAt w).neg).depth ≤ 1 := by
    simp [inputAt, ThresholdCircuit.depth]
  have hden (c : RatCell σ n N) : (denominatorPositiveCircuit c).depth ≤ 1 := by
    exact hor _ fun k => hin _
  have hnum (c : RatCell σ n N) :
      (orMany fun k : Fin N => inputAt (.inr (.inl (c, .inr (.inl k))))).depth ≤ 1 := by
    exact hor _ fun k => hin _
  have hsign (c : RatCell σ n N) : (canonicalSignCircuit c).depth ≤ 2 := by
    refine (depth_or2_le _ _).trans ?_
    exact Nat.add_le_add_left (Nat.max_le.2 ⟨hneg _, hnum c⟩) 1
  have hcell (c : RatCell σ n N) : (cellCanonicalCircuit c).depth ≤ 3 := by
    refine (depth_and2_le _ _).trans ?_
    exact Nat.add_le_add_left (Nat.max_le.2 ⟨(hden c).trans (by omega), hsign c⟩) 1
  have hall : (allCellsCanonicalCircuit (σ := σ) (n := n) (N := N)).depth ≤ 4 := by
    exact hand _ fun k => hcell _
  have hthreshold (k : Nat) :
      (ThresholdCircuit.threshold N k fun i => inputAt (σ := σ) (n := n)
        (.inr (.inr (.inr i)))).depth ≤ 1 := by
    simp only [ThresholdCircuit.depth]
    have hz : (Finset.univ.sup fun i : Fin N =>
        (inputAt (σ := σ) (n := n) (.inr (.inr (.inr i)))).depth) ≤ 0 :=
      Finset.sup_le fun i _ => hin _
    omega
  have hquery : (uniqueQueryCircuit (σ := σ) (n := n) (N := N)).depth ≤ 3 := by
    refine (depth_and2_le _ _).trans ?_
    have hn : ((ThresholdCircuit.threshold N 2 fun i => inputAt (σ := σ) (n := n)
        (.inr (.inr (.inr i)))).neg).depth ≤ 2 := by
      change 1 + (ThresholdCircuit.threshold N 2 fun i =>
        inputAt (σ := σ) (n := n) (.inr (.inr (.inr i)))).depth ≤ 2
      have ht := hthreshold 2
      omega
    exact Nat.add_le_add_left
      (Nat.max_le.2 ⟨(hthreshold 1).trans (by omega), hn⟩) 1
  have hnonempty : (nonemptyCircuit (σ := σ) (n := n) (N := N)).depth ≤ 1 := by
    exact hor _ fun i => hin _
  have hrow : (rowOwnerCircuit (σ := σ) (n := n) (N := N)).depth ≤ 3 := by
    rw [rowOwnerCircuit]
    apply hand (d := 2) _
    intro k
    let p := (Fintype.equivFin (RowSlot σ N)).symm k
    refine (depth_or2_le _ _).trans ?_
    exact Nat.add_le_add_left (Nat.max_le.2 ⟨hneg _, (hin _).trans (by omega)⟩) 1
  have hactive : (queryActiveCircuit (σ := σ) (n := n) (N := N)).depth ≤ 2 := by
    rw [queryActiveCircuit]
    apply hor (d := 1) _
    intro i
    refine (depth_and2_le _ _).trans ?_
    exact Nat.add_le_add_left (Nat.max_le.2 ⟨hin _, hin _⟩) 1
  have hpairs (i j : Fin N) :
      (timestampDistinctPairCircuit (σ := σ) (n := n) i j).depth ≤
        rationalEqualityDepth + 2 := by
    by_cases hij : i = j
    · simp [timestampDistinctPairCircuit, hij, ThresholdCircuit.depth]
    · rw [timestampDistinctPairCircuit, if_neg hij]
      apply (hor (d := rationalEqualityDepth + 1) _ ?_).trans (by omega)
      intro k
      fin_cases k
      · exact (hneg _).trans (by omega)
      · exact (hneg _).trans (by omega)
      · change ((timestampEquality (σ := σ) (n := n) i j).neg).depth ≤
          rationalEqualityDepth + 1
        simpa only [ThresholdCircuit.depth, Nat.add_comm] using
          Nat.add_le_add_left
            (depth_timestampEquality_le (σ := σ) (n := n) i j) 1
  have hdistinct :
      (timestampsDistinctCircuit (σ := σ) (n := n) (N := N)).depth ≤
        rationalEqualityDepth + 3 := by
    apply (hand (d := rationalEqualityDepth + 2) _ fun k => hpairs
      ((Fintype.equivFin (Fin N × Fin N)).symm k).1
      ((Fintype.equivFin (Fin N × Fin N)).symm k).2).trans
    omega
  rw [validator]
  have hv := hand
    ![allCellsCanonicalCircuit (σ := σ) (n := n) (N := N),
      uniqueQueryCircuit (σ := σ) (n := n) (N := N),
      nonemptyCircuit (σ := σ) (n := n) (N := N),
      rowOwnerCircuit (σ := σ) (n := n) (N := N),
      queryActiveCircuit (σ := σ) (n := n) (N := N),
      timestampsDistinctCircuit (σ := σ) (n := n) (N := N)]
    (d := rationalEqualityDepth + 4) (by
      intro k
      fin_cases k
      · exact hall.trans (by omega)
      · exact hquery.trans (by omega)
      · exact hnonempty.trans (by omega)
      · exact hrow.trans (by omega)
      · exact hactive.trans (by omega)
      · change (timestampsDistinctCircuit (σ := σ) (n := n) (N := N)).depth ≤
          rationalEqualityDepth + 4
        exact hdistinct.trans (by omega))
  exact hv.trans (by
    unfold validatorDepth
    omega)

end

end RV.Extensions.UniformTC0.NRA
