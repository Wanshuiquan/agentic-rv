module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitIndexed
public import Extensions.UniformTC0.NRA.Bounds

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit

open Structured ThresholdCircuit Layout
open RV.Extensions

noncomputable section
variable {σ : Vocabulary} {n k : Nat}

/-- Fixed depth bound for the explicit normalized validator tree. -/
def depthBound : Nat := Nat.max 9 (Structured.rationalEqualityDepth + 4) + 1

theorem depth_refBit_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (capacity k)) (b : RatWire (capacity k)) :
    (refBit order r b).depth ≤ 2 := by
  cases r with
  | inl c => simp [refBit, inputWire, ThresholdCircuit.depth]
  | inr u =>
      rw [refBit, depth_orMany]
      have h0 (w : Wire σ n (capacity k)) : (inputWire order w).depth ≤ 0 := by
        simp [inputWire, ThresholdCircuit.depth]
      exact Nat.add_le_add_left (Finset.sup_le fun i _ =>
        (depth_and2_le _ _).trans
          (Nat.add_le_add_left (Nat.max_le.2 ⟨h0 _, h0 _⟩) 1)) 1


theorem depth_componentBit_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (r : ValueRef σ n (capacity k)) (c : NumericComponent)
    (b : Fin (capacity k)) :
    (componentBit order r c b).depth ≤ 4 := by
  have hs := depth_refBit_le order r (.inl ())
  have hn := depth_refBit_le order r (.inr (.inl b))
  have hd := depth_refBit_le order r (.inr (.inr b))
  cases c with
  | positive =>
      unfold componentBit
      refine (depth_and2_le _ _).trans ?_
      simp only [ThresholdCircuit.depth]
      omega
  | negative =>
      unfold componentBit
      exact (depth_and2_le _ _).trans (by omega)
  | denominator =>
      unfold componentBit
      exact hd.trans (by omega)

theorem depth_numericFeed_le {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ρ : Fin m → ValueRef σ n (capacity k))
    (i : Fin ((m*3) * capacity k)) :
    (numericFeed order ρ i).depth ≤ 4 := by
  simp only [numericFeed]
  exact depth_componentBit_le _ _ _ _

theorem depth_compileAtom_le {m : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (a : ArithAtom (Fin m)) (ρ : Fin m → ValueRef σ n (capacity k)) :
    (compileAtom order a ρ).depth ≤ (atomFamily a).depthBound + 4 := by
  exact (depth_subst_le _ _ 4 (depth_numericFeed_le order ρ)).trans
    (Nat.add_le_add_right ((atomFamily a).depth_le (capacity k)) 4)

theorem depth_timestampEquality_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) :
    (timestampEquality (n := n) (k := k) order i j).depth ≤
      Structured.rationalEqualityDepth := by
  exact depth_compileAtom_le order Structured.equalityAtom
    ![Sum.inl (.inl i), Sum.inl (.inl j)]

theorem depth_validator_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    (validator (n := n) (k := k) order).depth ≤ depthBound := by
  have hor {m d : Nat} (child : Fin m → ThresholdCircuit (width σ n k))
      (hchild : ∀ i, (child i).depth ≤ d) :
      (orMany child).depth ≤ 1 + d := by
    rw [depth_orMany]
    exact Nat.add_le_add_left (Finset.sup_le fun i _ => hchild i) 1
  have hand {m d : Nat} (child : Fin m → ThresholdCircuit (width σ n k))
      (hchild : ∀ i, (child i).depth ≤ d) :
      (andMany child).depth ≤ 1 + d := by
    rw [depth_andMany]
    exact Nat.add_le_add_left (Finset.sup_le fun i _ => hchild i) 1
  have hin (w : Wire σ n (capacity k)) : (inputWire order w).depth ≤ 0 := by
    simp [inputWire, ThresholdCircuit.depth]
  have hneg (w : Wire σ n (capacity k)) : ((inputWire order w).neg).depth ≤ 1 := by
    simp [inputWire, ThresholdCircuit.depth]
  have hcell (c : RatCell σ n (capacity k)) :
      (cellCanonical (n := n) (k := k) order c).depth ≤ 3 := by
    unfold cellCanonical
    refine (depth_and2_le _ _).trans ?_
    have hd : (orMany fun b : Fin (capacity k) =>
        inputWire order (.inr (.inl (c, .inr (.inr b))))).depth ≤ 1 :=
      hor _ (fun _ => hin _)
    have hn : (orMany fun b : Fin (capacity k) =>
        inputWire order (.inr (.inl (c, .inr (.inl b))))).depth ≤ 1 :=
      hor _ (fun _ => hin _)
    have hsign : ((inputWire order (.inr (.inl (c, .inl ())))).neg).depth ≤ 1 :=
      hneg _
    have hs : (or2 (.neg (inputWire order (.inr (.inl (c, .inl ())))))
        (orMany fun b : Fin (capacity k) =>
          inputWire order (.inr (.inl (c, .inr (.inl b)))))).depth ≤ 2 := by
      exact (depth_or2_le _ _).trans
        (Nat.add_le_add_left (Nat.max_le.2 ⟨hsign, hn⟩) 1)
    exact Nat.add_le_add_left (Nat.max_le.2 ⟨hd.trans (by omega), hs⟩) 1
  have hall : (allCellsCanonical (n := n) (k := k) order).depth ≤ 9 := by
    unfold allCellsCanonical ValidatorExplicitLoops.allCells
    refine (depth_and2_le _ _).trans ?_
    have ht : (andMany fun i : Fin (capacity k) =>
        cellCanonical (n := n) (k := k) order (.inl i)).depth ≤ 4 := hand _ (fun _ => hcell _)
    have hrow : (andMany fun ri : Fin (Fintype.card σ.Rel) =>
        andMany fun i : Fin (capacity k) =>
          andMany fun j : Fin (capacity k) =>
            andMany fun a : Fin (argumentSlots σ) =>
              if ha : a.val < σ.arity (order ri) then
                cellCanonical (n := n) (k := k) order (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
              else .const true).depth ≤ 7 := by
      apply hand (d := 6) _
      intro ri
      apply hand (d := 5) _
      intro i
      apply hand (d := 4) _
      intro j
      apply hand (d := 3) _
      intro a
      split
      · exact hcell _
      · simp [ThresholdCircuit.depth]
    have hv : (andMany fun v : Fin n =>
        cellCanonical (n := n) (k := k) order (.inr (.inr v))).depth ≤ 4 :=
      hand _ (fun _ => hcell _)
    have hi : (and2
        (andMany fun ri : Fin (Fintype.card σ.Rel) =>
          andMany fun i : Fin (capacity k) =>
            andMany fun j : Fin (capacity k) =>
              andMany fun a : Fin (argumentSlots σ) =>
                if ha : a.val < σ.arity (order ri) then
                  cellCanonical (n := n) (k := k) order
                    (.inr (.inl ⟨order ri, i, j, ⟨a.val, ha⟩⟩))
                else .const true)
        (andMany fun v : Fin n =>
          cellCanonical (n := n) (k := k) order (.inr (.inr v)))).depth ≤ 8 :=
      (depth_and2_le _ _).trans
        (Nat.add_le_add_left (Nat.max_le.2 ⟨hrow, hv.trans (by omega)⟩) 1)
    exact Nat.add_le_add_left (Nat.max_le.2 ⟨ht.trans (by omega), hi⟩) 1
  have hquery : (uniqueQuery (n := n) (k := k) order).depth ≤ 3 := by
    unfold uniqueQuery
    refine (depth_and2_le _ _).trans ?_
    simp only [ThresholdCircuit.depth]
    have hsup : (Finset.univ.sup fun i : Fin (capacity k) =>
        (inputWire order (.inr (.inr (.inr i)))).depth) ≤ 0 :=
      Finset.sup_le fun i _ => hin _
    omega
  have hnonempty : (nonempty (n := n) (k := k) order).depth ≤ 1 := by
    exact hor _ (fun _ => hin _)
  have hrow : (rowOwner (n := n) (k := k) order).depth ≤ 5 := by
    unfold rowOwner ValidatorExplicitLoops.rowOwners
    apply hand (d := 4) _
    intro ri
    apply hand (d := 3) _
    intro i
    apply hand (d := 2) _
    intro j
    unfold rowOwnerAt
    exact (depth_or2_le _ _).trans
      (Nat.add_le_add_left (Nat.max_le.2 ⟨hneg _, (hin _).trans (by omega)⟩) 1)
  have hactive : (queryActive (n := n) (k := k) order).depth ≤ 2 := by
    unfold queryActive
    apply hor (d := 1) _
    intro i
    exact (depth_and2_le _ _).trans
      (Nat.add_le_add_left (Nat.max_le.2 ⟨hin _, hin _⟩) 1)
  have hpairs (i j : Fin (capacity k)) :
      (timestampDistinctAt (n := n) (k := k) order i j).depth ≤ Structured.rationalEqualityDepth + 2 := by
    by_cases hij : i = j
    · simp [timestampDistinctAt, hij, ThresholdCircuit.depth]
    · rw [timestampDistinctAt, if_neg hij]
      apply (hor (d := Structured.rationalEqualityDepth + 1) _ ?_).trans (by omega)
      intro q
      fin_cases q
      · exact (hneg _).trans (by omega)
      · exact (hneg _).trans (by omega)
      · change ((timestampEquality (n := n) (k := k) order i j).neg).depth ≤
          Structured.rationalEqualityDepth + 1
        simpa only [ThresholdCircuit.depth, Nat.add_comm] using
          Nat.add_le_add_left (depth_timestampEquality_le order i j) 1
  have hdistinct : (timestampsDistinct (n := n) (k := k) order).depth ≤
      Structured.rationalEqualityDepth + 4 := by
    unfold timestampsDistinct ValidatorExplicitLoops.timestampPairs
    apply hand (d := Structured.rationalEqualityDepth + 3) _
    intro i
    apply hand (d := Structured.rationalEqualityDepth + 2) _
    intro j
    exact hpairs i j
  unfold validator
  apply (hand (d := Nat.max 9 (Structured.rationalEqualityDepth + 4)) _ ?_).trans
  · unfold depthBound
    omega
  · intro slot
    fin_cases slot
    · exact hall.trans (Nat.le_max_left _ _)
    · exact hquery.trans ((by omega : 3 ≤ 9).trans (Nat.le_max_left _ _))
    · exact hnonempty.trans ((by omega : 1 ≤ 9).trans (Nat.le_max_left _ _))
    · exact hrow.trans ((by omega : 5 ≤ 9).trans (Nat.le_max_left _ _))
    · exact hactive.trans ((by omega : 2 ≤ 9).trans (Nat.le_max_left _ _))
    · exact hdistinct.trans (Nat.le_max_right _ _)

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorExplicit
