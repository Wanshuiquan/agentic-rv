module

public import Extensions.UniformTC0.LIA.FormulaCircuit.Leaves
public import Extensions.UniformTC0.LIA.FOCircuit
public import Extensions.UniformTC0.LIA.Skeletons

@[expose] public section

/-!
# Fixed-formula integer leaf families

This module combines syntax-dependent arithmetic budgets with the uniform
database-leaf budgets and packages the concrete integer dispatcher as the
`FOLeafFamily` consumed by finite active-domain expansion.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions Structured ThresholdCircuit

noncomputable section

variable {σ : Vocabulary} {n N : Nat}

/-- Database leaves of the integer dispatcher have the same fixed depth bound
as their structured rational counterparts. -/
theorem depth_integerLeaf_database
    (a : IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N))
    (ha : match a with | .arith _ => False | _ => True) :
    (integerLeaf a).depth ≤ rationalEqualityDepth + 6 := by
  cases a with
  | arith a => contradiction
  | rel r z xs =>
      exact depth_relationLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le r (.inl z) (fun k => .inl (xs k))
  | time q =>
      exact (depth_timeLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le (.inl q)).trans (by omega)
  | data q =>
      exact (depth_dataLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le (.inl q)).trans (by omega)
  | active i =>
      exact (depth_occurrenceActiveCircuit_le i).trans (by omega)

/-- Every nonarithmetic integer leaf is bounded by the single database-leaf
polynomial already used by structured completion. -/
theorem size_integerLeaf_database
    (a : IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N))
    (ha : match a with | .arith _ => False | _ => True) :
    (integerLeaf a).size ≤ databaseLeafSizeBudget σ N := by
  cases a with
  | arith a => contradiction
  | rel r z xs =>
      have hs :
          (relationLeaf rationalEquality r (.inl z)
            (fun k => .inl (xs k))).size ≤ relationLeafSizeBudget σ r N := by
        simpa only [relationLeafSizeBudget] using
          (size_relationLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le r (.inl z) (fun k => .inl (xs k)))
      have hsum := Structured.Arithmetic.PolyBound.le_fintypeSum
        (relationLeafSizeBudget σ) r N
      calc
        (integerLeaf (.rel r z xs)).size =
            (relationLeaf rationalEquality r (.inl z)
              (fun k => .inl (xs k))).size := rfl
        _ ≤ relationLeafSizeBudget σ r N := hs
        _ ≤ ∑ j : σ.Rel, relationLeafSizeBudget σ j N := hsum
        _ ≤ databaseLeafSizeBudget σ N := by
          unfold databaseLeafSizeBudget
          omega
  | time q =>
      have hs : (timeLeaf rationalEquality (.inl q)).size ≤
          timeLeafSizeBudget N := by
        simpa only [timeLeafSizeBudget] using
          (size_timeLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le (.inl q))
      exact hs.trans (by
        unfold databaseLeafSizeBudget
        omega)
  | data q =>
      have hs : (dataLeaf rationalEquality (.inl q)).size ≤
          dataLeafSizeBudget σ N := by
        simpa only [dataLeafSizeBudget] using
          (size_dataLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le (.inl q))
      exact hs.trans (by
        unfold databaseLeafSizeBudget
        omega)
  | active i =>
      exact (size_occurrenceActiveCircuit_le (σ := σ) (n := n) i).trans (by
        unfold databaseLeafSizeBudget
        omega)

def integerSkeletonDepth : List (Atom (Fin 1)) → Nat
  | [] => 1
  | a :: as => max (finiteCellAtomDepthBound a) (integerSkeletonDepth as)

theorem integerSkeletonDepth_le_of_mem {a : Atom (Fin 1)} {as}
    (ha : a ∈ as) : finiteCellAtomDepthBound a ≤ integerSkeletonDepth as := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Nat.le_max_left _ _
      · exact (ih ha).trans (Nat.le_max_right _ _)

noncomputable def integerSkeletonSize : List (Atom (Fin 1)) → Nat → Nat
  | [], _ => 1
  | a :: as, b => finiteCellAtomSizeBound a b + integerSkeletonSize as b

theorem integerSkeletonSize_poly (as : List (Atom (Fin 1))) :
    Structured.Arithmetic.PolyBound (integerSkeletonSize as) := by
  induction as with
  | nil =>
      simpa [integerSkeletonSize] using
        Structured.Arithmetic.PolyBound.const 1
  | cons a as ih =>
      simpa only [integerSkeletonSize] using
        Structured.Arithmetic.PolyBound.add
          (finiteCellAtomSizeBound_poly a) ih

theorem integerSkeletonSize_le_of_mem {a : Atom (Fin 1)} {as}
    (ha : a ∈ as) (b : Nat) :
    finiteCellAtomSizeBound a b ≤ integerSkeletonSize as b := by
  induction as with
  | nil => simp at ha
  | cons c cs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [integerSkeletonSize]
      · exact (ih ha).trans (by
          simp only [integerSkeletonSize]
          omega)

noncomputable def integerLeafSizeBudget (psi : EmbeddedFormula σ (Fin n))
    (b : Nat) : Nat :=
  integerSkeletonSize (arithmeticSkeletons psi) b +
    databaseLeafSizeBudget σ b

theorem integerLeafSizeBudget_poly (psi : EmbeddedFormula σ (Fin n)) :
    Structured.Arithmetic.PolyBound (integerLeafSizeBudget psi) := by
  exact Structured.Arithmetic.PolyBound.add
    (integerSkeletonSize_poly (arithmeticSkeletons psi))
    (databaseLeafSizeBudget_poly σ)

theorem depth_integerLeaf_le {psi : EmbeddedFormula σ (Fin n)}
    (hpsi : psi.OnlyAdom)
    (a : IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N))
    (ha : RV.Extensions.Structured.AtomOccurs a (expandedFO psi N)) :
    (integerLeaf a).depth ≤
      max (integerSkeletonDepth (arithmeticSkeletons psi))
        (rationalEqualityDepth + 6) := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expandedFO_skeleton_mem hpsi ha
      have hrename :
          finiteCellAtomDepthBound a =
            finiteCellAtomDepthBound (eraseArithmeticVariables a) := by
        symm
        exact finiteCellAtomDepthBound_rename (fun _ => (0 : Fin 1)) a
      change (cellAtomCircuitOfFintype a id).depth ≤ _
      exact (depth_cellAtomCircuitOfFintype_le a id).trans
        ((hrename.le.trans (integerSkeletonDepth_le_of_mem hm)).trans
          (Nat.le_max_left _ _))
  | rel r z xs =>
      exact (depth_integerLeaf_database (.rel r z xs) (by trivial)).trans
        (Nat.le_max_right _ _)
  | time q =>
      exact (depth_integerLeaf_database (.time q) (by trivial)).trans
        (Nat.le_max_right _ _)
  | data q =>
      exact (depth_integerLeaf_database (.data q) (by trivial)).trans
        (Nat.le_max_right _ _)
  | active i =>
      exact (depth_integerLeaf_database (.active i) (by trivial)).trans
        (Nat.le_max_right _ _)

theorem size_integerLeaf_le {psi : EmbeddedFormula σ (Fin n)}
    (hpsi : psi.OnlyAdom)
    (a : IndexedAtom σ (RatCell σ n N) (occurrenceCapacity σ N))
    (ha : RV.Extensions.Structured.AtomOccurs a (expandedFO psi N)) :
    (integerLeaf a).size ≤ integerLeafSizeBudget psi N := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expandedFO_skeleton_mem hpsi ha
      have hrename :
          finiteCellAtomSizeBound a =
            finiteCellAtomSizeBound (eraseArithmeticVariables a) := by
        symm
        exact finiteCellAtomSizeBound_rename (fun _ => (0 : Fin 1)) a
      change (cellAtomCircuitOfFintype a id).size ≤ _
      calc
        (cellAtomCircuitOfFintype a id).size ≤ finiteCellAtomSizeBound a N :=
          size_cellAtomCircuitOfFintype_le a id
        _ = finiteCellAtomSizeBound (eraseArithmeticVariables a) N :=
          congrFun hrename N
        _ ≤ integerSkeletonSize (arithmeticSkeletons psi) N :=
          integerSkeletonSize_le_of_mem hm N
        _ ≤ integerLeafSizeBudget psi N := by
          unfold integerLeafSizeBudget
          omega
  | rel r z xs =>
      exact (size_integerLeaf_database (.rel r z xs) (by trivial)).trans (by
        unfold integerLeafSizeBudget
        omega)
  | time q =>
      exact (size_integerLeaf_database (.time q) (by trivial)).trans (by
        unfold integerLeafSizeBudget
        omega)
  | data q =>
      exact (size_integerLeaf_database (.data q) (by trivial)).trans (by
        unfold integerLeafSizeBudget
        omega)
  | active i =>
      exact (size_integerLeaf_database (.active i) (by trivial)).trans (by
        unfold integerLeafSizeBudget
        omega)

noncomputable def concreteIntegerFOLeafFamily
    (psi : EmbeddedFormula σ (Fin n)) (hpsi : psi.OnlyAdom) :
    FOLeafFamily psi := by
  let hp := integerLeafSizeBudget_poly psi
  let c := Classical.choose hp
  let hp' := Classical.choose_spec hp
  let k := Classical.choose hp'
  have hc := Classical.choose_spec hp'
  refine
    { leaf := fun _ => integerLeaf
      depthBound := max (integerSkeletonDepth (arithmeticSkeletons psi))
        (rationalEqualityDepth + 6)
      sizeExponent := k
      sizeCoefficient := c + 1
      sizeCoefficient_pos := by omega
      depth_le := ?_
      size_le := ?_
      correct := ?_ }
  · intro N a ha
    exact depth_integerLeaf_le hpsi a ha
  · intro N a ha
    let W := Fintype.card (Wire σ n N)
    have hNW : N ≤ W := Structured.capacity_le_wireCard σ n N
    have hp : (N + 1) ^ k ≤ (W + 1) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    calc
      (integerLeaf a).size ≤ integerLeafSizeBudget psi N :=
        size_integerLeaf_le hpsi a ha
      _ ≤ c * (N + 1) ^ k := hc N
      _ ≤ c * (W + 1) ^ k := Nat.mul_le_mul_left c hp
      _ ≤ (c + 1) * (W + 1) ^ k := by
        exact Nat.mul_le_mul_right ((W + 1) ^ k) (by omega)
  · intro N x hx a _ha
    change (integerLeaf a).eval x.wireBits = true ↔
      IndexedAtom.Holds (IntegerInput.toIntDatabase x) (cellInt x)
        (occurrenceSlotActive x) a
    exact eval_integerLeaf x hx a

end
end RV.Extensions.UniformTC0.LIA
