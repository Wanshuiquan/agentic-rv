module

public import Extensions.UniformTC0.Routes.Formula.ExplicitRelationalLeaves
public import Extensions.Structured.Completion

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.ExplicitStructuredFO

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit
open ExplicitOccurrenceSlots
open ExplicitRelationalLeaves

noncomputable section

/-- Concrete activity circuit for an arithmetic slot.  Its cases mirror
`slotActive`; no finite-type enumeration is consulted. -/
def activeCircuit {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ N)) : StructuredCircuit σ n N :=
  if h : s.val < N then
    timeMaskCircuit ⟨s.val, h⟩
  else
    let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    if ha : p.2.2.2.val < σ.arity r then
      and2 (timeMaskCircuit p.2.1) (rowMaskCircuit r p.2.1 p.2.2.1)
    else .const false

@[simp] theorem eval_activeCircuit {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (s : Fin (slotCount σ N)) :
    (activeCircuit (n := n) order s).eval x.wireBits = true ↔
      slotActive order x s := by
  by_cases h : s.val < N
  · simp [activeCircuit, slotActive, h, timeMaskCircuit,
      FixedInput.wireValue]
  · let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    by_cases ha : p.2.2.2.val < σ.arity r
    · simp [activeCircuit, slotActive, h, p, r, ha, timeMaskCircuit,
        rowMaskCircuit, FixedInput.wireValue]
    · simp [activeCircuit, slotActive, h, p, r, ha, ThresholdCircuit.eval]

/-- Existing concrete real arithmetic/database leaves, with only the active
slot branch replaced by the arithmetic decoder above. -/
def leaf {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedAtom σ (ValueRef σ n N) (slotCount σ N) → StructuredCircuit σ n N
  | .arith a => finiteCompileAtom a id
  | .rel r z xs => Structured.relationLeaf rationalEquality r z xs
  | .time q => Structured.timeLeaf rationalEquality q
  | .data q => ExplicitRelationalLeaves.dataLeaf order rationalEquality q
  | .active i => activeCircuit order i

/-- Exact semantics of every concrete explicit-slot leaf. -/
theorem eval_leaf {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (x : FixedInput σ n N) (hx : x.Valid)
    (a : IndexedAtom σ (ValueRef σ n N) (slotCount σ N)) :
    (leaf order a).eval x.wireBits = true ↔
      IndexedAtom.Holds (x.toEvent hx) x.refValue (slotActive order x) a := by
  cases a with
  | arith a =>
      simpa [leaf, IndexedAtom.Holds] using
        (finiteCompileAtom_correct a id x hx)
  | rel r z xs =>
      simpa [leaf, IndexedAtom.Holds] using
        (Structured.eval_relationLeaf rationalEquality rationalEquality_spec x hx r z xs)
  | time q =>
      simpa [leaf, IndexedAtom.Holds] using
        (Structured.eval_timeLeaf rationalEquality rationalEquality_spec x hx q)
  | data q =>
      simpa [leaf, IndexedAtom.Holds] using
        (ExplicitRelationalLeaves.eval_dataLeaf order rationalEquality rationalEquality_spec x hx q)
  | active i =>
      simpa [leaf, IndexedAtom.Holds] using eval_activeCircuit order x i

/-- Fully concrete threshold source for one real active-domain formula. -/
def sourceTree {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) :
    StructuredCircuit σ n N :=
  RealSourceDescriptor.realize (leaf order)
    (RealSourceDescriptor.describe (slotRef (n := n) order) ψ
      (environmentRef (σ := σ) (N := N)))

/-- The concrete explicit source has exact real FO semantics. -/
theorem eval_sourceTree_iff_sat {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ)
    (x : FixedInput σ n N) (hx : x.Valid) :
    (sourceTree order ψ).eval x.wireBits = true ↔
      FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) ψ := by
  exact eval_descriptor_iff_sat order (leaf order) x hx x.wireBits
    (eval_leaf order x hx) ψ hψ


 theorem depth_activeCircuit_le {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ N)) :
    (activeCircuit (n := n) order s).depth ≤ 1 := by
  by_cases h : s.val < N
  · simp [activeCircuit, h, timeMaskCircuit, inputWire,
      ThresholdCircuit.depth]
  · let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    by_cases ha : p.2.2.2.val < σ.arity r
    · simp only [activeCircuit, h, ↓reduceDIte, p, r, ha]
      exact (depth_and2_le _ _).trans (by rfl)
    · simp [activeCircuit, h, p, r, ha, ThresholdCircuit.depth]

theorem size_activeCircuit_le {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : Fin (slotCount σ N)) :
    (activeCircuit (n := n) order s).size ≤ 3 := by
  by_cases h : s.val < N
  · simp [activeCircuit, h, timeMaskCircuit, inputWire,
      ThresholdCircuit.size]
  · let p := unrankData s (Nat.le_of_not_gt h)
    let r := order p.1
    by_cases ha : p.2.2.2.val < σ.arity r
    · simp [activeCircuit, h, p, r, ha, timeMaskCircuit, rowMaskCircuit,
        inputWire, ThresholdCircuit.size]
    · simp [activeCircuit, h, p, r, ha, ThresholdCircuit.size]

/-- Formula-fixed common leaf depth. -/
def leafDepth {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) : Nat :=
  max (skeletonDepth (arithmeticSkeletons ψ)) (rationalEqualityDepth + 6)

/-- Every occurring explicit leaf has formula-fixed depth. -/
theorem depth_leaf_le_of_occurs {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (a : IndexedAtom σ (ValueRef σ n N) (slotCount σ N))
    (ha : AtomOccurs a (FiniteExpansion.expand (slotRef (n := n) order) ψ
      (environmentRef (σ := σ) (N := N)))) :
    (leaf order a).depth ≤ leafDepth ψ := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expand_skeleton_mem
        (slotRef (n := n) order) hψ
        (environmentRef (σ := σ) (N := N)) ha
      change (finiteCompileAtom a id).depth ≤ _
      exact (depth_finiteCompileAtom_le a id).trans
        ((skeletonDepth_le_of_mem hm).trans (Nat.le_max_left _ _))
  | rel r z xs =>
      change (Structured.relationLeaf rationalEquality r z xs).depth ≤ _
      exact (Structured.depth_relationLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le r z xs).trans (Nat.le_max_right _ _)
  | time q =>
      change (Structured.timeLeaf rationalEquality q).depth ≤ _
      exact (Structured.depth_timeLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le q).trans
          ((by omega : rationalEqualityDepth + 2 ≤ rationalEqualityDepth + 6).trans
            (Nat.le_max_right _ _))
  | data q =>
      change (ExplicitRelationalLeaves.dataLeaf order rationalEquality q).depth ≤ _
      exact (ExplicitRelationalLeaves.depth_dataLeaf_le order rationalEquality rationalEqualityDepth
        depth_rationalEquality_le q).trans
          ((by omega : rationalEqualityDepth + 3 ≤ rationalEqualityDepth + 6).trans
            (Nat.le_max_right _ _))
  | active i =>
      change (activeCircuit order i).depth ≤ _
      exact (depth_activeCircuit_le order i).trans
        ((by omega : 1 ≤ rationalEqualityDepth + 6).trans (Nat.le_max_right _ _))

/-- The concrete source depth is fixed by formula syntax and its leaf depth. -/
theorem depth_sourceTree_le {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (sourceTree (N := N) order ψ).depth ≤
      FiniteExpansion.expansionDepth ψ + leafDepth ψ := by
  rw [sourceTree, RealSourceDescriptor.realize_describe]
  exact (depth_compile_le_of_occurs (leaf order) _ (leafDepth ψ)
    (depth_leaf_le_of_occurs order hψ)).trans
      (Nat.add_le_add_right
        (FiniteExpansion.logicalDepth_expand_le
          (slotRef (n := n) order) hψ
          (environmentRef (σ := σ) (N := N))) (leafDepth ψ))


/-- Database budget with the explicit padded data-slot layout. -/
def databaseLeafSizeBudget (σ : Vocabulary) (N : Nat) : Nat :=
  3 + Structured.timeLeafSizeBudget N +
    ExplicitRelationalLeaves.dataLeafSizeBudget σ N +
    ∑ r : σ.Rel, Structured.relationLeafSizeBudget σ r N

theorem databaseLeafSizeBudget_poly (σ : Vocabulary) :
    Arithmetic.PolyBound (databaseLeafSizeBudget σ) := by
  unfold databaseLeafSizeBudget
  exact Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 3)
        Structured.timeLeafSizeBudget_poly)
      (ExplicitRelationalLeaves.dataLeafSizeBudget_poly σ))
    (Arithmetic.PolyBound.fintypeSum (Structured.relationLeafSizeBudget σ)
      (Structured.relationLeafSizeBudget_poly σ))

/-- Formula-fixed leaf budget using explicit arithmetic slots. -/
noncomputable def leafSizeBudget {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) : Nat :=
  skeletonSize (arithmeticSkeletons ψ) N + databaseLeafSizeBudget σ N

theorem leafSizeBudget_poly {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) :
    Arithmetic.PolyBound (leafSizeBudget ψ) := by
  exact Arithmetic.PolyBound.add (skeletonSize_poly (arithmeticSkeletons ψ))
    (databaseLeafSizeBudget_poly σ)

/-- Every occurring explicit leaf is bounded by the formula-fixed
polynomial budget. -/
theorem size_leaf_le_of_occurs {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (a : IndexedAtom σ (ValueRef σ n N) (slotCount σ N))
    (ha : AtomOccurs a (FiniteExpansion.expand (slotRef (n := n) order) ψ
      (environmentRef (σ := σ) (N := N)))) :
    (leaf order a).size ≤ leafSizeBudget ψ N := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expand_skeleton_mem
        (slotRef (n := n) order) hψ
        (environmentRef (σ := σ) (N := N)) ha
      change (finiteCompileAtom a id).size ≤ _
      calc
        (finiteCompileAtom a id).size ≤
            (atomFamily (atomSkeleton a)).sizeBound N * (4 + 6*N) :=
          size_finiteCompileAtom_le a id
        _ ≤ skeletonSize (arithmeticSkeletons ψ) N :=
          skeletonSize_le_of_mem hm N
        _ ≤ leafSizeBudget ψ N := by
          unfold leafSizeBudget
          omega
  | rel r z xs =>
      have hs : (Structured.relationLeaf rationalEquality r z xs).size ≤
          Structured.relationLeafSizeBudget σ r N := by
        simpa only [Structured.relationLeafSizeBudget] using
          (Structured.size_relationLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le r z xs)
      calc
        (leaf order (.rel r z xs)).size ≤ Structured.relationLeafSizeBudget σ r N := hs
        _ ≤ ∑ j : σ.Rel, Structured.relationLeafSizeBudget σ j N :=
          Arithmetic.PolyBound.le_fintypeSum (Structured.relationLeafSizeBudget σ) r N
        _ ≤ leafSizeBudget ψ N := by
          unfold leafSizeBudget databaseLeafSizeBudget
          omega
  | time q =>
      change (Structured.timeLeaf rationalEquality q).size ≤ _
      have hs : (Structured.timeLeaf rationalEquality q).size ≤ Structured.timeLeafSizeBudget N := by
        simpa only [Structured.timeLeafSizeBudget] using
          (Structured.size_timeLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le q)
      exact hs.trans (by
        unfold leafSizeBudget databaseLeafSizeBudget
        omega)
  | data q =>
      change (ExplicitRelationalLeaves.dataLeaf order rationalEquality q).size ≤ _
      have hs : (ExplicitRelationalLeaves.dataLeaf order rationalEquality q).size ≤
          ExplicitRelationalLeaves.dataLeafSizeBudget σ N := by
        simpa only [ExplicitRelationalLeaves.dataLeafSizeBudget] using
          (ExplicitRelationalLeaves.size_dataLeaf_le order rationalEquality
            (rationalEqualitySize N) size_rationalEquality_le q)
      exact hs.trans (by
        unfold leafSizeBudget databaseLeafSizeBudget
        omega)
  | active i =>
      change (activeCircuit order i).size ≤ _
      exact (size_activeCircuit_le order i).trans (by
        unfold leafSizeBudget databaseLeafSizeBudget
        omega)

/-- Explicit polynomial source-size bound; its exponent depends only on the
fixed formula. -/
theorem size_sourceTree_le {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (sourceTree (N := N) order ψ).size ≤
      (slotCount σ N + 4) ^ (FiniteExpansion.expansionDepth ψ + 1) *
        leafSizeBudget ψ N := by
  rw [sourceTree, RealSourceDescriptor.realize_describe]
  let B := leafSizeBudget ψ N
  have hB : 1 ≤ B := by
    dsimp [B]
    unfold leafSizeBudget databaseLeafSizeBudget
    omega
  calc
    (FiniteDomainFormula.compile (leaf order)
      (FiniteExpansion.expand (slotRef (n := n) order) ψ
        (environmentRef (σ := σ) (N := N)))).size ≤
        FiniteDomainFormula.sizeBudget
          (FiniteExpansion.expand (slotRef (n := n) order) ψ
            (environmentRef (σ := σ) (N := N))) * B :=
      size_compile_le_of_occurs _ _ B hB (size_leaf_le_of_occurs order hψ)
    _ ≤ (slotCount σ N + 4) ^ (FiniteExpansion.expansionDepth ψ + 1) * B :=
      Nat.mul_le_mul_right B (FiniteExpansion.sizeBudget_expand_le
        (slotRef (n := n) order) hψ
        (environmentRef (σ := σ) (N := N)))


private theorem poly_pow_fixed {f : Nat → Nat}
    (hf : Arithmetic.PolyBound f) (d : Nat) :
    Arithmetic.PolyBound (fun N => (f N) ^ d) := by
  induction d with
  | zero => simpa using Arithmetic.PolyBound.const 1
  | succ d ih =>
      simpa [pow_succ] using Arithmetic.PolyBound.mul ih hf

/-- Formula-fixed polynomial bound used by `size_sourceTree_le`. -/
def sourceSizeBudget {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) : Nat :=
  (slotCount σ N + 4) ^ (FiniteExpansion.expansionDepth ψ + 1) *
    leafSizeBudget ψ N

theorem sourceSizeBudget_poly {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) :
    Arithmetic.PolyBound (sourceSizeBudget ψ) := by
  unfold sourceSizeBudget
  exact Arithmetic.PolyBound.mul
    (poly_pow_fixed
      (Arithmetic.PolyBound.add (slotCount_poly σ)
        (Arithmetic.PolyBound.const 4))
      (FiniteExpansion.expansionDepth ψ + 1))
    (leafSizeBudget_poly ψ)

 theorem size_sourceTree_le_budget {σ : Vocabulary} {n N : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (sourceTree (N := N) order ψ).size ≤ sourceSizeBudget ψ N :=
  size_sourceTree_le order ψ hψ

end
end RV.Extensions.UniformTC0.Routes.Formula.ExplicitStructuredFO
