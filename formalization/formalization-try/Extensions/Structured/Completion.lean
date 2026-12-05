module

public import Extensions.Structured.FOCircuit
public import Extensions.Structured.AtomBudgets
public import Extensions.Structured.FiniteBudgets
public import Extensions.Structured.RationalEquality
public import Extensions.Structured.Skeletons
public import Extensions.Structured.TemporalCompilation

@[expose] public section

/-!
# Final structured composition

The remaining concrete obligation is precisely construction of an
`FOLeafFamily` for each fixed active-domain formula.  Once supplied, the
checked finite expansion and temporal compiler give the manuscript's
nonuniform, well-formed-input data-complexity statement.
-/

namespace RV.Extensions.Structured

open Arithmetic ThresholdCircuit

noncomputable section

/-- The concrete circuit for every kind of indexed leaf. -/
noncomputable def structuredLeaf {σ : Vocabulary} {n N : Nat} :
    IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N) →
      StructuredCircuit σ n N
  | .arith a => finiteCompileAtom a id
  | .rel r z xs => relationLeaf rationalEquality r z xs
  | .time q => timeLeaf rationalEquality q
  | .data q => dataLeaf rationalEquality q
  | .active i => occurrenceActiveCircuit i

theorem rationalEquality_spec {σ : Vocabulary} {n N : Nat} :
    RationalEqualitySpec
      (rationalEquality : ValueRef σ n N → ValueRef σ n N →
        StructuredCircuit σ n N) := by
  intro x h a b
  exact rationalEquality_correct a b x h

/-- Exact semantics of the combined arithmetic/database leaf dispatcher. -/
theorem eval_structuredLeaf {σ : Vocabulary} {n N : Nat}
    (x : FixedInput σ n N) (h : x.Valid)
    (a : IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N)) :
    (structuredLeaf a).eval x.wireBits = true ↔
      IndexedAtom.Holds (x.toEvent h) x.refValue
        (occurrenceSlotActive x) a := by
  cases a with
  | arith a =>
      simpa [structuredLeaf, IndexedAtom.Holds] using
        (finiteCompileAtom_correct a id x h)
  | rel r z xs =>
      simpa [structuredLeaf, IndexedAtom.Holds] using
        (eval_relationLeaf rationalEquality rationalEquality_spec x h r z xs)
  | time q =>
      simpa [structuredLeaf, IndexedAtom.Holds] using
        (eval_timeLeaf rationalEquality rationalEquality_spec x h q)
  | data q =>
      simpa [structuredLeaf, IndexedAtom.Holds] using
        (eval_dataLeaf rationalEquality rationalEquality_spec x h q)
  | active i =>
      simpa [structuredLeaf, IndexedAtom.Holds] using
        (eval_occurrenceActiveCircuit (x := x) i)

/-- Common depth budget for a finite list of source arithmetic skeletons. -/
def skeletonDepth : List (ArithAtom (Fin 1)) → Nat
  | [] => 1
  | a :: as => max ((atomFamily a).depthBound + 4) (skeletonDepth as)

theorem skeletonDepth_le_of_mem {a : ArithAtom (Fin 1)} {as}
    (ha : a ∈ as) : (atomFamily a).depthBound + 4 ≤ skeletonDepth as := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Nat.le_max_left _ _
      · exact (ih ha).trans (Nat.le_max_right _ _)

/-- Pointwise sum of the concrete arithmetic-leaf size budgets. -/
noncomputable def skeletonSize : List (ArithAtom (Fin 1)) → Nat → Nat
  | [], _ => 1
  | a :: as, N =>
      (atomFamily a).sizeBound N * (4 + 6*N) + skeletonSize as N

theorem skeletonSize_poly (as : List (ArithAtom (Fin 1))) :
    PolyBound (skeletonSize as) := by
  induction as with
  | nil =>
      simpa [skeletonSize] using PolyBound.const 1
  | cons a as ih =>
      simpa only [skeletonSize] using
        PolyBound.add (compileAtom_size_poly a) ih

theorem skeletonSize_le_of_mem {a : ArithAtom (Fin 1)} {as}
    (ha : a ∈ as) (N : Nat) :
    (atomFamily a).sizeBound N * (4 + 6*N) ≤ skeletonSize as N := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [skeletonSize]
      · have h := ih ha
        simp only [skeletonSize]
        omega

/-- Database-leaf budgets using the concrete rational equality circuit. -/
def timeLeafSizeBudget (N : Nat) : Nat :=
  1 + N * (rationalEqualitySize N + 2)

def dataLeafSizeBudget (σ : Vocabulary) (N : Nat) : Nat :=
  1 + occurrenceCapacity σ N * (rationalEqualitySize N + 4)

def relationLeafSizeBudget (σ : Vocabulary) (r : σ.Rel) (N : Nat) : Nat :=
  1 + N * (4 + rationalEqualitySize N +
    N * (3 + σ.arity r * rationalEqualitySize N))

def databaseLeafSizeBudget (σ : Vocabulary) (N : Nat) : Nat :=
  3 + timeLeafSizeBudget N + dataLeafSizeBudget σ N +
    ∑ r : σ.Rel, relationLeafSizeBudget σ r N

theorem occurrenceCapacity_poly (σ : Vocabulary) :
    PolyBound (fun N => occurrenceCapacity σ N) := by
  have hs : PolyBound (fun N => ∑ r : σ.Rel, N * N * σ.arity r) :=
    PolyBound.fintypeSum (fun r N => N * N * σ.arity r) (fun r =>
      PolyBound.mul (PolyBound.mul PolyBound.id PolyBound.id)
        (PolyBound.const (σ.arity r)))
  have h := PolyBound.add PolyBound.id hs
  simpa only [occurrenceCapacity_eq] using h

theorem timeLeafSizeBudget_poly : PolyBound timeLeafSizeBudget := by
  exact PolyBound.one_add (PolyBound.mul PolyBound.id
    (PolyBound.add rationalEqualitySize_poly (PolyBound.const 2)))

theorem dataLeafSizeBudget_poly (σ : Vocabulary) :
    PolyBound (dataLeafSizeBudget σ) := by
  exact PolyBound.one_add (PolyBound.mul (occurrenceCapacity_poly σ)
    (PolyBound.add rationalEqualitySize_poly (PolyBound.const 4)))

theorem relationLeafSizeBudget_poly (σ : Vocabulary) (r : σ.Rel) :
    PolyBound (relationLeafSizeBudget σ r) := by
  exact PolyBound.one_add (PolyBound.mul PolyBound.id
    (PolyBound.add
      (PolyBound.add (PolyBound.const 4) rationalEqualitySize_poly)
      (PolyBound.mul PolyBound.id
        (PolyBound.add (PolyBound.const 3)
          (PolyBound.scale (σ.arity r) rationalEqualitySize_poly)))))

theorem databaseLeafSizeBudget_poly (σ : Vocabulary) :
    PolyBound (databaseLeafSizeBudget σ) := by
  exact PolyBound.add
    (PolyBound.add
      (PolyBound.add (PolyBound.const 3) timeLeafSizeBudget_poly)
      (dataLeafSizeBudget_poly σ))
    (PolyBound.fintypeSum (relationLeafSizeBudget σ)
      (relationLeafSizeBudget_poly σ))

theorem depth_structuredLeaf_database {σ : Vocabulary} {n N : Nat}
    (a : IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N))
    (ha : match a with | .arith _ => False | _ => True) :
    (structuredLeaf a).depth ≤ rationalEqualityDepth + 6 := by
  cases a with
  | arith a => contradiction
  | rel r z xs =>
      exact (depth_relationLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le r z xs)
  | time q =>
      exact (depth_timeLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le q).trans (by omega)
  | data q =>
      exact (depth_dataLeaf_le rationalEquality rationalEqualityDepth
        depth_rationalEquality_le q).trans (by omega)
  | active i =>
      exact (depth_occurrenceActiveCircuit_le i).trans (by omega)

theorem size_structuredLeaf_database {σ : Vocabulary} {n N : Nat}
    (a : IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N))
    (ha : match a with | .arith _ => False | _ => True) :
    (structuredLeaf a).size ≤ databaseLeafSizeBudget σ N := by
  cases a with
  | arith a => contradiction
  | rel r z xs =>
      have hs : (relationLeaf rationalEquality r z xs).size ≤
          relationLeafSizeBudget σ r N := by
        simpa only [relationLeafSizeBudget] using
          (size_relationLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le r z xs)
      have hsum := PolyBound.le_fintypeSum (relationLeafSizeBudget σ) r N
      simp only [structuredLeaf]
      calc
        (relationLeaf rationalEquality r z xs).size ≤
            relationLeafSizeBudget σ r N := hs
        _ ≤ ∑ j : σ.Rel, relationLeafSizeBudget σ j N := hsum
        _ ≤ databaseLeafSizeBudget σ N := by
          unfold databaseLeafSizeBudget
          omega
  | time q =>
      have hs : (timeLeaf rationalEquality q).size ≤ timeLeafSizeBudget N := by
        simpa only [timeLeafSizeBudget] using
          (size_timeLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le q)
      simp only [structuredLeaf]
      exact hs.trans (by
        unfold databaseLeafSizeBudget
        omega)
  | data q =>
      have hs : (dataLeaf rationalEquality q).size ≤ dataLeafSizeBudget σ N := by
        simpa only [dataLeafSizeBudget] using
          (size_dataLeaf_le rationalEquality (rationalEqualitySize N)
            size_rationalEquality_le q)
      simp only [structuredLeaf]
      exact hs.trans (by
        unfold databaseLeafSizeBudget
        omega)
  | active i =>
      have hs := size_occurrenceActiveCircuit_le (σ := σ) (n := n) i
      simp only [structuredLeaf]
      exact hs.trans (by
        unfold databaseLeafSizeBudget
        omega)

/-- Combined pointwise leaf-size budget for one fixed source formula. -/
noncomputable def structuredLeafSizeBudget {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) : Nat :=
  skeletonSize (arithmeticSkeletons ψ) N + databaseLeafSizeBudget σ N

theorem structuredLeafSizeBudget_poly {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) :
    PolyBound (structuredLeafSizeBudget ψ) := by
  exact PolyBound.add (skeletonSize_poly (arithmeticSkeletons ψ))
    (databaseLeafSizeBudget_poly σ)

/-- Every occurring concrete leaf has one formula-dependent constant depth. -/
theorem depth_structuredLeaf_le {σ : Vocabulary} {n N : Nat}
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (a : IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N))
    (ha : AtomOccurs a (expandedFO ψ N)) :
    (structuredLeaf a).depth ≤
      max (skeletonDepth (arithmeticSkeletons ψ))
        (rationalEqualityDepth + 6) := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expandedFO_skeleton_mem hψ ha
      change (finiteCompileAtom a id).depth ≤ _
      exact (depth_finiteCompileAtom_le a id).trans
        ((skeletonDepth_le_of_mem hm).trans (Nat.le_max_left _ _))
  | rel r z xs =>
      exact (depth_structuredLeaf_database (.rel r z xs) (by trivial)).trans
        (Nat.le_max_right _ _)
  | time q =>
      exact (depth_structuredLeaf_database (.time q) (by trivial)).trans
        (Nat.le_max_right _ _)
  | data q =>
      exact (depth_structuredLeaf_database (.data q) (by trivial)).trans
        (Nat.le_max_right _ _)
  | active i =>
      exact (depth_structuredLeaf_database (.active i) (by trivial)).trans
        (Nat.le_max_right _ _)

/-- Every occurring concrete leaf is bounded by the combined polynomial. -/
theorem size_structuredLeaf_le {σ : Vocabulary} {n N : Nat}
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (a : IndexedAtom σ (ValueRef σ n N) (occurrenceCapacity σ N))
    (ha : AtomOccurs a (expandedFO ψ N)) :
    (structuredLeaf a).size ≤ structuredLeafSizeBudget ψ N := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expandedFO_skeleton_mem hψ ha
      change (finiteCompileAtom a id).size ≤ _
      calc
        (finiteCompileAtom a id).size ≤
            (atomFamily (atomSkeleton a)).sizeBound N * (4 + 6*N) :=
          size_finiteCompileAtom_le a id
        _ ≤ skeletonSize (arithmeticSkeletons ψ) N :=
          skeletonSize_le_of_mem hm N
        _ ≤ structuredLeafSizeBudget ψ N := by
          unfold structuredLeafSizeBudget
          omega
  | rel r z xs =>
      exact (size_structuredLeaf_database (.rel r z xs) (by trivial)).trans (by
        unfold structuredLeafSizeBudget
        omega)
  | time q =>
      exact (size_structuredLeaf_database (.time q) (by trivial)).trans (by
        unfold structuredLeafSizeBudget
        omega)
  | data q =>
      exact (size_structuredLeaf_database (.data q) (by trivial)).trans (by
        unfold structuredLeafSizeBudget
        omega)
  | active i =>
      exact (size_structuredLeaf_database (.active i) (by trivial)).trans (by
        unfold structuredLeafSizeBudget
        omega)

/-- The field-width parameter is no larger than the serialized wire count. -/
theorem capacity_le_wireCard (σ : Vocabulary) (n N : Nat) :
    N ≤ Fintype.card (Wire σ n N) := by
  have hN : N ≤ occurrenceCapacity σ N := by
    rw [occurrenceCapacity_eq]
    omega
  exact hN.trans (occurrenceCapacity_le_wireCard σ n N)

/-- The checked arithmetic and database circuits instantiate the leaf-family
contract for each fixed active-domain formula. -/
noncomputable def concreteFOLeafFamily {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    FOLeafFamily ψ := by
  let hp := structuredLeafSizeBudget_poly ψ
  let c := Classical.choose hp
  let hp' := Classical.choose_spec hp
  let k := Classical.choose hp'
  have hc := Classical.choose_spec hp'
  refine
    { leaf := fun _ => structuredLeaf
      depthBound := max (skeletonDepth (arithmeticSkeletons ψ))
        (rationalEqualityDepth + 6)
      sizeExponent := k
      sizeCoefficient := c + 1
      sizeCoefficient_pos := by omega
      depth_le := ?_
      size_le := ?_
      correct := ?_ }
  · intro N a ha
    exact depth_structuredLeaf_le hψ a ha
  · intro N a ha
    let W := Fintype.card (Wire σ n N)
    have hNW : N ≤ W := capacity_le_wireCard σ n N
    have hp : (N + 1) ^ k ≤ (W + 1) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    calc
      (structuredLeaf a).size ≤ structuredLeafSizeBudget ψ N :=
        size_structuredLeaf_le hψ a ha
      _ ≤ c * (N + 1) ^ k := hc N
      _ ≤ c * (W + 1) ^ k := Nat.mul_le_mul_left c hp
      _ ≤ (c + 1) * (W + 1) ^ k := by
        exact Nat.mul_le_mul_right ((W + 1) ^ k) (by omega)
  · intro N x hx a ha
    exact eval_structuredLeaf x hx a

/-- Unconditional nonuniform constant-depth circuits for structured
active-domain first-order evaluation on valid fixed-layout inputs. -/
theorem structuredAdomFODataTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    StructuredAdomFODataTC0Statement σ order :=
  structuredAdomFO_of_leafFamilies order
    (fun _ ψ hψ => concreteFOLeafFamily ψ hψ)

/-- Final structured data-complexity theorem for all temporal formulas. -/
theorem structuredDataTC0
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    StructuredDataTC0Statement σ order :=
  TemporalCompilation.structuredDataTC0_of_adomFO order
    (structuredAdomFODataTC0 order)

theorem structuredDataTC0_of_leafFamilies
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (families : ∀ (n : Nat) (ψ : FOFormula σ (Option (Fin n))),
      OnlyAdom ψ → FOLeafFamily ψ) :
    StructuredDataTC0Statement σ order :=
  TemporalCompilation.structuredDataTC0_of_adomFO order
    (structuredAdomFO_of_leafFamilies order families)

end

end RV.Extensions.Structured
