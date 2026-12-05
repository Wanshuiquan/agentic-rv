module

public import Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeaf
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourcePolyBound

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeaf

open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.ThresholdCircuit
open ExplicitOccurrenceSlots
open ExplicitRelationalLeaves
open Arithmetic.PolynomialSource

noncomputable section

@[simp] theorem polyDepth_rename_uniform {V W : Type} (f : V → W)
    (p : Poly V) :
    polyDepth (fun _ : W => 4) (Poly.rename f p) =
      polyDepth (fun _ : V => 4) p := by
  induction p <;> simp_all [polyDepth, Poly.rename]

@[simp] theorem atomDepth_rename_uniform {V W : Type} (f : V → W)
    (a : ArithAtom V) :
    atomDepth (fun _ : W => 4) (ArithAtom.rename f a) =
      atomDepth (fun _ : V => 4) a := by
  cases a <;> simp [atomDepth, ArithAtom.rename]

def arithmeticDepth : List (ArithAtom (Fin 1)) → Nat
  | [] => 1
  | a :: as => max (atomDepth (fun _ => 4) a) (arithmeticDepth as)

theorem arithmeticDepth_le_of_mem {a : ArithAtom (Fin 1)} {as}
    (ha : a ∈ as) : atomDepth (fun _ => 4) a ≤ arithmeticDepth as := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Nat.le_max_left _ _
      · exact (ih ha).trans (Nat.le_max_right _ _)

def leafDepth {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) : Nat :=
  max (arithmeticDepth (arithmeticSkeletons ψ))
    (PolynomialRationalEquality.equalityDepth + 6)

theorem depth_leaf_le_of_occurs {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (a : IndexedAtom σ
      (ValueRef σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k))
      (slotCount σ (Arithmetic.DyadicExplicitMultiplication.operandWidth k)))
    (ha : AtomOccurs a (FiniteExpansion.expand (slotRef (n := n) order) ψ
      (environmentRef (σ := σ)
        (N := Arithmetic.DyadicExplicitMultiplication.operandWidth k)))) :
    (leaf order a).depth ≤ leafDepth ψ := by
  cases a with
  | arith a =>
      have hm := arith_occurs_expand_skeleton_mem
        (slotRef (n := n) order) hψ
        (environmentRef (σ := σ)
          (N := Arithmetic.DyadicExplicitMultiplication.operandWidth k)) ha
      have hs : atomDepth (fun _ => 4) (atomSkeleton a) =
          atomDepth (fun _ => 4) a := by
        simp [atomSkeleton]
      change (compileAtomConcrete (fun r => ofValueRef r) a).depth ≤ _
      exact (depth_compileAtomValueRef a).trans <| hs ▸
        (arithmeticDepth_le_of_mem hm).trans (Nat.le_max_left _ _)
  | rel r z xs =>
      change (Structured.relationLeaf PolynomialRationalEquality.equality r z xs).depth ≤ _
      exact (Structured.depth_relationLeaf_le PolynomialRationalEquality.equality
        PolynomialRationalEquality.equalityDepth
        PolynomialRationalEquality.depth_equality_le r z xs).trans
          (Nat.le_max_right _ _)
  | time q =>
      change (Structured.timeLeaf PolynomialRationalEquality.equality q).depth ≤ _
      have hsmall : PolynomialRationalEquality.equalityDepth + 2 ≤ PolynomialRationalEquality.equalityDepth + 6 := by omega
      exact (Structured.depth_timeLeaf_le PolynomialRationalEquality.equality
        PolynomialRationalEquality.equalityDepth
        PolynomialRationalEquality.depth_equality_le q).trans
          (hsmall.trans (Nat.le_max_right _ _))
  | data q =>
      change (ExplicitRelationalLeaves.dataLeaf order PolynomialRationalEquality.equality q).depth ≤ _
      have hsmall : PolynomialRationalEquality.equalityDepth + 3 ≤ PolynomialRationalEquality.equalityDepth + 6 := by omega
      exact (ExplicitRelationalLeaves.depth_dataLeaf_le order PolynomialRationalEquality.equality
        PolynomialRationalEquality.equalityDepth
        PolynomialRationalEquality.depth_equality_le q).trans
          (hsmall.trans (Nat.le_max_right _ _))
  | active i =>
      change (ExplicitStructuredFO.activeCircuit order i).depth ≤ _
      have hsmall : 1 ≤ PolynomialRationalEquality.equalityDepth + 6 := by omega
      exact (ExplicitStructuredFO.depth_activeCircuit_le order i).trans
        (hsmall.trans (Nat.le_max_right _ _))

theorem depth_sourceTree_le {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (sourceTree (k := k) order ψ).depth ≤
      FiniteExpansion.expansionDepth ψ + leafDepth ψ := by
  rw [sourceTree, RealSourceDescriptor.realize_describe]
  exact (depth_compile_le_of_occurs (leaf order) _ (leafDepth ψ)
    (depth_leaf_le_of_occurs order hψ)).trans
      (Nat.add_le_add_right
        (FiniteExpansion.logicalDepth_expand_le
          (slotRef (n := n) order) hψ
          (environmentRef (σ := σ)
            (N := Arithmetic.DyadicExplicitMultiplication.operandWidth k)))
        (leafDepth ψ))

def arithmeticSize : List (ArithAtom (Fin 1)) → Nat → Nat
  | [], _ => 1
  | a :: as, N => uniformAtomSize a N + arithmeticSize as N

theorem arithmeticSize_poly (as : List (ArithAtom (Fin 1))) :
    Arithmetic.PolyBound (arithmeticSize as) := by
  induction as with
  | nil => simpa [arithmeticSize] using Arithmetic.PolyBound.const 1
  | cons a as ih =>
      simpa only [arithmeticSize] using
        Arithmetic.PolyBound.add (uniformAtomSize_poly a) ih

theorem arithmeticSize_le_of_mem {a : ArithAtom (Fin 1)} {as}
    (ha : a ∈ as) (N : Nat) :
    uniformAtomSize a N ≤ arithmeticSize as N := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [arithmeticSize]
      · exact (ih ha).trans (by simp [arithmeticSize])

def leafSizeBudget {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) : Nat :=
  arithmeticSize (arithmeticSkeletons ψ) N +
    PolynomialRationalEquality.databaseLeafSizeBudget σ N

theorem leafSizeBudget_poly {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) :
    Arithmetic.PolyBound (leafSizeBudget ψ) :=
  Arithmetic.PolyBound.add (arithmeticSize_poly (arithmeticSkeletons ψ))
    (PolynomialRationalEquality.databaseLeafSizeBudget_poly σ)

theorem size_leaf_le_of_occurs {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    (a : IndexedAtom σ
      (ValueRef σ n (Arithmetic.DyadicExplicitMultiplication.operandWidth k))
      (slotCount σ (Arithmetic.DyadicExplicitMultiplication.operandWidth k)))
    (ha : AtomOccurs a (FiniteExpansion.expand (slotRef (n := n) order) ψ
      (environmentRef (σ := σ)
        (N := Arithmetic.DyadicExplicitMultiplication.operandWidth k)))) :
    (leaf order a).size ≤
      leafSizeBudget ψ (Arithmetic.DyadicExplicitMultiplication.operandWidth k) := by
  let N := Arithmetic.DyadicExplicitMultiplication.operandWidth k
  cases a with
  | arith a =>
      have hm := arith_occurs_expand_skeleton_mem
        (slotRef (n := n) order) hψ
        (environmentRef (σ := σ) (N := N)) ha
      change (compileAtomConcrete (fun r => ofValueRef r) a).size ≤ _
      calc
        _ ≤ atomSize (fun r => ofValueRef r) (fun _ => 4 + 6 * N) a :=
          size_compileAtomValueRef a
        _ = uniformAtomSize a N := atomSize_ofValueRef_eq_uniform a
        _ = uniformAtomSize (atomSkeleton a) N := by
          simp [atomSkeleton]
        _ ≤ arithmeticSize (arithmeticSkeletons ψ) N :=
          arithmeticSize_le_of_mem hm N
        _ ≤ leafSizeBudget ψ N := by
          unfold leafSizeBudget
          omega
  | rel r z xs =>
      have hs := Structured.size_relationLeaf_le PolynomialRationalEquality.equality
        (PolynomialRationalEquality.equalitySize N)
        PolynomialRationalEquality.size_equality_le r z xs
      calc
        (leaf order (.rel r z xs)).size ≤
            PolynomialRationalEquality.relationLeafSizeBudget σ r N := by
          simpa only [leaf, PolynomialRationalEquality.relationLeafSizeBudget] using hs
        _ ≤ ∑ j : σ.Rel, PolynomialRationalEquality.relationLeafSizeBudget σ j N :=
          Arithmetic.PolyBound.le_fintypeSum _ r N
        _ ≤ leafSizeBudget ψ N := by
          unfold leafSizeBudget PolynomialRationalEquality.databaseLeafSizeBudget
          omega
  | time q =>
      have hs := Structured.size_timeLeaf_le PolynomialRationalEquality.equality
        (PolynomialRationalEquality.equalitySize N)
        PolynomialRationalEquality.size_equality_le q
      change (Structured.timeLeaf PolynomialRationalEquality.equality q).size ≤ _
      have hbudget : PolynomialRationalEquality.timeLeafSizeBudget N ≤ leafSizeBudget ψ N := by
        unfold leafSizeBudget PolynomialRationalEquality.databaseLeafSizeBudget
        omega
      exact hs.trans hbudget
  | data q =>
      have hs := ExplicitRelationalLeaves.size_dataLeaf_le order PolynomialRationalEquality.equality
        (PolynomialRationalEquality.equalitySize N)
        PolynomialRationalEquality.size_equality_le q
      change (ExplicitRelationalLeaves.dataLeaf order PolynomialRationalEquality.equality q).size ≤ _
      have hbudget : PolynomialRationalEquality.dataLeafSizeBudget σ N ≤
          leafSizeBudget ψ N := by
        unfold leafSizeBudget PolynomialRationalEquality.databaseLeafSizeBudget
        omega
      exact hs.trans hbudget
  | active i =>
      change (ExplicitStructuredFO.activeCircuit order i).size ≤ _
      exact (ExplicitStructuredFO.size_activeCircuit_le order i).trans (by
        unfold leafSizeBudget PolynomialRationalEquality.databaseLeafSizeBudget
        omega)

theorem size_sourceTree_le {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (sourceTree (k := k) order ψ).size ≤
      (slotCount σ (Arithmetic.DyadicExplicitMultiplication.operandWidth k) + 4) ^
          (FiniteExpansion.expansionDepth ψ + 1) *
        leafSizeBudget ψ (Arithmetic.DyadicExplicitMultiplication.operandWidth k) := by
  rw [sourceTree, RealSourceDescriptor.realize_describe]
  let N := Arithmetic.DyadicExplicitMultiplication.operandWidth k
  let B := leafSizeBudget ψ N
  have hB : 1 ≤ B := by
    dsimp [B]
    unfold leafSizeBudget PolynomialRationalEquality.databaseLeafSizeBudget
    omega
  calc
    _ ≤ FiniteDomainFormula.sizeBudget
          (FiniteExpansion.expand (slotRef (n := n) order) ψ
            (environmentRef (σ := σ) (N := N))) * B :=
      size_compile_le_of_occurs _ _ B hB (size_leaf_le_of_occurs order hψ)
    _ ≤ (slotCount σ N + 4) ^ (FiniteExpansion.expansionDepth ψ + 1) * B :=
      Nat.mul_le_mul_right B (FiniteExpansion.sizeBudget_expand_le
        (slotRef (n := n) order) hψ
        (environmentRef (σ := σ) (N := N)))

def sourceSizeBudget {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (N : Nat) : Nat :=
  (slotCount σ N + 4) ^ (FiniteExpansion.expansionDepth ψ + 1) *
    leafSizeBudget ψ N

theorem sourceSizeBudget_poly {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) :
    Arithmetic.PolyBound (sourceSizeBudget ψ) := by
  unfold sourceSizeBudget
  exact Arithmetic.PolyBound.mul
    (PolyBound.pow
      (Arithmetic.PolyBound.add (slotCount_poly σ)
        (Arithmetic.PolyBound.const 4))
      (FiniteExpansion.expansionDepth ψ + 1))
    (leafSizeBudget_poly ψ)

theorem size_sourceTree_le_budget {σ : Vocabulary} {n k : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) :
    (sourceTree (k := k) order ψ).size ≤
      sourceSizeBudget ψ
        (Arithmetic.DyadicExplicitMultiplication.operandWidth k) :=
  size_sourceTree_le order ψ hψ

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialStructuredLeaf
