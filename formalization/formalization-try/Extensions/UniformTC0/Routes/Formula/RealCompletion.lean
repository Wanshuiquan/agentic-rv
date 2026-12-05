module

public import Extensions.UniformTC0.Routes.Formula.RealCompiler
public import Extensions.UniformTC0.Routes.Formula.Depth

@[expose] public section

/-!
# Completed real active-domain indexed assembly

This module compiles the Boolean and active-domain quantifier layer of an
real `FOFormula`.  Its leaves are concrete indexed circuits on the
original input bits.  Arithmetic and database leaf correctness is the explicit
modular boundary.  The `OnlyAdom` premise excludes unrestricted integer
quantifiers; this module does not compile the source NRA syntax directly.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.Structured
open RV.Extensions.UniformTC0.Routes.Composition

noncomputable section

namespace GateBlock

variable {n : Nat}

theorem constant_depthAtMost (value : Bool) :
    (constant n value).toCircuit.DepthAtMost 0 := by
  intro parent endpoint path
  obtain ⟨middle, hedge, _⟩ := edgePath_succ_inv _ path
  simp [constant] at hedge

end GateBlock

namespace RealEmbeddedCompiler

open GateBlock

variable {σ : Vocabulary} {Ref : Type} {capacity n g : Nat}

/-- The Boolean compiler adds only the syntax depth of the fixed formula to a
common leaf depth.  Active-domain fan-out does not enter the depth bound. -/
theorem compile_depthAtMost
    (hg : 0 < g) (leaf : Structured.IndexedAtom σ Ref capacity → GateBlock n g)
    (slot : Fin capacity → Ref) (d : Nat)
    (hleaf : ∀ a, (leaf a).toCircuit.DepthAtMost d)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    (compile hg leaf slot φ ρ).toCircuit.DepthAtMost
      (d + Structured.FiniteExpansion.expansionDepth φ) := by
  induction hφ with
  | atom a =>
      change (leaf (.arith (ArithAtom.rename ρ a))).toCircuit.DepthAtMost d
      exact hleaf _
  | rel r z xs =>
      change (leaf (.rel r (ρ z) (fun i => ρ (xs i)))).toCircuit.DepthAtMost d
      exact hleaf _
  | time x =>
      change (leaf (.time (ρ x))).toCircuit.DepthAtMost d
      exact hleaf _
  | data x =>
      change (leaf (.data (ρ x))).toCircuit.DepthAtMost d
      exact hleaf _
  | @neg V body h ih =>
      change (negate (compile hg leaf slot body ρ).toCircuit).DepthAtMost
        (d + (1 + Structured.FiniteExpansion.expansionDepth body))
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (negate_depthAtMost (compile hg leaf slot body ρ).toCircuit (ih ρ))
  | @conj V left right hl hr ihl ihr =>
      have h := binaryThreshold_depthAtMost
        (compile hg leaf slot left ρ).toCircuit
        (compile hg leaf slot right ρ).toCircuit 2 (ihl ρ) (ihr ρ)
      change (binaryThreshold (compile hg leaf slot left ρ).toCircuit
        (compile hg leaf slot right ρ).toCircuit 2).DepthAtMost
          (d + (1 + max (Structured.FiniteExpansion.expansionDepth left)
            (Structured.FiniteExpansion.expansionDepth right)))
      simpa [Nat.add_max_add_left, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using h
  | @exAdom V body h ih =>
      let branch : Fin capacity → GateBlock n (g + circuitSize g capacity body + 1) :=
        fun i => GateBlock.binary (leaf (.active i))
          (compile hg leaf slot body
            (Structured.FiniteExpansion.extendReference ρ (slot i))) 2
      have hbranch : ∀ i, (branch i).toCircuit.DepthAtMost
          (d + Structured.FiniteExpansion.expansionDepth body + 1) := by
        intro i
        have hleaf' : (leaf (.active i)).toCircuit.DepthAtMost
            (d + Structured.FiniteExpansion.expansionDepth body) :=
          depthAtMost_mono _ (hleaf (.active i)) (by omega)
        have hbody := ih (Structured.FiniteExpansion.extendReference ρ (slot i))
        change (binaryThreshold (leaf (.active i)).toCircuit
          (compile hg leaf slot body
            (Structured.FiniteExpansion.extendReference ρ (slot i))).toCircuit 2).DepthAtMost
              (d + Structured.FiniteExpansion.expansionDepth body + 1)
        simpa [Nat.max_eq_right (Nat.le_add_right d _)] using
          (binaryThreshold_depthAtMost (leaf (.active i)).toCircuit
            (compile hg leaf slot body
              (Structured.FiniteExpansion.extendReference ρ (slot i))).toCircuit 2
            hleaf' hbody)
      change (GateBlock.parallelThreshold capacity (by omega) branch 1).toCircuit.DepthAtMost
        (d + (2 + Structured.FiniteExpansion.expansionDepth body))
      have hp := GateBlock.parallelThreshold_depthAtMost capacity (by omega) branch 1
        (d + Structured.FiniteExpansion.expansionDepth body + 1) hbranch
      exact depthAtMost_mono _ hp (by omega)

/-- Exact gate allocation is bounded by the ordinary finite-expansion syntax
budget times the common leaf width. -/
theorem circuitSize_le_sizeBudget_mul
    (hg : 0 < g) (slot : Fin capacity → Ref)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    circuitSize g capacity φ ≤
      FiniteDomainFormula.sizeBudget (Structured.FiniteExpansion.expand slot φ ρ) * g := by
  induction hφ with
  | atom a => change g ≤ 1 * g; omega
  | rel r z xs => change g ≤ 1 * g; omega
  | time x => change g ≤ 1 * g; omega
  | data x => change g ≤ 1 * g; omega
  | neg h ih =>
      simp only [circuitSize, Structured.FiniteExpansion.expand,
        FiniteDomainFormula.sizeBudget]
      have := ih ρ
      nlinarith
  | conj h h' ih ih' =>
      simp only [circuitSize, Structured.FiniteExpansion.expand,
        Structured.FiniteExpansion.andF, FiniteDomainFormula.sizeBudget,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change circuitSize g capacity _ + circuitSize g capacity _ + 1 ≤
        (1 + (FiniteDomainFormula.sizeBudget (Structured.FiniteExpansion.expand slot _ ρ) +
          FiniteDomainFormula.sizeBudget (Structured.FiniteExpansion.expand slot _ ρ))) * g
      have hl := ih ρ
      have hr := ih' ρ
      nlinarith
  | @exAdom V body h ih =>
      simp only [circuitSize, Structured.FiniteExpansion.expand,
        Structured.FiniteExpansion.andF, FiniteDomainFormula.sizeBudget,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change capacity * (g + circuitSize g capacity body + 1) + 1 ≤
        (1 + ∑ i : Fin capacity,
          (1 + (1 + FiniteDomainFormula.sizeBudget
            (Structured.FiniteExpansion.expand slot body
              (Structured.FiniteExpansion.extendReference ρ (slot i)))))) * g
      have hall : ∀ i : Fin capacity,
          circuitSize g capacity body ≤
            FiniteDomainFormula.sizeBudget
              (Structured.FiniteExpansion.expand slot body
                (Structured.FiniteExpansion.extendReference ρ (slot i))) * g :=
        fun i => ih (Structured.FiniteExpansion.extendReference ρ (slot i))
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hall i)
      simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at ⊢
      nlinarith

/-- A fixed formula has a polynomial gate bound in active-domain capacity.  The
exponent is the formula's fixed expansion depth plus one. -/
theorem circuitSize_le_polynomial
    (hg : 0 < g) (slot : Fin capacity → Ref)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    circuitSize g capacity φ ≤
      (capacity + 4) ^ (Structured.FiniteExpansion.expansionDepth φ + 1) * g := by
  exact (circuitSize_le_sizeBudget_mul hg slot hφ ρ).trans
    (Nat.mul_le_mul_right g (Structured.FiniteExpansion.sizeBudget_expand_le slot hφ ρ))

/-- Acceptance of the concrete DAG agrees with the finite Boolean expansion. -/
theorem accepts_compile_iff
    (hg : 0 < g) (leaf : Structured.IndexedAtom σ Ref capacity → GateBlock n g)
    (slot : Fin capacity → Ref) (truth : Structured.IndexedAtom σ Ref capacity → Prop)
    (input : Fin n → Bool)
    (hleaf : ∀ a, (leaf a).toCircuit.evaluation input (leaf a).output = true ↔ truth a)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    (compile hg leaf slot φ ρ).toCircuit.Accepts input ↔
      FiniteDomainFormula.Holds truth (Structured.FiniteExpansion.expand slot φ ρ) := by
  rw [(compile hg leaf slot φ ρ).toCircuit.accepts_iff_evaluation_output]
  exact evaluation_compile_iff hg leaf slot truth input hleaf hφ ρ

/-- With active-slot coverage and correct concrete leaves, the compiled circuit
has the exact real source-formula semantics. -/
theorem accepts_compile_iff_sat
    (hg : 0 < g) (leaf : Structured.IndexedAtom σ Ref capacity → GateBlock n g)
    (slot : Fin capacity → Ref) (input : Fin n → Bool)
    (M : EventSequence σ) (value : Ref → ℝ)
    (active : Fin capacity → Prop)
    (hcover : Structured.FiniteExpansion.CoversActiveDomain M value slot active)
    (hleaf : ∀ a, (leaf a).toCircuit.evaluation input (leaf a).output = true ↔
      Structured.IndexedAtom.Holds M value active a)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    (compile hg leaf slot φ ρ).toCircuit.Accepts input ↔
      FOFormula.sat M 0 (fun v => value (ρ v)) φ := by
  rw [accepts_compile_iff hg leaf slot
    (Structured.IndexedAtom.Holds M value active) input hleaf hφ ρ]
  exact Structured.FiniteExpansion.expand_correct M value slot active hcover hφ ρ

end RealEmbeddedCompiler

end
end RV.Extensions.UniformTC0.Routes.Formula
