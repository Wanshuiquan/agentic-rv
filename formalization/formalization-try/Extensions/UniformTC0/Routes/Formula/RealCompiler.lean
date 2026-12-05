module

public import Extensions.UniformTC0.Routes.Formula.Compiler
public import Extensions.Structured.FiniteExpansion

@[expose] public section

/-!
# Indexed Boolean compilation for real active-domain formulas

This is the real-valued counterpart of the integer embedded-formula compiler.
It preserves `FOFormula` arithmetic over `ℝ`: polynomial arithmetic and
database predicates remain concrete indexed leaf obligations, while this file
allocates the Boolean connectives and finite active-domain quantifiers.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.Structured

noncomputable section

namespace RealEmbeddedCompiler

open GateBlock

variable {σ : Vocabulary} {Ref : Type} {capacity n g : Nat}

/-- Exact gate allocation when all real arithmetic/database leaves have the
same positive padded width. -/
def circuitSize (g capacity : Nat) : {V : Type} → FOFormula σ V → Nat
  | _, .atom _ => g
  | _, .rel _ _ _ => g
  | _, .time _ => g
  | _, .data _ => g
  | _, .neg φ => circuitSize g capacity φ + 1
  | _, .conj φ ψ => circuitSize g capacity φ + circuitSize g capacity ψ + 1
  | _, .ex _ => 1
  | _, .exAdom φ => capacity * (g + circuitSize g capacity φ + 1) + 1

/-- Direct indexed DAG for the Boolean and active-domain layer of a real FO
formula.  The unrestricted branch is unreachable under `OnlyAdom`. -/
def compile (hg : 0 < g)
    (leaf : Structured.IndexedAtom σ Ref capacity → GateBlock n g)
    (slot : Fin capacity → Ref) :
    {V : Type} → (φ : FOFormula σ V) → (V → Ref) →
      GateBlock n (circuitSize g capacity φ)
  | _, .atom a, ρ => leaf (.arith (ArithAtom.rename ρ a))
  | _, .rel r z xs, ρ => leaf (.rel r (ρ z) (fun i => ρ (xs i)))
  | _, .time x, ρ => leaf (.time (ρ x))
  | _, .data x, ρ => leaf (.data (ρ x))
  | _, .neg φ, ρ => GateBlock.neg (compile hg leaf slot φ ρ)
  | _, .conj φ ψ, ρ => GateBlock.binary
      (compile hg leaf slot φ ρ) (compile hg leaf slot ψ ρ) 2
  | _, .ex _, _ => GateBlock.constant n false
  | _, .exAdom φ, ρ =>
      let branch : Fin capacity → GateBlock n (g + circuitSize g capacity φ + 1) :=
        fun i => GateBlock.binary (leaf (.active i))
          (compile hg leaf slot φ
            (Structured.FiniteExpansion.extendReference ρ (slot i))) 2
      GateBlock.parallelThreshold capacity (by omega) branch 1

@[simp] theorem sum_bool_exists {m : Nat} (v : Fin m → Bool) :
    (1 ≤ ∑ i : Fin m, if v i then 1 else 0) ↔ ∃ i, v i = true := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hz : (∑ i : Fin m, if v i then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      cases hi : v i <;> simp_all
    omega
  · rintro ⟨i, hi⟩
    calc
      1 = (if v i then 1 else 0 : Nat) := by simp [hi]
      _ ≤ ∑ j : Fin m, if v j then 1 else 0 :=
        Finset.single_le_sum (f := fun j : Fin m => if v j then 1 else 0)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Evaluation agrees exactly with the established real finite expansion. -/
theorem evaluation_compile_iff
    (hg : 0 < g) (leaf : Structured.IndexedAtom σ Ref capacity → GateBlock n g)
    (slot : Fin capacity → Ref)
    (truth : Structured.IndexedAtom σ Ref capacity → Prop)
    (input : Fin n → Bool)
    (hleaf : ∀ a, (leaf a).toCircuit.evaluation input (leaf a).output = true ↔ truth a)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    (compile hg leaf slot φ ρ).toCircuit.evaluation input
        (compile hg leaf slot φ ρ).output = true ↔
      FiniteDomainFormula.Holds truth
        (Structured.FiniteExpansion.expand slot φ ρ) := by
  induction hφ with
  | atom a =>
      change (leaf (.arith (ArithAtom.rename ρ a))).toCircuit.evaluation input
        (leaf (.arith (ArithAtom.rename ρ a))).output = true ↔ _
      exact hleaf _
  | rel r z xs =>
      change (leaf (.rel r (ρ z) (fun i => ρ (xs i)))).toCircuit.evaluation input
        (leaf (.rel r (ρ z) (fun i => ρ (xs i)))).output = true ↔ _
      exact hleaf _
  | time x =>
      change (leaf (.time (ρ x))).toCircuit.evaluation input
        (leaf (.time (ρ x))).output = true ↔ _
      exact hleaf _
  | data x =>
      change (leaf (.data (ρ x))).toCircuit.evaluation input
        (leaf (.data (ρ x))).output = true ↔ _
      exact hleaf _
  | @neg V φ h ih =>
      let C := (compile hg leaf slot φ ρ).toCircuit
      change (RV.Extensions.UniformTC0.Routes.Composition.negate C).evaluation input
          (RV.Extensions.UniformTC0.Routes.Composition.negate C).output = true ↔
        ¬ FiniteDomainFormula.Holds truth
          (Structured.FiniteExpansion.expand slot φ ρ)
      rw [RV.Extensions.UniformTC0.Routes.Composition.evaluation_negate_output,
        Bool.not_eq_true_eq_eq_false, ← Bool.not_eq_true]
      exact not_congr (ih ρ)
  | @conj V φ ψ h h' ih ih' =>
      let C := (compile hg leaf slot φ ρ).toCircuit
      let D := (compile hg leaf slot ψ ρ).toCircuit
      change (RV.Extensions.UniformTC0.Routes.Composition.and2 C D).evaluation input
          (RV.Extensions.UniformTC0.Routes.Composition.and2 C D).output = true ↔
        FiniteDomainFormula.Holds truth (Structured.FiniteExpansion.andF
          (Structured.FiniteExpansion.expand slot φ ρ)
          (Structured.FiniteExpansion.expand slot ψ ρ))
      rw [RV.Extensions.UniformTC0.Routes.Composition.evaluation_and2_output,
        Bool.and_eq_true, Structured.FiniteExpansion.holds_andF]
      exact and_congr (ih ρ) (ih' ρ)
  | @exAdom V body h ih =>
      let branch : Fin capacity → GateBlock n (g + circuitSize g capacity body + 1) :=
        fun i => GateBlock.binary (leaf (.active i))
          (compile hg leaf slot body
            (Structured.FiniteExpansion.extendReference ρ (slot i))) 2
      change (GateBlock.parallelThreshold capacity (by omega) branch 1).toCircuit.evaluation
        input (GateBlock.parallelThreshold capacity (by omega) branch 1).output = true ↔ _
      rw [show (GateBlock.parallelThreshold capacity (by omega) branch 1).output =
        GateBlock.root capacity (g + circuitSize g capacity body + 1) from rfl]
      rw [GateBlock.evaluation_root, decide_eq_true_eq, sum_bool_exists]
      simp only [Structured.FiniteExpansion.expand, FiniteDomainFormula.Holds,
        Structured.FiniteExpansion.holds_andF]
      change (∃ i, (branch i).toCircuit.evaluation input (branch i).output = true) ↔
        ∃ i, truth (.active i) ∧ FiniteDomainFormula.Holds truth
          (Structured.FiniteExpansion.expand slot body
            (Structured.FiniteExpansion.extendReference ρ (slot i)))
      constructor
      · rintro ⟨i, hi⟩
        have hi' : (leaf (.active i)).toCircuit.evaluation input
              (leaf (.active i)).output = true ∧
            (compile hg leaf slot body
              (Structured.FiniteExpansion.extendReference ρ (slot i))).toCircuit.evaluation input
              (compile hg leaf slot body
                (Structured.FiniteExpansion.extendReference ρ (slot i))).output = true := by
          rw [← Bool.and_eq_true, ← GateBlock.evaluation_binary_and]
          exact hi
        exact ⟨i, (hleaf (.active i)).mp hi'.1,
          (ih (Structured.FiniteExpansion.extendReference ρ (slot i))).mp hi'.2⟩
      · rintro ⟨i, hi, hb⟩
        refine ⟨i, ?_⟩
        rw [GateBlock.evaluation_binary_and, Bool.and_eq_true]
        exact ⟨(hleaf (.active i)).mpr hi,
          (ih (Structured.FiniteExpansion.extendReference ρ (slot i))).mpr hb⟩

/-- Structural well-formedness is inherited from the real leaf circuits. -/
theorem compile_wellFormed
    (hg : 0 < g) (leaf : Structured.IndexedAtom σ Ref capacity → GateBlock n g)
    (slot : Fin capacity → Ref)
    (hleaf : ∀ a, (leaf a).toCircuit.WellFormed)
    {V : Type} {φ : FOFormula σ V} (hφ : OnlyAdom φ)
    (ρ : V → Ref) :
    (compile hg leaf slot φ ρ).toCircuit.WellFormed := by
  induction hφ with
  | atom a => exact hleaf _
  | rel r z xs => exact hleaf _
  | time x => exact hleaf _
  | data x => exact hleaf _
  | neg h ih => exact GateBlock.neg_wellFormed _ (ih ρ)
  | conj h h' ih ih' => exact GateBlock.binary_and_wellFormed _ _ (ih ρ) (ih' ρ)
  | @exAdom V body h ih =>
      apply GateBlock.parallelThreshold_wellFormed
      · intro i
        exact GateBlock.binary_and_wellFormed _ _ (hleaf _) (ih _)
      · omega

end RealEmbeddedCompiler

end
end RV.Extensions.UniformTC0.Routes.Formula
