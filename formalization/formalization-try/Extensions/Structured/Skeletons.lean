module

public import Extensions.Structured.FOCircuit
public import Extensions.Structured.AtomBudgets

@[expose] public section

/-!
# Arithmetic skeletons of finite active-domain expansions

The finite expansion renames arithmetic variables to fixed input references, but
does not change arithmetic syntax. This module records the finite list of
variable-erased arithmetic atoms already present in the source formula and
proves that every arithmetic leaf of the expanded formula has a skeleton in
that list.
-/

namespace RV.Extensions.Structured

open RV.Extensions
open FiniteExpansion

universe u

/-- Erase variable names without requiring the source variable type to be
finite. -/
def eraseArithmeticVariables {V : Type} (a : ArithAtom V) :
    ArithAtom (Fin 1) :=
  ArithAtom.rename (fun _ => (0 : Fin 1)) a

/-- The finite list of arithmetic shapes in a source first-order formula. -/
def arithmeticSkeletons {σ : Vocabulary} :
    {V : Type} → FOFormula σ V → List (ArithAtom (Fin 1))
  | _, .atom a => [eraseArithmeticVariables a]
  | _, .rel _ _ _ => []
  | _, .time _ => []
  | _, .data _ => []
  | _, .neg φ => arithmeticSkeletons φ
  | _, .conj φ ψ => arithmeticSkeletons φ ++ arithmeticSkeletons ψ
  | _, .ex φ => arithmeticSkeletons φ
  | _, .exAdom φ => arithmeticSkeletons φ

/-- Renaming variables and then taking the checked `atomSkeleton` gives the
same direct variable erasure of the source atom. -/
@[simp] theorem atomSkeleton_rename_eq_erase
    {V W : Type} [Fintype W] (f : V → W) (a : ArithAtom V) :
    atomSkeleton (ArithAtom.rename f a) = eraseArithmeticVariables a := by
  simp [atomSkeleton, eraseArithmeticVariables, arithAtom_rename_comp]

/-- On finite variable types, direct erasure is exactly the checked
`atomSkeleton` operation used by the arithmetic compiler. -/
@[simp] theorem eraseArithmeticVariables_eq_atomSkeleton
    {V : Type} [Fintype V] (a : ArithAtom V) :
    eraseArithmeticVariables a = atomSkeleton a := by
  rfl

/-- Occurrence in the binary conjunction encoding is ordinary disjunction of
occurrences in its two children. -/
theorem atomOccurs_andF {Atom : Type u} (a : Atom)
    (φ ψ : FiniteDomainFormula Atom) :
    AtomOccurs a (andF φ ψ) ↔ AtomOccurs a φ ∨ AtomOccurs a ψ := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hφ | hψ)
    · exact ⟨0, hφ⟩
    · exact ⟨1, hψ⟩

/-- Every arithmetic leaf introduced by an active-domain expansion has one of
the finitely many arithmetic skeletons of its source formula. -/
theorem arith_occurs_expand_skeleton_mem
    {σ : Vocabulary} {Ref V : Type} [Fintype Ref]
    {capacity : Nat} (slot : Fin capacity → Ref)
    {φ : FOFormula σ V} (hφ : OnlyAdom φ) (ρ : V → Ref)
    {a : ArithAtom Ref}
    (ha : AtomOccurs (IndexedAtom.arith a)
      (FiniteExpansion.expand slot φ ρ)) :
    atomSkeleton a ∈ arithmeticSkeletons φ := by
  induction hφ with
  | atom b =>
      simp only [FiniteExpansion.expand, AtomOccurs] at ha
      cases ha
      simp [arithmeticSkeletons]
  | rel r z xs =>
      simp [FiniteExpansion.expand, AtomOccurs] at ha
  | time x =>
      simp [FiniteExpansion.expand, AtomOccurs] at ha
  | data x =>
      simp [FiniteExpansion.expand, AtomOccurs] at ha
  | neg h ih =>
      exact ih ρ ha
  | conj h h' ih ih' =>
      have hc := (atomOccurs_andF (IndexedAtom.arith a) _ _).mp ha
      simp only [arithmeticSkeletons, List.mem_append]
      cases hc with
      | inl hl => exact Or.inl (ih ρ hl)
      | inr hr => exact Or.inr (ih' ρ hr)
  | exAdom h ih =>
      obtain ⟨i, hi⟩ := ha
      have hc := (atomOccurs_andF (IndexedAtom.arith a) _ _).mp hi
      simp only [arithmeticSkeletons]
      cases hc with
      | inl hactive =>
          simp [AtomOccurs] at hactive
      | inr hbody =>
          exact ih (extendReference ρ (slot i)) hbody

/-- Specialized occurrence transport for the concrete structured expansion. -/
theorem arith_occurs_expandedFO_skeleton_mem
    {σ : Vocabulary} {n N : Nat}
    {ψ : FOFormula σ (Option (Fin n))} (hψ : OnlyAdom ψ)
    {a : ArithAtom (ValueRef σ n N)}
    (ha : AtomOccurs (IndexedAtom.arith a) (expandedFO ψ N)) :
    atomSkeleton a ∈ arithmeticSkeletons ψ := by
  exact arith_occurs_expand_skeleton_mem
    (occurrenceSlot (σ := σ) (n := n) (N := N)) hψ
    (environmentRef (σ := σ) (N := N)) ha

end RV.Extensions.Structured
