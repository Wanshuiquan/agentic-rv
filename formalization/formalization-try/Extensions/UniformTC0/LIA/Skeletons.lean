module

public import Extensions.UniformTC0.LIA.FOCircuit
public import Extensions.UniformTC0.LIA.FormulaCuts.Templates

@[expose] public section

/-!
# Arithmetic skeletons of finite active-domain expansions

The finite expansion renames arithmetic variables to fixed input references, but
does not change arithmetic syntax. This module records the finite list of
variable-erased arithmetic atoms already present in the source formula and
proves that every arithmetic leaf of the expanded formula has a skeleton in
that list.
-/

namespace RV.Extensions.UniformTC0.LIA

open RV.Extensions
open RV.Extensions.Structured (AtomOccurs)
open FiniteExpansion

universe u

/-- Erase variable names without requiring the source variable type to be
finite. -/
def eraseArithmeticVariables {V : Type} (a : Atom V) :
    Atom (Fin 1) :=
  Atom.rename (fun _ => (0 : Fin 1)) a

/-- The finite list of arithmetic shapes in a source first-order formula. -/
def arithmeticSkeletons {σ : Vocabulary} :
    {V : Type} → EmbeddedFormula σ V → List (Atom (Fin 1))
  | _, .atom a => [eraseArithmeticVariables a]
  | _, .rel _ _ _ => []
  | _, .time _ => []
  | _, .data _ => []
  | _, .neg φ => arithmeticSkeletons φ
  | _, .conj φ ψ => arithmeticSkeletons φ ++ arithmeticSkeletons ψ
  | _, .ex φ => arithmeticSkeletons φ
  | _, .exAdom φ => arithmeticSkeletons φ

private theorem atom_rename_comp {V W X : Type} (f : V → W) (g : W → X)
    (a : Atom V) : (a.rename f).rename g = a.rename (g ∘ f) := by
  cases a with
  | eq p q | le p q | lt p q => simp [Atom.rename, Affine.rename_comp, Function.comp_def]
  | congr c => cases c; simp [Atom.rename, Congruence.rename, Affine.rename_comp, Function.comp_def]

@[simp] theorem eraseArithmeticVariables_rename {V W : Type} (f : V → W) (a : Atom V) :
    eraseArithmeticVariables (a.rename f) = eraseArithmeticVariables a := by
  simp [eraseArithmeticVariables, atom_rename_comp, Function.comp_def]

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
    {φ : EmbeddedFormula σ V} (hφ : EmbeddedFormula.OnlyAdom φ) (ρ : V → Ref)
    {a : Atom Ref}
    (ha : AtomOccurs (IndexedAtom.arith a)
      (FiniteExpansion.expand slot φ ρ)) :
    eraseArithmeticVariables a ∈ arithmeticSkeletons φ := by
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
    {ψ : EmbeddedFormula σ (Fin n)} (hψ : EmbeddedFormula.OnlyAdom ψ)
    {a : Atom (Structured.RatCell σ n N)}
    (ha : AtomOccurs (IndexedAtom.arith a) (expandedFO ψ N)) :
    eraseArithmeticVariables a ∈ arithmeticSkeletons ψ := by
  exact arith_occurs_expand_skeleton_mem
    (occurrenceCellSlot (σ := σ) (n := n) (N := N)) hψ
    (integerEnvironmentRef (σ := σ) (N := N)) ha

end RV.Extensions.UniformTC0.LIA
