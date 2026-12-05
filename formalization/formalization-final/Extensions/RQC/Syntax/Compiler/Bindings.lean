module

public import Extensions.RQC.Syntax.Database

@[expose] public section

/-!
# Finite active-slot binders and disjunctions

This module closes a formula whose first variables are a fixed finite tuple of
named active-domain parameters. It also supplies the finite disjunction used
by the candidate compiler.
-/

namespace RV.Extensions.RQC.Syntax.Compiler

noncomputable section

variable {σ : Vocabulary}

/-- Insert the first named slot as the next bound variable and reindex the
remaining slots. -/
def slotHead {V : Type} (n : Nat) : Fin (n + 1) ⊕ V → Option (Fin n ⊕ V)
  | .inl i => Fin.cases none (fun j => some (.inl j)) i
  | .inr v => some (.inr v)

/-- Close all named slots with active-domain existential binders. -/
def bindActiveSlots {V : Type} :
    (n : Nat) → FOFormula σ (Fin n ⊕ V) → FOFormula σ V
  | 0, φ => φ.rename (Sum.elim Fin.elim0 id)
  | n + 1, φ =>
      bindActiveSlots n (.exAdom (φ.rename (slotHead n)))

/-- Finite disjunction, with false as the empty case. -/
def disjoin {V : Type} : List (FOFormula σ V) → FOFormula σ V
  | [] => FOFormula.falsity
  | φ :: formulas => FOFormula.or φ (disjoin formulas)

theorem onlyAdom_rename {V W : Type} (f : V → W)
    {φ : FOFormula σ V} (h : OnlyAdom φ) :
    OnlyAdom (φ.rename f) := by
  induction h generalizing W with
  | atom a => exact .atom _
  | rel r z xs => exact .rel _ _ _
  | time x => exact .time _
  | data x => exact .data _
  | neg h ih => exact .neg (ih f)
  | conj h k ih ik => exact .conj (ih f) (ik f)
  | exAdom h ih => exact .exAdom (ih (Option.map f))

theorem onlyAdom_or {V : Type} {φ ψ : FOFormula σ V}
    (hφ : OnlyAdom φ) (hψ : OnlyAdom ψ) :
    OnlyAdom (FOFormula.or φ ψ) :=
  .neg (.conj (.neg hφ) (.neg hψ))

theorem bindActiveSlots_onlyAdom {V : Type} (n : Nat)
    {φ : FOFormula σ (Fin n ⊕ V)} (hφ : OnlyAdom φ) :
    OnlyAdom (bindActiveSlots n φ) := by
  induction n with
  | zero =>
      exact onlyAdom_rename _ hφ
  | succ n ih =>
      exact ih (.exAdom (onlyAdom_rename (slotHead n) hφ))

theorem disjoin_onlyAdom {V : Type} (formulas : List (FOFormula σ V))
    (h : ∀ φ ∈ formulas, OnlyAdom φ) :
    OnlyAdom (disjoin formulas) := by
  induction formulas with
  | nil => exact .atom _
  | cons φ formulas ih =>
      exact onlyAdom_or (h φ (List.mem_cons_self))
        (ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)))

theorem sat_disjoin {V : Type} (M : EventSequence σ) (s : ℝ)
    (ν : V → ℝ) (formulas : List (FOFormula σ V)) :
    FOFormula.sat M s ν (disjoin formulas) ↔
      ∃ φ ∈ formulas, FOFormula.sat M s ν φ := by
  induction formulas with
  | nil =>
      simp [disjoin, FOFormula.falsity, FOFormula.sat, ArithAtom.eval, Poly.eval]
  | cons φ formulas ih =>
      simp only [disjoin, FOFormula.or, FOFormula.sat, ih]
      constructor
      · intro h
        by_cases hφ : FOFormula.sat M s ν φ
        · exact ⟨φ, List.mem_cons_self, hφ⟩
        · have htail : ∃ ψ ∈ formulas, FOFormula.sat M s ν ψ := by
            by_contra hnone
            exact h ⟨hφ, hnone⟩
          obtain ⟨ψ, hmem, hψ⟩ := htail
          exact ⟨ψ, List.mem_cons_of_mem _ hmem, hψ⟩
      · rintro ⟨ψ, hmem, hψ⟩ ⟨hφ, htail⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hφ hψ
        · exact htail ⟨ψ, hmem, hψ⟩

theorem slotZero_valuation {V : Type} (ν : V → ℝ) :
    (fun x : Fin 0 ⊕ V => ν (Sum.elim Fin.elim0 id x)) =
      Sum.elim Fin.elim0 ν := by
  funext x
  cases x with
  | inl i => exact Fin.elim0 i
  | inr v => rfl

theorem slotHead_valuation {V : Type} (n : Nat)
    (a : ℝ) (tail : Fin n → ℝ) (ν : V → ℝ) :
    (fun x => extend (Sum.elim tail ν) a (slotHead n x)) =
      Sum.elim (Fin.cons a tail) ν := by
  funext x
  cases x with
  | inl i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
  | inr v => rfl

theorem sat_bindActiveSlots {V : Type} (M : EventSequence σ) (s : ℝ)
    (n : Nat) (φ : FOFormula σ (Fin n ⊕ V)) (ν : V → ℝ) :
    FOFormula.sat M s ν (bindActiveSlots n φ) ↔
      ∃ a : Fin n → ℝ, (∀ i, a i ∈ M.activeDomain) ∧
        FOFormula.sat M s (Sum.elim a ν) φ := by
  induction n with
  | zero =>
      rw [bindActiveSlots, FOFormula.sat_rename, slotZero_valuation]
      constructor
      · intro h
        exact ⟨Fin.elim0, (fun i => Fin.elim0 i), h⟩
      · rintro ⟨a, _, h⟩
        have ha : a = (Fin.elim0 : Fin 0 → ℝ) := by
          funext i
          exact Fin.elim0 i
        subst a
        exact h
  | succ n ih =>
      rw [bindActiveSlots, ih]
      constructor
      · rintro ⟨tail, htail, a, ha, hφ⟩
        have hrename := (FOFormula.sat_rename M s φ (slotHead n)
          (extend (Sum.elim tail ν) a)).mp hφ
        rw [slotHead_valuation] at hrename
        exact ⟨Fin.cons a tail, (fun i => Fin.cases ha htail i), hrename⟩
      · rintro ⟨as, has, hφ⟩
        let a := as (0 : Fin (n + 1))
        let tail : Fin n → ℝ := fun i => as i.succ
        refine ⟨tail, (fun i => has i.succ), a, has 0, ?_⟩
        apply (FOFormula.sat_rename M s φ (slotHead n)
          (extend (Sum.elim tail ν) a)).mpr
        rw [slotHead_valuation]
        have hcons : Fin.cons a tail = as := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        simpa only [hcons] using hφ

end

end RV.Extensions.RQC.Syntax.Compiler

