module

public import Extensions.UniformTC0.LIA.EliminationBoundary

@[expose] public section

/-!
# Embedded finite integer databases

This is a generalized finite relational instance over the integers.
Unrestricted witnesses range over `ℤ`; active-domain witnesses range over an
explicit finite set.  It is intentionally separate from `RV.EventSequence`,
whose payload and timestamp domain is `ℝ`; an exact integer event adapter is a
further obligation.

Literature RQC and arithmetic QE are separate ingredients in the intended
route.  No implication between the two formal obligations below is used or
proved here.
-/

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

/-- A generalized finite relational instance embedded in the integers.  Its
active domain may be a proper finite superset of the values that occur.  The
soundness fields ensure every value occurring in a true database atom is
active. -/
structure IntEventDatabase (σ : Vocabulary) where
  activeDomain : Finset Int
  times : Finset Int
  dataDomain : Finset Int
  holds : (r : σ.Rel) → Int → (Fin (σ.arity r) → Int) → Prop
  time_active : ∀ {z}, z ∈ times → z ∈ activeDomain
  data_active : ∀ {x}, x ∈ dataDomain → x ∈ activeDomain
  holds_active : ∀ {r z xs}, holds r z xs →
    z ∈ activeDomain ∧ ∀ i, xs i ∈ activeDomain

/-- Relational first-order formulas with genuine integer arithmetic and two
kinds of quantifier: unrestricted `ℤ` and finite active-domain. -/
inductive EmbeddedFormula (σ : Vocabulary) : Type u → Type (u + 1) where
  | atom {V : Type u} : Atom V → EmbeddedFormula σ V
  | rel {V : Type u} :
      (r : σ.Rel) → V → (Fin (σ.arity r) → V) → EmbeddedFormula σ V
  | time {V : Type u} : V → EmbeddedFormula σ V
  | data {V : Type u} : V → EmbeddedFormula σ V
  | neg {V : Type u} : EmbeddedFormula σ V → EmbeddedFormula σ V
  | conj {V : Type u} :
      EmbeddedFormula σ V → EmbeddedFormula σ V → EmbeddedFormula σ V
  | ex {V : Type u} : EmbeddedFormula σ (Option V) → EmbeddedFormula σ V
  | exAdom {V : Type u} : EmbeddedFormula σ (Option V) → EmbeddedFormula σ V

namespace EmbeddedFormula

variable {σ : Vocabulary}

def rename {V : Type u} {W : Type v} (f : V → W) :
    EmbeddedFormula σ V → EmbeddedFormula σ W
  | .atom a => .atom (a.rename f)
  | .rel r z xs => .rel r (f z) (fun i => f (xs i))
  | .time x => .time (f x)
  | .data x => .data (f x)
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (Option.map f) φ)
  | .exAdom φ => .exAdom (rename (Option.map f) φ)

def sat {V : Type u} (M : IntEventDatabase σ) (ν : V → Int) :
    EmbeddedFormula σ V → Prop
  | .atom a => a.eval ν
  | .rel r z xs => M.holds r (ν z) (fun i => ν (xs i))
  | .time x => ν x ∈ M.times
  | .data x => ν x ∈ M.dataDomain
  | .neg φ => ¬ sat M ν φ
  | .conj φ ψ => sat M ν φ ∧ sat M ν ψ
  | .ex φ => ∃ a : Int, sat M (extendInt ν a) φ
  | .exAdom φ => ∃ a : Int, a ∈ M.activeDomain ∧ sat M (extendInt ν a) φ

theorem sat_rename {V : Type u} {W : Type v} (f : V → W)
    (M : IntEventDatabase σ) (ν : W → Int) (φ : EmbeddedFormula σ V) :
    sat M ν (rename f φ) ↔ sat M (fun x => ν (f x)) φ := by
  induction φ generalizing W with
  | atom a => exact Atom.eval_rename f ν a
  | rel r z xs => rfl
  | time x => rfl
  | data x => rfl
  | neg φ ih => exact not_congr (ih f ν)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ f ν) (ihψ f ν)
  | ex φ ih =>
      simp only [rename, sat]
      apply exists_congr
      intro a
      rw [ih (Option.map f) (extendInt ν a)]
      have henv :
          (fun x => extendInt ν a (Option.map f x)) =
            extendInt (fun x => ν (f x)) a := by
        funext x
        cases x <;> rfl
      rw [henv]
  | exAdom φ ih =>
      simp only [rename, sat]
      apply exists_congr
      intro a
      apply and_congr Iff.rfl
      rw [ih (Option.map f) (extendInt ν a)]
      have henv :
          (fun x => extendInt ν a (Option.map f x)) =
            extendInt (fun x => ν (f x)) a := by
        funext x
        cases x <;> rfl
      rw [henv]

/-- The restricted-quantifier fragment has no unrestricted `.ex`. -/
inductive OnlyAdom : {V : Type u} → EmbeddedFormula σ V → Prop where
  | atom {V : Type u} (a : Atom V) : OnlyAdom (.atom a)
  | rel {V : Type u} (r : σ.Rel) (z : V) (xs : Fin (σ.arity r) → V) :
      OnlyAdom (.rel r z xs)
  | time {V : Type u} (x : V) : OnlyAdom (.time x)
  | data {V : Type u} (x : V) : OnlyAdom (.data x)
  | neg {V : Type u} {φ : EmbeddedFormula σ V} :
      OnlyAdom φ → OnlyAdom (.neg φ)
  | conj {V : Type u} {φ ψ : EmbeddedFormula σ V} :
      OnlyAdom φ → OnlyAdom ψ → OnlyAdom (.conj φ ψ)
  | exAdom {V : Type u} {φ : EmbeddedFormula σ (Option V)} :
      OnlyAdom φ → OnlyAdom (.exAdom φ)

end EmbeddedFormula

/-- A checked restricted-quantifier collapse result for one embedded formula. -/
structure RQResult {σ : Vocabulary} {V : Type u}
    (φ : EmbeddedFormula σ V) where
  output : EmbeddedFormula σ V
  onlyAdom : output.OnlyAdom
  correct : ∀ (M : IntEventDatabase σ) (ν : V → Int),
    EmbeddedFormula.sat M ν output ↔ EmbeddedFormula.sat M ν φ

/-- The embedded-model theorem still required for the integer route.  This is
not inhabited here and is not implied by `PresburgerQEObligation`. -/
def PresburgerRQCObligation : Prop :=
  ∀ {σ : Vocabulary} {V : Type} (φ : EmbeddedFormula σ V),
    Nonempty (RQResult φ)

end
end RV.Extensions.UniformTC0.LIA
