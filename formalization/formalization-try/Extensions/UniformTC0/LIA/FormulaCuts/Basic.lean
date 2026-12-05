module

public import Extensions.UniformTC0.LIA.AffineCuts
public import Extensions.UniformTC0.LIA.Embedded

@[expose] public section

namespace RV.Extensions.UniformTC0.LIA

noncomputable section

variable {σ : Vocabulary}

namespace Affine

def addOne {V : Type u} (p : Affine V) : Affine V := .add p (.const 1)

end Affine

/-- Interpret variables through a map which marks the distinguished variable
by `none` and names every residual variable by `some`. -/
def focusedEnv {W : Type u} {V : Type v} (ν : V → Int) (x : Int)
    (ρ : W → Option V) : W → Int :=
  fun w => extendInt ν x (ρ w)

/-- Under an active-domain binder, the new bound variable becomes a residual
variable while the old distinguished variable remains distinguished. -/
def liftFocus {W : Type u} {V : Type v} (ρ : W → Option V) :
    Option W → Option (Option V)
  | none => some none
  | some w => Option.map some (ρ w)

@[simp] theorem focusedEnv_liftFocus {W : Type u} {V : Type v}
    (ν : V → Int) (x a : Int) (ρ : W → Option V) :
    focusedEnv (extendInt ν a) x (liftFocus ρ) =
      extendInt (focusedEnv ν x ρ) a := by
  funext w
  cases w with
  | none => rfl
  | some w => cases h : ρ w <;> simp [focusedEnv, liftFocus, h]

namespace Atom

/-- All order cuts needed by an arithmetic atom after marking one variable as
distinguished. Congruences need residues but no order cuts. -/
def focusCuts {W : Type u} {V : Type v} (ν : V → Int)
    (ρ : W → Option V) : Atom W → Finset Int
  | .eq p q =>
      ((p.rename ρ).sub (q.rename ρ)).boundLeCuts ν ∪
      ((q.rename ρ).sub (p.rename ρ)).boundLeCuts ν
  | .le p q => ((p.rename ρ).sub (q.rename ρ)).boundLeCuts ν
  | .lt p q => (((p.rename ρ).sub (q.rename ρ)).addOne).boundLeCuts ν
  | .congr _ => ∅

/-- A period is common for an atom when it is divisible by the atom's fixed
congruence modulus. -/
def CommonPeriod (period : Int) : Atom W → Prop
  | .congr c => (c.modulus : Int) ∣ period
  | _ => True

theorem commonPeriod_rename {W : Type u} {U : Type v} (a : Atom W)
    (f : W → U) (period : Int) :
    (a.rename f).CommonPeriod period ↔ a.CommonPeriod period := by
  cases a <;> simp [CommonPeriod, Atom.rename, Congruence.rename]

end Atom

namespace EmbeddedFormula

/-- Every congruence modulus occurring in a formula divides `period`. -/
def CommonPeriod (period : Int) : EmbeddedFormula σ W → Prop
  | .atom a => a.CommonPeriod period
  | .rel _ _ _ | .time _ | .data _ => True
  | .neg φ => φ.CommonPeriod period
  | .conj φ ψ => φ.CommonPeriod period ∧ ψ.CommonPeriod period
  | .ex φ | .exAdom φ => φ.CommonPeriod period

/-- Explicit cuts for a restricted-quantifier formula. `ρ` tracks the
distinguished variable through arbitrarily many active-domain binders. -/
def focusCuts {W : Type u} {V : Type v} (M : IntEventDatabase σ)
    (ν : V → Int) (ρ : W → Option V) : EmbeddedFormula σ W → Finset Int
  | .atom a => a.focusCuts ν ρ
  | .rel _ _ _ => M.activeDomain
  | .time _ => M.activeDomain
  | .data _ => M.activeDomain
  | .neg φ => focusCuts M ν ρ φ
  | .conj φ ψ => focusCuts M ν ρ φ ∪ focusCuts M ν ρ ψ
  | .ex _ => ∅
  | .exAdom φ =>
      M.activeDomain.biUnion (fun a =>
        focusCuts M (extendInt ν a) (liftFocus ρ) φ)

/-- The actual cut set for a body whose distinguished variable is `none`. -/
def formulaCuts {V : Type u} {φ : EmbeddedFormula σ (Option V)}
    (_h : φ.OnlyAdom) (M : IntEventDatabase σ) (ν : V → Int) : Finset Int :=
  focusCuts M ν id φ

theorem sameCutOrder_mono {s t : Finset Int} {x y : Int}
    (hst : s ⊆ t) (h : SameCutOrder t x y) : SameCutOrder s x y := by
  intro k hk
  exact h k (hst hk)

theorem sameCutOrder_union_left {s t : Finset Int} {x y : Int}
    (h : SameCutOrder (s ∪ t) x y) : SameCutOrder s x y :=
  sameCutOrder_mono (Finset.subset_union_left) h

theorem sameCutOrder_union_right {s t : Finset Int} {x y : Int}
    (h : SameCutOrder (s ∪ t) x y) : SameCutOrder t x y :=
  sameCutOrder_mono (Finset.subset_union_right) h

theorem eq_of_mem_of_sameCutOrder {s : Finset Int} {x y : Int}
    (hx : x ∈ s) (h : SameCutOrder s x y) : y = x := by
  have heq := (h x hx).2
  exact heq.mp rfl

end EmbeddedFormula

end
end RV.Extensions.UniformTC0.LIA
