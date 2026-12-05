module

public import Logic

@[expose] public section

/-!
# Integer linear arithmetic syntax

This file deliberately defines a separate integer semantics.  The existing
`RV.FOFormula` quantifier ranges over `ℝ`, so it cannot serve as the semantics
of Presburger arithmetic.

Coefficients, constants, and congruence moduli are syntax.  Consequently they
are fixed when a formula is fixed, as required by the fixed-formula data
complexity question.
-/

namespace RV.Extensions.UniformTC0.LIA

/-- Linear integer terms.  There is no constructor multiplying two terms. -/
inductive Affine (V : Type u) : Type u where
  | const : Int → Affine V
  | var : V → Affine V
  | add : Affine V → Affine V → Affine V
  | neg : Affine V → Affine V
  | smul : Int → Affine V → Affine V

namespace Affine

def eval {V : Type u} (ν : V → Int) : Affine V → Int
  | .const z => z
  | .var v => ν v
  | .add p q => eval ν p + eval ν q
  | .neg p => -eval ν p
  | .smul a p => a * eval ν p

def rename {V : Type u} {W : Type v} (f : V → W) : Affine V → Affine W
  | .const z => .const z
  | .var x => .var (f x)
  | .add p q => .add (rename f p) (rename f q)
  | .neg p => .neg (rename f p)
  | .smul a p => .smul a (rename f p)

@[simp] theorem eval_rename {V : Type u} {W : Type v} (f : V → W)
    (ν : W → Int) (p : Affine V) :
    eval ν (rename f p) = eval (fun x => ν (f x)) p := by
  induction p <;> simp_all [eval, rename]

/-- Interpret an integer affine term as the corresponding real polynomial.
This is only an atom-level bridge; it does not change an integer quantifier
into a real quantifier. -/
def toReal {V : Type} : Affine V → RV.Poly V
  | .const z => .const z
  | .var v => .var v
  | .add p q => .add (toReal p) (toReal q)
  | .neg p => .sub (.const 0) (toReal p)
  | .smul a p => .mul (.const a) (toReal p)

@[simp] theorem eval_toReal {V : Type} (ν : V → Int) (p : Affine V) :
    RV.Poly.eval (fun v => (ν v : Real)) p.toReal = (p.eval ν : Real) := by
  induction p with
  | const z => simp [toReal, eval, RV.Poly.eval, Rat.cast_intCast]
  | var v => rfl
  | add p q ihp ihq =>
      simp [toReal, eval, RV.Poly.eval, ihp, ihq, Int.cast_add]
  | neg p ih =>
      simp [toReal, eval, RV.Poly.eval, ih, Int.cast_neg, zero_sub]
  | smul a p ih =>
      simp [toReal, eval, RV.Poly.eval, ih, Int.cast_mul, Rat.cast_intCast]

end Affine

/-- A congruence predicate with a genuine positive, fixed modulus. -/
structure Congruence (V : Type u) where
  modulus : Nat
  positive : 0 < modulus
  residue : Int
  term : Affine V

namespace Congruence

def eval {V : Type u} (ν : V → Int) (c : Congruence V) : Prop :=
  (c.modulus : Int) ∣ c.term.eval ν - c.residue

def rename {V : Type u} {W : Type v} (f : V → W)
    (c : Congruence V) : Congruence W where
  modulus := c.modulus
  positive := c.positive
  residue := c.residue
  term := c.term.rename f

@[simp] theorem eval_rename {V : Type u} {W : Type v} (f : V → W)
    (ν : W → Int) (c : Congruence V) :
    (c.rename f).eval ν ↔ c.eval (fun x => ν (f x)) := by
  simp [eval, rename]

end Congruence

/-- Presburger atoms: comparisons of affine terms and fixed congruences. -/
inductive Atom (V : Type u) : Type u where
  | eq : Affine V → Affine V → Atom V
  | le : Affine V → Affine V → Atom V
  | lt : Affine V → Affine V → Atom V
  | congr : Congruence V → Atom V

namespace Atom

def eval {V : Type u} (ν : V → Int) : Atom V → Prop
  | .eq p q => p.eval ν = q.eval ν
  | .le p q => p.eval ν ≤ q.eval ν
  | .lt p q => p.eval ν < q.eval ν
  | .congr c => c.eval ν

def rename {V : Type u} {W : Type v} (f : V → W) : Atom V → Atom W
  | .eq p q => .eq (p.rename f) (q.rename f)
  | .le p q => .le (p.rename f) (q.rename f)
  | .lt p q => .lt (p.rename f) (q.rename f)
  | .congr c => .congr (c.rename f)

@[simp] theorem eval_rename {V : Type u} {W : Type v} (f : V → W)
    (ν : W → Int) (a : Atom V) :
    eval ν (rename f a) ↔ eval (fun x => ν (f x)) a := by
  cases a <;> simp [eval, rename]

/-- The real-arithmetic image of the comparison fragment.  Congruence has no
image in the ordered-ring atom language and therefore returns `none`. -/
def toReal? {V : Type} : Atom V → Option (RV.ArithAtom V)
  | .eq p q => some (.eq p.toReal q.toReal)
  | .le p q => some (.le p.toReal q.toReal)
  | .lt p q => some (.lt p.toReal q.toReal)
  | .congr _ => none

theorem toReal?_sound {V : Type} (ν : V → Int) (a : Atom V)
    (b : RV.ArithAtom V) (h : a.toReal? = some b) :
    RV.ArithAtom.eval (fun v => (ν v : Real)) b ↔ a.eval ν := by
  cases a with
  | eq p q =>
      simp only [toReal?, Option.some.injEq] at h
      subst b
      simp [RV.ArithAtom.eval, eval]
  | le p q =>
      simp only [toReal?, Option.some.injEq] at h
      subst b
      simp [RV.ArithAtom.eval, eval]
  | lt p q =>
      simp only [toReal?, Option.some.injEq] at h
      subst b
      simp [RV.ArithAtom.eval, eval]
  | congr c => simp [toReal?] at h

end Atom

/-- Capture-safe extension of an integer valuation. -/
def extendInt {V : Type u} (ν : V → Int) (a : Int) : Option V → Int
  | none => a
  | some v => ν v

@[simp] theorem extendInt_none {V : Type u} (ν : V → Int) (a : Int) :
    extendInt ν a none = a := rfl

@[simp] theorem extendInt_some {V : Type u} (ν : V → Int) (a : Int) (v : V) :
    extendInt ν a (some v) = ν v := rfl

/-- First-order Presburger formulas.  Every unrestricted witness is an
integer, unlike `RV.FOFormula.ex`, whose witness is real. -/
inductive Formula : Type u → Type (u + 1) where
  | atom {V : Type u} : Atom V → Formula V
  | neg {V : Type u} : Formula V → Formula V
  | conj {V : Type u} : Formula V → Formula V → Formula V
  | ex {V : Type u} : Formula (Option V) → Formula V

namespace Formula

def rename {V : Type u} {W : Type v} (f : V → W) : Formula V → Formula W
  | .atom a => .atom (a.rename f)
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (Option.map f) φ)

def sat {V : Type u} (ν : V → Int) : Formula V → Prop
  | .atom a => a.eval ν
  | .neg φ => ¬ sat ν φ
  | .conj φ ψ => sat ν φ ∧ sat ν ψ
  | .ex φ => ∃ a : Int, sat (extendInt ν a) φ

def or {V : Type u} (φ ψ : Formula V) : Formula V :=
  .neg (.conj (.neg φ) (.neg ψ))

def all {V : Type u} (φ : Formula (Option V)) : Formula V :=
  .neg (.ex (.neg φ))

theorem sat_rename {V : Type u} {W : Type v} (f : V → W)
    (ν : W → Int) (φ : Formula V) :
    sat ν (rename f φ) ↔ sat (fun x => ν (f x)) φ := by
  induction φ generalizing W with
  | atom a => exact Atom.eval_rename f ν a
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

theorem sat_all {V : Type u} (ν : V → Int) (φ : Formula (Option V)) :
    sat ν (all φ) ↔ ∀ a : Int, sat (extendInt ν a) φ := by
  simp [all, sat]

end Formula

end RV.Extensions.UniformTC0.LIA
