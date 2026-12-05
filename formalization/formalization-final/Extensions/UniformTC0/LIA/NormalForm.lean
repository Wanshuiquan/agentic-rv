module

public import Extensions.UniformTC0.LIA.Syntax

@[expose] public section

/-!
# A Presburger normalization boundary

The target atoms are the usual input to Cooper-style elimination: one affine
inequality against zero, or divisibility of one affine term by a fixed positive
modulus.  This normalization is semantic and remains entirely over `ℤ`.
-/

namespace RV.Extensions.UniformTC0.LIA

namespace Affine

def sub {V : Type u} (p q : Affine V) : Affine V := .add p (.neg q)

@[simp] theorem eval_sub {V : Type u} (ν : V → Int) (p q : Affine V) :
    (sub p q).eval ν = p.eval ν - q.eval ν := by
  simp [sub, eval, sub_eq_add_neg]

end Affine

/-- Atoms used by standard Presburger quantifier elimination. -/
inductive CoreAtom (V : Type u) : Type u where
  | leZero : Affine V → CoreAtom V
  | dvdZero (modulus : Nat) (positive : 0 < modulus) : Affine V → CoreAtom V

namespace CoreAtom

def eval {V : Type u} (ν : V → Int) : CoreAtom V → Prop
  | .leZero p => p.eval ν ≤ 0
  | .dvdZero m _ p => (m : Int) ∣ p.eval ν

def rename {V : Type u} {W : Type v} (f : V → W) : CoreAtom V → CoreAtom W
  | .leZero p => .leZero (p.rename f)
  | .dvdZero m hm p => .dvdZero m hm (p.rename f)

@[simp] theorem eval_rename {V : Type u} {W : Type v} (f : V → W)
    (ν : W → Int) (a : CoreAtom V) :
    eval ν (rename f a) ↔ eval (fun x => ν (f x)) a := by
  cases a <;> simp [eval, rename]

end CoreAtom

/-- Boolean closure and integer quantification over normalized atoms. -/
inductive CoreFormula : Type u → Type (u + 1) where
  | atom {V : Type u} : CoreAtom V → CoreFormula V
  | neg {V : Type u} : CoreFormula V → CoreFormula V
  | conj {V : Type u} : CoreFormula V → CoreFormula V → CoreFormula V
  | ex {V : Type u} : CoreFormula (Option V) → CoreFormula V

namespace CoreFormula

def sat {V : Type u} (ν : V → Int) : CoreFormula V → Prop
  | .atom a => a.eval ν
  | .neg φ => ¬ sat ν φ
  | .conj φ ψ => sat ν φ ∧ sat ν ψ
  | .ex φ => ∃ z : Int, sat (extendInt ν z) φ

end CoreFormula

/-- Normalize comparisons and residues without changing the integer domain. -/
def normalizeAtom {V : Type u} : Atom V → CoreFormula V
  | .eq p q =>
      .conj (.atom (.leZero (p.sub q))) (.atom (.leZero (q.sub p)))
  | .le p q => .atom (.leZero (p.sub q))
  | .lt p q =>
      .atom (.leZero ((Affine.add p (.const 1)).sub q))
  | .congr c =>
      .atom (.dvdZero c.modulus c.positive (c.term.sub (.const c.residue)))

theorem normalizeAtom_correct {V : Type u} (ν : V → Int) (a : Atom V) :
    CoreFormula.sat ν (normalizeAtom a) ↔ a.eval ν := by
  cases a with
  | eq p q =>
      simp only [normalizeAtom, CoreFormula.sat, CoreAtom.eval, Affine.eval_sub,
        Atom.eval]
      omega
  | le p q =>
      simp only [normalizeAtom, CoreFormula.sat, CoreAtom.eval, Affine.eval_sub,
        Atom.eval]
      omega
  | lt p q =>
      simp only [normalizeAtom, CoreFormula.sat, CoreAtom.eval, Affine.eval_sub,
        Affine.eval, Atom.eval]
      omega
  | congr c =>
      simp [normalizeAtom, CoreFormula.sat, CoreAtom.eval, Atom.eval,
        Congruence.eval, Affine.eval]

def normalize {V : Type u} : Formula V → CoreFormula V
  | .atom a => normalizeAtom a
  | .neg φ => .neg (normalize φ)
  | .conj φ ψ => .conj (normalize φ) (normalize ψ)
  | .ex φ => .ex (normalize φ)

theorem normalize_correct {V : Type u} (ν : V → Int) (φ : Formula V) :
    CoreFormula.sat ν (normalize φ) ↔ Formula.sat ν φ := by
  induction φ with
  | atom a => exact normalizeAtom_correct ν a
  | neg φ ih => exact not_congr (ih ν)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ ν) (ihψ ν)
  | ex φ ih => exact exists_congr (fun z => ih (extendInt ν z))

end RV.Extensions.UniformTC0.LIA
