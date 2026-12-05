module
public import Extensions.UniformTC0.Routes.LIA.DatabaseTransport

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.AtomTransport
open RV.Extensions Structured
open RV.Extensions.UniformTC0.LIA
open Formula RefEnvironmentMachine BoundedEnvironmentFamily ExplicitSlotSemantics
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n a b : Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

/-- The remaining integer-specific arithmetic interface: fixed positive
moduli, applied to arbitrary fixed affine terms and runtime references. -/
structure CongruenceLeaves (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n a b : Nat) where
  family {V : Type} {v : Nat} (vars : Fin v ≃ V) (c : Congruence V) :
    Certified (n := n) order vars a b
  correct : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (c : Congruence V)
    (s : Env σ n V) (x : FixedInput σ n (Layout.capacity s.level))
    (hx : IntegerInput.IntegerValid x) (bits : Fin (Layout.width σ n s.level) → Bool),
    Layout.Represents order x bits →
      (((family vars c).family.source s).eval bits = true ↔
        c.eval (fun v => refInt x (s.value v)))

def atom (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (C : CongruenceLeaves order n a b) {V : Type} {v : Nat} (vars : Fin v ≃ V) :
    Atom V → Certified (n := n) order vars a b
  | .eq p q => R.atom vars (.eq p.toReal q.toReal)
  | .le p q => R.atom vars (.le p.toReal q.toReal)
  | .lt p q => R.atom vars (.lt p.toReal q.toReal)
  | .congr c => C.family vars c

private theorem comparison_correct (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (hR : PolynomialFormulaDescriptor.Correct order a b R)
    {V : Type} {v : Nat} (vars : Fin v ≃ V) (p : Atom V) (q : ArithAtom V)
    (he : p.toReal? = some q) (s : Env σ n V)
    (x : FixedInput σ n (Layout.capacity s.level)) (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n s.level) → Bool) (hr : Layout.Represents order x bits) :
    ((R.atom vars q).family.source s).eval bits = true ↔
      p.eval (fun v => refInt x (s.value v)) := by
  rw [hR.atom vars q s bits,hr]
  change (PolynomialStructuredLeaf.leaf order
    (.arith (ArithAtom.rename s.value q))).eval x.wireBits = true ↔ _
  rw [PolynomialStructuredLeaf.eval_leaf order x hx.1]
  change ArithAtom.eval x.refValue (ArithAtom.rename s.value q) ↔ _
  rw [ArithAtom.eval_rename]
  have heval : (fun v => x.refValue (s.value v)) =
      (fun v => (refInt x (s.value v) : Real)) := by
    funext v
    exact cast_refInt x hx (s.value v)
  rw [heval]
  exact Atom.toReal?_sound _ p q he

theorem atom_correct (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (hR : PolynomialFormulaDescriptor.Correct order a b R)
    (C : CongruenceLeaves order n a b) {V : Type} {v : Nat} (vars : Fin v ≃ V)
    (p : Atom V) (s : Env σ n V) (x : FixedInput σ n (Layout.capacity s.level))
    (hx : IntegerInput.IntegerValid x) (bits : Fin (Layout.width σ n s.level) → Bool)
    (hr : Layout.Represents order x bits) :
    (((atom order R C vars p).family.source s).eval bits = true ↔
      p.eval (fun v => refInt x (s.value v))) := by
  cases p with
  | eq p q => exact comparison_correct order R hR vars (.eq p q) _ rfl s x hx bits hr
  | le p q => exact comparison_correct order R hR vars (.le p q) _ rfl s x hx bits hr
  | lt p q => exact comparison_correct order R hR vars (.lt p q) _ rfl s x hx bits hr
  | congr c => exact C.correct vars c s x hx bits hr

def leaves (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (C : CongruenceLeaves order n a b) : FormulaDescriptor.Leaves order n a b :=
  DatabaseTransport.leaves order R (atom order R C)

theorem leaves_correct (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (hR : PolynomialFormulaDescriptor.Correct order a b R)
    (C : CongruenceLeaves order n a b) : FormulaDescriptor.Correct order a b (leaves order R C) :=
  DatabaseTransport.correct order R hR (atom order R C) (atom_correct order R hR C)

end
end RV.Extensions.UniformTC0.Routes.LIA.AtomTransport
