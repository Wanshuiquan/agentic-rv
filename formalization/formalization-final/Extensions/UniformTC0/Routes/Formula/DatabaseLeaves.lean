module

public import Extensions.UniformTC0.Routes.Formula.DatabaseRelationCorrect
public import Extensions.UniformTC0.Routes.Formula.PolynomialFormulaDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DatabaseLeaves

open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine ExplicitOccurrenceSlots BoundedEnvironmentFamily
open DatabaseFamily DatabaseRelationFamily DatabaseRelationCorrect
open PolynomialFormulaDescriptor

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}
variable {order : Fin (Fintype.card σ.Rel) ≃ σ.Rel} {a b : Nat}

/-- The arithmetic leaf is deliberately kept separate from the database
construction.  This lets the same actual relation/time/data families be reused
by the rational and integer formula front ends. -/
structure Atoms (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n a b : Nat) where
  atom {v : Nat} {V : Type} (vars : Fin v ≃ V) (p : ArithAtom V) :
    Certified (n := n) order vars a b

structure AtomsCorrect (A : Atoms order n a b) : Prop where
  atom : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (p : ArithAtom V)
    (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool),
    ((A.atom vars p).family.source s).eval bits =
      (PolynomialFormulaDescriptor.referenceSource order (.atom p) s).eval
        (Layout.project order bits)

/-- The equality circuit used by the concrete structured database leaves. -/
def rationalEqualityCircuit (k : Nat) :
    ValueRef σ n (Layout.capacity k) → ValueRef σ n (Layout.capacity k) →
      StructuredCircuit σ n (Layout.capacity k) :=
  PolynomialRationalEquality.equality

/-- Actual polynomial descriptor families for all four formula leaves. -/
def leaves (E : Equality order n a b) (A : Atoms order n a b) :
    PolynomialFormulaDescriptor.Leaves order n a b where
  atom := A.atom
  rel := relation E
  time := DatabaseFamily.time E
  data := DatabaseFamily.data E

/-- Package the independently compiled arithmetic atoms and database equality
family into the exact leaf contract consumed by the formula compiler. -/
theorem leaves_correct (E : Equality order n a b) (A : Atoms order n a b)
    (hE : EqualityCorrect E (rationalEqualityCircuit (σ := σ) (n := n)))
    (hA : AtomsCorrect A) :
    PolynomialFormulaDescriptor.Correct order a b (leaves E A) := by
  constructor
  · intro V v vars p s bits
    exact hA.atom vars p s bits
  · intro V v vars r z xs s bits
    change ((relation E vars r z xs).family.source s).eval bits =
      (Structured.relationLeaf
        (rationalEqualityCircuit (σ := σ) (n := n) s.level) r (s.value z)
        (fun k => s.value (xs k))).eval (Layout.project order bits)
    exact relation_correct E (rationalEqualityCircuit (σ := σ) (n := n)) hE
      vars r z xs s bits
  · intro V v vars x s bits
    change ((DatabaseFamily.time E vars x).family.source s).eval bits =
      (Structured.timeLeaf
        (rationalEqualityCircuit (σ := σ) (n := n) s.level) (s.value x)).eval
        (Layout.project order bits)
    exact DatabaseFamily.time_correct E
      (rationalEqualityCircuit (σ := σ) (n := n)) hE vars x s bits
  · intro V v vars x s bits
    change ((DatabaseFamily.data E vars x).family.source s).eval bits =
      (ExplicitRelationalLeaves.dataLeaf order
        (rationalEqualityCircuit (σ := σ) (n := n) s.level) (s.value x)).eval
        (Layout.project order bits)
    exact DatabaseFamily.data_correct E
      (rationalEqualityCircuit (σ := σ) (n := n)) hE vars x s bits

end
end RV.Extensions.UniformTC0.Routes.Formula.DatabaseLeaves
