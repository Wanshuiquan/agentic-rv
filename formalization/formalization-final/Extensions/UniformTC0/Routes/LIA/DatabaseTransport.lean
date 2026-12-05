module
public import Extensions.UniformTC0.Routes.LIA.FormulaDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.DatabaseTransport
open RV.Extensions Structured
open RV.Extensions.UniformTC0.LIA
open Formula RefEnvironmentMachine BoundedEnvironmentFamily
open ExplicitSlotSemantics
noncomputable section
variable {σ : Vocabulary} {n a b : Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

/-- Reuse the actual real database circuits on denominator-one inputs.
Integer arithmetic and congruences remain separate leaves. -/
def leaves (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (atom : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) → Atom V →
      Certified (n := n) order vars a b) : FormulaDescriptor.Leaves order n a b where
  atom := atom
  rel := R.rel
  time := R.time
  data := R.data

theorem correct (R : PolynomialFormulaDescriptor.Leaves order n a b)
    (hR : PolynomialFormulaDescriptor.Correct order a b R)
    (atom : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) → Atom V →
      Certified (n := n) order vars a b)
    (ha : ∀ {V : Type} {v : Nat} (vars : Fin v ≃ V) (p : Atom V)
      (s : Env σ n V) (x : FixedInput σ n (Layout.capacity s.level))
      (hx : IntegerInput.IntegerValid x) (bits : Fin (Layout.width σ n s.level) → Bool),
      Layout.Represents order x bits →
        (((atom vars p).family.source s).eval bits = true ↔
          p.eval (fun v => refInt x (s.value v)))) :
    FormulaDescriptor.Correct order a b (leaves order R atom) where
  atom := ha
  rel := by
    intro V v vars r z xs s x hx bits hr
    change ((R.rel vars r z xs).family.source s).eval bits = true ↔ _
    rw [hR.rel vars r z xs s bits,hr]
    change (PolynomialStructuredLeaf.leaf order
      (.rel r (s.value z) (fun i => s.value (xs i)))).eval x.wireBits = true ↔ _
    exact (PolynomialStructuredLeaf.eval_leaf order x hx.1
      (.rel r (s.value z) (fun i => s.value (xs i)))).trans
      (real_relation_iff x hx r (s.value z) (fun i => s.value (xs i)))
  time := by
    intro V v vars q s x hx bits hr
    change ((R.time vars q).family.source s).eval bits = true ↔ _
    rw [hR.time vars q s bits,hr]
    change (PolynomialStructuredLeaf.leaf order (.time (s.value q))).eval x.wireBits = true ↔ _
    exact (PolynomialStructuredLeaf.eval_leaf order x hx.1 (.time (s.value q))).trans
      (real_times_iff x hx (s.value q))
  data := by
    intro V v vars q s x hx bits hr
    change ((R.data vars q).family.source s).eval bits = true ↔ _
    rw [hR.data vars q s bits,hr]
    change (PolynomialStructuredLeaf.leaf order (.data (s.value q))).eval x.wireBits = true ↔ _
    exact (PolynomialStructuredLeaf.eval_leaf order x hx.1 (.data (s.value q))).trans
      (real_data_iff x hx (s.value q))

end
end RV.Extensions.UniformTC0.Routes.LIA.DatabaseTransport
