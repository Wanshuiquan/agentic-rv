module
public import Extensions.UniformTC0.Routes.Formula.PolynomialPackedCompiler

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
open RV.Extensions Structured Machines RefEnvironmentMachine Arithmetic RationalBundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

def Values.leftSide (x y : Values) := x.positive*y.denominator+y.negative*x.denominator
def Values.rightSide (x y : Values) := x.negative*y.denominator+y.positive*x.denominator

theorem old_equal_values {w : Nat} (F G : PolynomialSource.Packed w) (bits : Fin w → Bool) :
    (F.equal G).eval bits = true ↔
      (values F bits).leftSide (values G bits) = (values F bits).rightSide (values G bits) := by
  simp [PolynomialSource.Packed.equal,Bundle.equalAt,Word.eval_equal,
    Bundle.comparisonSidesAt,Word.value_add,Word.value_mulAt,values,Values.leftSide,Values.rightSide]
theorem old_less_values {w : Nat} (F G : PolynomialSource.Packed w) (bits : Fin w → Bool) :
    (F.less G).eval bits = true ↔
      (values F bits).leftSide (values G bits) < (values F bits).rightSide (values G bits) := by
  simp [PolynomialSource.Packed.less,Bundle.lessAt,Word.eval_less,
    Bundle.comparisonSidesAt,Word.value_add,Word.value_mulAt,values,Values.leftSide,Values.rightSide]

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def leftSide (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) :=
  O.add (product order vars O F G F.positive G.denominator)
    (product order vars O F G G.negative F.denominator)
def rightSide (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) :=
  O.add (product order vars O F G F.negative G.denominator)
    (product order vars O F G G.positive F.denominator)

theorem sides_values (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((leftSide order vars O F G).toWord order vars s).value bits =
      (values (toPacked order vars F s) bits).leftSide (values (toPacked order vars G s) bits) ∧
    ((rightSide order vars O F G).toWord order vars s).value bits =
      (values (toPacked order vars F s) bits).rightSide (values (toPacked order vars G s) bits) := by
  rcases fits_left order vars F G s with ⟨hfp,hfn,hfd⟩
  rcases fits_right order vars F G s with ⟨hgp,hgn,hgd⟩
  simp only [leftSide,rightSide,O.add_value,
    product_value order vars O F G F.positive G.denominator s bits hfp hgd,
    product_value order vars O F G G.negative F.denominator s bits hgn hfd,
    product_value order vars O F G F.negative G.denominator s bits hfn hgd,
    product_value order vars O F G G.positive F.denominator s bits hgp hfd]
  exact ⟨rfl,rfl⟩

def comparison (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (F G : Packed (n := n) order vars) (r : WordComparisonDescriptorQuery.Root) :
    BoundedEnvironmentFamily.Certified (n := n) order vars a b :=
  let L := leftSide order vars O F G
  let R := rightSide order vars O F G
  BoundedBitFamily.compare order vars L.bits R.bits r _ a b L.widthWitness
    L.widthBudget L.widthPolynomial L.width_le

theorem comparison_equal (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (F G : Packed (n := n) order vars) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((comparison order vars O a b F G .equal).family.source s).eval bits = true ↔
      (values (toPacked order vars F s) bits).leftSide (values (toPacked order vars G s) bits) =
      (values (toPacked order vars F s) bits).rightSide (values (toPacked order vars G s) bits) := by
  change ((WordComparisonPair.family order vars _ _ .equal _ a b _).source s).eval bits = true ↔ _
  rw [WordComparisonPair.source_pair]
  change (((leftSide order vars O F G).toWord order vars s).equal
    ((rightSide order vars O F G).toWord order vars s)).eval bits = true ↔ _
  rw [Word.eval_equal,(sides_values order vars O F G s bits).1,(sides_values order vars O F G s bits).2]

theorem comparison_less (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (F G : Packed (n := n) order vars) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((comparison order vars O a b F G .less).family.source s).eval bits = true ↔
      (values (toPacked order vars F s) bits).leftSide (values (toPacked order vars G s) bits) <
      (values (toPacked order vars F s) bits).rightSide (values (toPacked order vars G s) bits) := by
  change ((WordComparisonPair.family order vars _ _ .less _ a b _).source s).eval bits = true ↔ _
  rw [WordComparisonPair.source_pair]
  change (((leftSide order vars O F G).toWord order vars s).less
    ((rightSide order vars O F G).toWord order vars s)).eval bits = true ↔ _
  rw [Word.eval_less,(sides_values order vars O F G s bits).1,(sides_values order vars O F G s bits).2]
end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
