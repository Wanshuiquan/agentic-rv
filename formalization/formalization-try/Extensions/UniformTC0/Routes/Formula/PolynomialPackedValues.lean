module
public import Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
open RV.Extensions Structured Machines RefEnvironmentMachine Arithmetic RationalBundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

@[ext] structure Values where
  positive : Nat
  negative : Nat
  denominator : Nat
  deriving DecidableEq

def Values.add (x y : Values) : Values :=
  ⟨x.positive*y.denominator+y.positive*x.denominator,
   x.negative*y.denominator+y.negative*x.denominator,x.denominator*y.denominator⟩
def Values.mul (x y : Values) : Values :=
  ⟨x.positive*y.positive+x.negative*y.negative,
   x.positive*y.negative+x.negative*y.positive,x.denominator*y.denominator⟩
def Values.neg (x : Values) : Values := ⟨x.negative,x.positive,x.denominator⟩
def values {w : Nat} (F : PolynomialSource.Packed w) (bits : Fin w → Bool) : Values :=
  ⟨F.bundle.positive.value bits,F.bundle.negative.value bits,F.bundle.denominator.value bits⟩

@[simp] theorem values_add {w} (F G : PolynomialSource.Packed w) (bits : Fin w → Bool) :
    values (F.add G) bits = (values F bits).add (values G bits) := by
  simp [values,PolynomialSource.Packed.add,Bundle.addAt,Word.value_add,Word.value_mulAt,Values.add]
@[simp] theorem values_mul {w} (F G : PolynomialSource.Packed w) (bits : Fin w → Bool) :
    values (F.mul G) bits = (values F bits).mul (values G bits) := by
  simp [values,PolynomialSource.Packed.mul,Bundle.mulAt,Word.value_add,Word.value_mulAt,Values.mul]
@[simp] theorem values_neg {w} (F : PolynomialSource.Packed w) (bits : Fin w → Bool) :
    values F.neg bits = (values F bits).neg := rfl

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

@[simp] theorem add_values (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    values (toPacked order vars (add order vars O F G) s) bits =
      (values (toPacked order vars F s) bits).add (values (toPacked order vars G s) bits) := by
  rcases fits_left order vars F G s with ⟨hfp,hfn,hfd⟩
  rcases fits_right order vars F G s with ⟨hgp,hgn,hgd⟩
  simp only [values,toPacked,add,Values.add]
  rw [O.add_value,O.add_value]
  simp only [product_value order vars O F G F.positive G.denominator s bits hfp hgd,
    product_value order vars O F G G.positive F.denominator s bits hgp hfd,
    product_value order vars O F G F.negative G.denominator s bits hfn hgd,
    product_value order vars O F G G.negative F.denominator s bits hgn hfd,
    product_value order vars O F G F.denominator G.denominator s bits hfd hgd]

@[simp] theorem mul_values (O : BoundedWordFamily.Operations (n := n) order vars)
    (F G : Packed (n := n) order vars) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    values (toPacked order vars (mul order vars O F G) s) bits =
      (values (toPacked order vars F s) bits).mul (values (toPacked order vars G s) bits) := by
  rcases fits_left order vars F G s with ⟨hfp,hfn,hfd⟩
  rcases fits_right order vars F G s with ⟨hgp,hgn,hgd⟩
  simp only [values,toPacked,mul,Values.mul]
  rw [O.add_value,O.add_value]
  simp only [product_value order vars O F G F.positive G.positive s bits hfp hgp,
    product_value order vars O F G F.negative G.negative s bits hfn hgn,
    product_value order vars O F G F.positive G.negative s bits hfp hgn,
    product_value order vars O F G F.negative G.positive s bits hfn hgp,
    product_value order vars O F G F.denominator G.denominator s bits hfd hgd]

@[simp] theorem neg_values (F : Packed (n := n) order vars) (s : Env σ n V)
    (bits : Fin (Layout.width σ n s.level) → Bool) :
    values (toPacked order vars (neg order vars F) s) bits =
      (values (toPacked order vars F s) bits).neg := rfl
end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialPackedFamily
