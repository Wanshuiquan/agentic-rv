module

public import Extensions.Structured.ArithmeticAtoms

@[expose] public section

namespace RV.Extensions.Structured

open Arithmetic

namespace Arithmetic.NatExpr

/-- Renaming natural expressions is functorial. -/
@[simp] theorem rename_comp {U V W : Type} (g : V → W) (f : U → V)
    (e : NatExpr U) :
    rename g (rename f e) = rename (fun u => g (f u)) e := by
  induction e <;> simp_all [rename]

end Arithmetic.NatExpr

/-- Polynomial renaming is functorial. -/
@[simp] theorem poly_rename_comp {U V W : Type} (g : V → W) (f : U → V)
    (p : Poly U) :
    Poly.rename g (Poly.rename f p) = Poly.rename (fun u => g (f u)) p := by
  induction p <;> simp_all [Poly.rename]

/-- Arithmetic-atom renaming is functorial. -/
@[simp] theorem arithAtom_rename_comp {U V W : Type} (g : V → W) (f : U → V)
    (a : ArithAtom U) :
    ArithAtom.rename g (ArithAtom.rename f a) =
      ArithAtom.rename (fun u => g (f u)) a := by
  cases a <;> simp [ArithAtom.rename, poly_rename_comp]

namespace Arithmetic.RationalExpression

/-- Rename all variables in the three natural components. -/
def rename {V W : Type} (f : V → W) (e : RationalExpression V) :
    RationalExpression W :=
  ⟨NatExpr.rename (fun vc => (f vc.1, vc.2)) e.positive,
   NatExpr.rename (fun vc => (f vc.1, vc.2)) e.negative,
   NatExpr.rename (fun vc => (f vc.1, vc.2)) e.denominator⟩

@[simp] theorem rename_inputVariable {V W : Type} (f : V → W) (v : V) :
    rename f (inputVariable v) = inputVariable (f v) := by
  rfl

@[simp] theorem rename_constant {V W : Type} (f : V → W) (q : ℚ) :
    rename f (constant q : RationalExpression V) = constant q := by
  rfl

@[simp] theorem rename_add {V W : Type} (f : V → W)
    (a b : RationalExpression V) :
    rename f (add a b) = add (rename f a) (rename f b) := by
  cases a; cases b
  simp [rename, add, NatExpr.rename, NatExpr.rename_comp]

@[simp] theorem rename_negate {V W : Type} (f : V → W)
    (a : RationalExpression V) :
    rename f (negate a) = negate (rename f a) := by
  cases a
  rfl

@[simp] theorem rename_mul {V W : Type} (f : V → W)
    (a b : RationalExpression V) :
    rename f (mul a b) = mul (rename f a) (rename f b) := by
  cases a; cases b
  simp [rename, mul, NatExpr.rename, NatExpr.rename_comp]

/-- Rational lowering commutes with variable renaming. -/
@[simp] theorem lower_rename {V W : Type} (f : V → W) (p : Poly V) :
    lower (Poly.rename f p) = rename f (lower p) := by
  induction p <;> simp_all [Poly.rename, lower]

@[simp] theorem crossLeft_rename {V W : Type} (f : V → W)
    (a b : RationalExpression V) :
    crossLeft (rename f a) (rename f b) =
      NatExpr.rename (fun vc => (f vc.1, vc.2)) (crossLeft a b) := by
  cases a; cases b
  simp [crossLeft, rename, NatExpr.rename, NatExpr.rename_comp]

@[simp] theorem crossRight_rename {V W : Type} (f : V → W)
    (a b : RationalExpression V) :
    crossRight (rename f a) (rename f b) =
      NatExpr.rename (fun vc => (f vc.1, vc.2)) (crossRight a b) := by
  simp [crossRight, crossLeft_rename]

end Arithmetic.RationalExpression

/-- The induced map on the three natural components of every variable. -/
def numericRename {m n : Nat} (f : Fin m → Fin n) : Fin (m*3) → Fin (n*3) :=
  fun i =>
    let vc : Fin m × Fin 3 := finProdFinEquiv.symm i
    finProdFinEquiv (f vc.1, vc.2)

@[simp] theorem numericRename_numericVariable {m n : Nat} (f : Fin m → Fin n)
    (v : Fin m) (c : NumericComponent) :
    numericRename f (numericVariable (v,c)) = numericVariable (f v,c) := by
  simp [numericRename, numericVariable]

/-- Coding the three components commutes with a variable renaming. -/
theorem codedExpression_rename {m n : Nat} (f : Fin m → Fin n)
    (e : NatExpr (Fin m × NumericComponent)) :
    codedExpression (NatExpr.rename (fun vc => (f vc.1,vc.2)) e) =
      NatExpr.rename (numericRename f) (codedExpression e) := by
  simp only [codedExpression, NatExpr.rename_comp]
  congr 2
  funext ⟨v,c⟩
  exact (numericRename_numericVariable f v c).symm

private theorem polynomialLeft_width_rename {m n : Nat} (f : Fin m → Fin n)
    (p q : Poly (Fin m)) (N : Nat) :
    (polynomialLeft (Poly.rename f p) (Poly.rename f q)).width N =
      (polynomialLeft p q).width N := by
  unfold polynomialLeft
  rw [RationalExpression.lower_rename, RationalExpression.lower_rename,
    RationalExpression.crossLeft_rename, codedExpression_rename]
  exact NatCircuitFamily.compile_width_rename (numericRename f) _ N

private theorem polynomialRight_width_rename {m n : Nat} (f : Fin m → Fin n)
    (p q : Poly (Fin m)) (N : Nat) :
    (polynomialRight (Poly.rename f p) (Poly.rename f q)).width N =
      (polynomialRight p q).width N := by
  unfold polynomialRight
  rw [RationalExpression.lower_rename, RationalExpression.lower_rename,
    RationalExpression.crossRight_rename, codedExpression_rename]
  exact NatCircuitFamily.compile_width_rename (numericRename f) _ N

private theorem polynomialLeft_depth_rename {m n : Nat} (f : Fin m → Fin n)
    (p q : Poly (Fin m)) :
    (polynomialLeft (Poly.rename f p) (Poly.rename f q)).depthBound =
      (polynomialLeft p q).depthBound := by
  unfold polynomialLeft
  rw [RationalExpression.lower_rename, RationalExpression.lower_rename,
    RationalExpression.crossLeft_rename, codedExpression_rename]
  exact NatCircuitFamily.compile_depth_rename (numericRename f) _

private theorem polynomialRight_depth_rename {m n : Nat} (f : Fin m → Fin n)
    (p q : Poly (Fin m)) :
    (polynomialRight (Poly.rename f p) (Poly.rename f q)).depthBound =
      (polynomialRight p q).depthBound := by
  unfold polynomialRight
  rw [RationalExpression.lower_rename, RationalExpression.lower_rename,
    RationalExpression.crossRight_rename, codedExpression_rename]
  exact NatCircuitFamily.compile_depth_rename (numericRename f) _

private theorem polynomialLeft_size_rename {m n : Nat} (f : Fin m → Fin n)
    (p q : Poly (Fin m)) (N : Nat) :
    (polynomialLeft (Poly.rename f p) (Poly.rename f q)).sizeBound N =
      (polynomialLeft p q).sizeBound N := by
  unfold polynomialLeft
  rw [RationalExpression.lower_rename, RationalExpression.lower_rename,
    RationalExpression.crossLeft_rename, codedExpression_rename]
  exact NatCircuitFamily.compile_sizeBound_rename (numericRename f) _ N

private theorem polynomialRight_size_rename {m n : Nat} (f : Fin m → Fin n)
    (p q : Poly (Fin m)) (N : Nat) :
    (polynomialRight (Poly.rename f p) (Poly.rename f q)).sizeBound N =
      (polynomialRight p q).sizeBound N := by
  unfold polynomialRight
  rw [RationalExpression.lower_rename, RationalExpression.lower_rename,
    RationalExpression.crossRight_rename, codedExpression_rename]
  exact NatCircuitFamily.compile_sizeBound_rename (numericRename f) _ N

/-- Atom-family depth depends only on the arithmetic syntax, not variable names. -/
theorem atomFamily_depth_rename {m n : Nat} (f : Fin m → Fin n)
    (a : ArithAtom (Fin m)) :
    (atomFamily (ArithAtom.rename f a)).depthBound = (atomFamily a).depthBound := by
  cases a <;> simp only [ArithAtom.rename, atomFamily, NatCircuitFamily.eq,
    NatCircuitFamily.lt, NatPredicateCircuitFamily.not, NatCircuitFamily.le]
  all_goals simp only [polynomialLeft_depth_rename, polynomialRight_depth_rename]

/-- Atom-family size bounds depend only on syntax, not variable names. -/
theorem atomFamily_sizeBound_rename {m n : Nat} (f : Fin m → Fin n)
    (a : ArithAtom (Fin m)) (N : Nat) :
    (atomFamily (ArithAtom.rename f a)).sizeBound N = (atomFamily a).sizeBound N := by
  cases a <;> simp only [ArithAtom.rename, atomFamily, NatCircuitFamily.eq,
    NatCircuitFamily.lt, NatPredicateCircuitFamily.not, NatCircuitFamily.le]
  all_goals simp only [polynomialLeft_width_rename, polynomialRight_width_rename,
    polynomialLeft_size_rename, polynomialRight_size_rename]

/-- Compile a natural expression over an arbitrary finite variable type. -/
noncomputable def finiteExpressionFamily {V : Type} [Fintype V] (e : NatExpr V) :
    NatCircuitFamily (Fintype.card V) :=
  NatCircuitFamily.compile (NatExpr.rename (Fintype.equivFin V) e)

/-- Erase the variable names of a finite natural expression. -/
noncomputable def expressionSkeleton {V : Type} [Fintype V] (e : NatExpr V) :
    NatExpr (Fin 1) :=
  NatExpr.rename (fun _ => (0 : Fin 1))
    (NatExpr.rename (Fintype.equivFin V) e)

@[simp] theorem finiteExpressionFamily_semantics {V : Type} [Fintype V]
    (e : NatExpr V) (env : Fin (Fintype.card V) → Nat) :
    (finiteExpressionFamily e).semantics env =
      NatExpr.eval (fun v => env (Fintype.equivFin V v)) e := by
  simp [finiteExpressionFamily, NatCircuitFamily.compile_semantics,
    NatExpr.eval_rename]

/-- A finite expression and its one-variable skeleton have identical width. -/
theorem finiteExpressionFamily_width_skeleton {V : Type} [Fintype V]
    (e : NatExpr V) (N : Nat) :
    (finiteExpressionFamily e).width N =
      (NatCircuitFamily.compile (expressionSkeleton e)).width N := by
  symm
  exact NatCircuitFamily.compile_width_rename (fun _ => (0 : Fin 1)) _ N

/-- A finite expression and its one-variable skeleton have identical depth. -/
theorem finiteExpressionFamily_depth_skeleton {V : Type} [Fintype V]
    (e : NatExpr V) :
    (finiteExpressionFamily e).depthBound =
      (NatCircuitFamily.compile (expressionSkeleton e)).depthBound := by
  symm
  exact NatCircuitFamily.compile_depth_rename (fun _ => (0 : Fin 1)) _

/-- A finite expression and its one-variable skeleton have identical size bounds. -/
theorem finiteExpressionFamily_sizeBound_skeleton {V : Type} [Fintype V]
    (e : NatExpr V) (N : Nat) :
    (finiteExpressionFamily e).sizeBound N =
      (NatCircuitFamily.compile (expressionSkeleton e)).sizeBound N := by
  symm
  exact NatCircuitFamily.compile_sizeBound_rename (fun _ => (0 : Fin 1)) _ N

/-- Compile an atom over any finite variable type by choosing its canonical
finite enumeration. -/
noncomputable def finiteAtomFamily {V : Type} [Fintype V] (a : ArithAtom V) :
    NatPredicateCircuitFamily (Fintype.card V * 3) :=
  atomFamily (ArithAtom.rename (Fintype.equivFin V) a)

/-- Erase all variable names after canonical finite enumeration. -/
noncomputable def atomSkeleton {V : Type} [Fintype V] (a : ArithAtom V) :
    ArithAtom (Fin 1) :=
  ArithAtom.rename (fun _ => (0 : Fin 1)) a

/-- Every finite atom has the depth budget of its one-variable skeleton. -/
theorem finiteAtomFamily_depth_skeleton {V : Type} [Fintype V]
    (a : ArithAtom V) :
    (finiteAtomFamily a).depthBound = (atomFamily (atomSkeleton a)).depthBound := by
  symm
  simpa [finiteAtomFamily, atomSkeleton, arithAtom_rename_comp] using
    atomFamily_depth_rename (fun _ => (0 : Fin 1))
      (ArithAtom.rename (Fintype.equivFin V) a)

/-- Every finite atom has the per-bit size budget of its one-variable skeleton. -/
theorem finiteAtomFamily_sizeBound_skeleton {V : Type} [Fintype V]
    (a : ArithAtom V) (N : Nat) :
    (finiteAtomFamily a).sizeBound N = (atomFamily (atomSkeleton a)).sizeBound N := by
  symm
  simpa [finiteAtomFamily, atomSkeleton, arithAtom_rename_comp] using
    atomFamily_sizeBound_rename (fun _ => (0 : Fin 1))
      (ArithAtom.rename (Fintype.equivFin V) a) N

/-- Compile an arithmetic atom over an arbitrary finite variable type to
ordinary fixed-input wires. -/
noncomputable def finiteCompileAtom {σ : Vocabulary} {n N : Nat}
    {V : Type} [Fintype V] (a : ArithAtom V)
    (ρ : V → ValueRef σ n N) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  compileAtom (ArithAtom.rename (Fintype.equivFin V) a)
    (fun i => ρ ((Fintype.equivFin V).symm i))

/-- Exact correctness of the concrete arbitrary-finite atom compiler. -/
theorem finiteCompileAtom_correct {σ : Vocabulary} {n N : Nat}
    {V : Type} [Fintype V] (a : ArithAtom V)
    (ρ : V → ValueRef σ n N) (x : FixedInput σ n N) (h : x.Valid) :
    (finiteCompileAtom a ρ).eval x.wireBits = true ↔
      ArithAtom.eval (fun v => x.refValue (ρ v)) a := by
  rw [finiteCompileAtom, compileAtom_correct _ _ x h]
  have hr := ArithAtom.eval_rename (Fintype.equivFin V)
    (fun i => x.refValue (ρ ((Fintype.equivFin V).symm i))) a
  simpa using hr

/-- Concrete leaf depth is controlled by the variable-erased skeleton. -/
theorem depth_finiteCompileAtom_le {σ : Vocabulary} {n N : Nat}
    {V : Type} [Fintype V] (a : ArithAtom V)
    (ρ : V → ValueRef σ n N) :
    (finiteCompileAtom a ρ).depth ≤
      (atomFamily (atomSkeleton a)).depthBound + 4 := by
  have hd := depth_compileAtom_le
    (ArithAtom.rename (Fintype.equivFin V) a)
    (fun i => ρ ((Fintype.equivFin V).symm i))
  have heq := finiteAtomFamily_depth_skeleton a
  simp only [finiteAtomFamily] at heq
  rw [heq] at hd
  simpa only [finiteCompileAtom] using hd

/-- Concrete leaf size is controlled by the variable-erased skeleton. -/
theorem size_finiteCompileAtom_le {σ : Vocabulary} {n N : Nat}
    {V : Type} [Fintype V] (a : ArithAtom V)
    (ρ : V → ValueRef σ n N) :
    (finiteCompileAtom a ρ).size ≤
      (atomFamily (atomSkeleton a)).sizeBound N * (4 + 6*N) := by
  have hs := size_compileAtom_le
    (ArithAtom.rename (Fintype.equivFin V) a)
    (fun i => ρ ((Fintype.equivFin V).symm i))
  have heq := finiteAtomFamily_sizeBound_skeleton a N
  simp only [finiteAtomFamily] at heq
  rw [heq] at hs
  simpa only [finiteCompileAtom] using hs

/-- The concrete leaf-size budget is polynomial in the field width. -/
theorem finiteCompileAtom_size_poly {V : Type} [Fintype V]
    (a : ArithAtom V) :
    PolyBound (fun N =>
      (atomFamily (atomSkeleton a)).sizeBound N * (4 + 6*N)) :=
  compileAtom_size_poly (atomSkeleton a)

/-- Exact semantics of the arbitrary-finite-variable atom family. -/
theorem finiteAtomFamily_correct {V : Type} [Fintype V] (a : ArithAtom V)
    (ν : V → NatRat) (env : Fin (Fintype.card V * 3) → Nat)
    (h : ∀ v c, env (numericVariable (Fintype.equivFin V v,c)) =
      RationalExpression.environment ν (v,c)) :
    (finiteAtomFamily a).semantics env ↔
      ArithAtom.eval (fun v => (ν v).value) a := by
  let e := Fintype.equivFin V
  have hindexed : ∀ i c,
      env (numericVariable (i,c)) =
        RationalExpression.environment (fun j => ν (e.symm j)) (i,c) := by
    intro i c
    cases c with
    | positive =>
        simpa [e, RationalExpression.environment] using
          h (e.symm i) NumericComponent.positive
    | negative =>
        simpa [e, RationalExpression.environment] using
          h (e.symm i) NumericComponent.negative
    | denominator =>
        simpa [e, RationalExpression.environment] using
          h (e.symm i) NumericComponent.denominator
  have hc := atomFamily_correct (ArithAtom.rename e a)
    (fun i => ν (e.symm i)) env hindexed
  have hr := ArithAtom.eval_rename e (fun i => (ν (e.symm i)).value) a
  exact hc.trans (by simpa [e] using hr)

/-- The canonical variable erasure for atoms already indexed by `Fin m`. -/
def eraseAtomVariables {m : Nat} (a : ArithAtom (Fin m)) : ArithAtom (Fin 1) :=
  ArithAtom.rename (fun _ => (0 : Fin 1)) a

 theorem atomFamily_depth_erased {m : Nat} (a : ArithAtom (Fin m)) :
    (atomFamily a).depthBound = (atomFamily (eraseAtomVariables a)).depthBound := by
  symm
  exact atomFamily_depth_rename (fun _ => (0 : Fin 1)) a

 theorem atomFamily_sizeBound_erased {m : Nat} (a : ArithAtom (Fin m)) (N : Nat) :
    (atomFamily a).sizeBound N = (atomFamily (eraseAtomVariables a)).sizeBound N := by
  symm
  exact atomFamily_sizeBound_rename (fun _ => (0 : Fin 1)) a N

end RV.Extensions.Structured
