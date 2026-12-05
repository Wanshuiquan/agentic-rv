module
public import Extensions.UniformTC0.Routes.Formula.PolynomialPackedComparison
public import Extensions.UniformTC0.Routes.Formula.DatabaseLeaves

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialAtomFamily
open RV.Extensions Structured RefEnvironmentMachine Arithmetic PolynomialPackedFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)

def comparePoly (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (p q : Poly V) (r : WordComparisonDescriptorQuery.Root) :=
  comparison order vars O a b (compile order vars O a b p) (compile order vars O a b q) r

theorem comparePoly_equal (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (p q : Poly V) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((comparePoly order vars O a b p q .equal).family.source s).eval bits =
      ((PolynomialSource.compile (fun x => PolynomialSource.ofValueRef (s.value x)) (PolynomialSource.constant _) p).equal
       (PolynomialSource.compile (fun x => PolynomialSource.ofValueRef (s.value x)) (PolynomialSource.constant _) q)).eval
        (Layout.project order bits) := by
  apply Bool.eq_iff_iff.mpr
  rw [comparePoly,comparison_equal,old_equal_values,compile_values,compile_values]

theorem comparePoly_less (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (p q : Poly V) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((comparePoly order vars O a b p q .less).family.source s).eval bits =
      ((PolynomialSource.compile (fun x => PolynomialSource.ofValueRef (s.value x)) (PolynomialSource.constant _) p).less
       (PolynomialSource.compile (fun x => PolynomialSource.ofValueRef (s.value x)) (PolynomialSource.constant _) q)).eval
        (Layout.project order bits) := by
  apply Bool.eq_iff_iff.mpr
  rw [comparePoly,comparison_less,old_less_values,compile_values,compile_values]

def atom (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat) :
    ArithAtom V → BoundedEnvironmentFamily.Certified (n := n) order vars a b
  | .eq p q => comparePoly order vars O a b p q .equal
  | .ne p q => BoundedEnvironmentFamily.neg order vars a b (comparePoly order vars O a b p q .equal)
  | .lt p q => comparePoly order vars O a b p q .less
  | .le p q => BoundedEnvironmentFamily.neg order vars a b (comparePoly order vars O a b q p .less)
  | .gt p q => comparePoly order vars O a b q p .less
  | .ge p q => BoundedEnvironmentFamily.neg order vars a b (comparePoly order vars O a b p q .less)

theorem atom_correct (O : BoundedWordFamily.Operations (n := n) order vars) (a b : Nat)
    (p : ArithAtom V) (s : Env σ n V) (bits : Fin (Layout.width σ n s.level) → Bool) :
    ((atom order vars O a b p).family.source s).eval bits =
      (PolynomialSource.compileAtomConcrete (fun x => PolynomialSource.ofValueRef (s.value x)) p).eval
        (Layout.project order bits) := by
  cases p with
  | eq p q => exact comparePoly_equal order vars O a b p q s bits
  | lt p q => exact comparePoly_less order vars O a b p q s bits
  | gt p q => exact comparePoly_less order vars O a b q p s bits
  | ne p q =>
    change Bool.not _ = Bool.not _
    exact congrArg Bool.not (comparePoly_equal order vars O a b p q s bits)
  | le p q =>
    change Bool.not _ = Bool.not _
    exact congrArg Bool.not (comparePoly_less order vars O a b q p s bits)
  | ge p q =>
    change Bool.not _ = Bool.not _
    exact congrArg Bool.not (comparePoly_less order vars O a b p q s bits)

theorem compile_rename {X Y : Type} {w : Nat} (f : X → Y)
    (A : Y → PolynomialSource.Packed w) (C : ℚ → PolynomialSource.Packed w) (p : Poly X) :
    PolynomialSource.compile A C (Poly.rename f p) =
      PolynomialSource.compile (fun x => A (f x)) C p := by
  induction p <;> simp_all [Poly.rename,PolynomialSource.compile]

theorem compileAtom_rename {X Y : Type} {w : Nat} (f : X → Y)
    (A : Y → PolynomialSource.Packed w) (p : ArithAtom X) :
    PolynomialSource.compileAtomConcrete A (ArithAtom.rename f p) =
      PolynomialSource.compileAtomConcrete (fun x => A (f x)) p := by
  cases p <;> simp [ArithAtom.rename,PolynomialSource.compileAtomConcrete,
    PolynomialSource.compileAtom,compile_rename]

variable (Ops : {V : Type} → {v : Nat} → (vars : Fin v ≃ V) → BoundedWordFamily.Operations (n := n) order vars)

def atoms (a b : Nat) : DatabaseLeaves.Atoms order n a b where
  atom vars p := atom order vars (Ops vars) a b p

theorem atoms_correct (a b : Nat) : DatabaseLeaves.AtomsCorrect (atoms order Ops a b) := by
  constructor
  intro V v vars p s bits
  simpa only [atoms,PolynomialFormulaDescriptor.referenceSource,RealSourceDescriptor.describe,
    RealSourceDescriptor.realize,PolynomialStructuredLeaf.leaf,compileAtom_rename] using
    atom_correct order vars (Ops vars) a b p s bits

def equality (a b : Nat) : DatabaseFamily.Equality order n a b where
  equal vars x y := atom order vars (Ops vars) a b (.eq (.var x) (.var y))

theorem equality_correct (a b : Nat) :
    DatabaseFamily.EqualityCorrect (equality order Ops a b) (DatabaseLeaves.rationalEqualityCircuit (σ := σ) (n := n)) := by
  constructor
  intro v V vars x y s bits
  exact atom_correct order vars (Ops vars) a b (.eq (.var x) (.var y)) s bits

def leaves (a b : Nat) : PolynomialFormulaDescriptor.Leaves order n a b :=
  DatabaseLeaves.leaves (equality order Ops a b) (atoms order Ops a b)

theorem leaves_correct (a b : Nat) : PolynomialFormulaDescriptor.Correct order a b (leaves order Ops a b) :=
  DatabaseLeaves.leaves_correct _ _ (equality_correct order Ops a b) (atoms_correct order Ops a b)
end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialAtomFamily
