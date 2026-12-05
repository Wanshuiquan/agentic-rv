module

public import Extensions.RQC.Substitution
public import Extensions.RQC.Arithmetic.RootDefinability

@[expose] public section

namespace RV.Extensions.RQC.Arithmetic

variable {σ : Vocabulary}

theorem pure_atLeastRootsBelow {V : Type} (p : Poly (Option V)) (j : Nat) :
    PureArithmetic (atLeastRootsBelow (σ := σ) p j) := by
  induction j generalizing V with
  | zero => exact .atom _
  | succ j ih => exact .ex (.conj (.atom _) (.conj (.atom _) (ih _)))

theorem pure_isJthRoot {V : Type} (p : Poly (Option V)) (j : Nat) :
    PureArithmetic (isJthRoot (σ := σ) p j) :=
  .conj (.atom _) (.conj (pure_atLeastRootsBelow p j)
    (.neg (pure_atLeastRootsBelow p (j + 1))))

theorem pure_missingJthRoot {V : Type} (p : Poly (Option V)) (j : Nat) :
    PureArithmetic (missingJthRoot (σ := σ) p j) :=
  .neg (.ex (pure_isJthRoot p j))

theorem pure_isDefaultJthRoot {V : Type} (p : Poly (Option V)) (j : Nat) :
    PureArithmetic (isDefaultJthRoot (σ := σ) p j) :=
  (pure_isJthRoot p j).or
    (.conj (.atom _) ((pure_missingJthRoot p j).rename some))

end RV.Extensions.RQC.Arithmetic
