module

public import Extensions.RQC.Polynomial

@[expose] public section

/-!
# First-order definitions of ordered real roots

This file gives a genuine first-order definition of the zero-based `j`-th
distinct real root of a polynomial with parameters.  It uses only polynomial
atoms and a statically bounded number of unrestricted real quantifiers; it
does not add a root oracle or choose roots semantically.

This is deliberately not claimed to be quantifier-free.  Turning these
formulas, or arithmetic atoms evaluated at the roots they define, into
quantifier-free polynomial formulas is precisely the real-closed-field
quantifier-elimination step still required by restricted quantifier collapse.
DeepSeek Official Flash worker
`broker:deepseek-official-flash-ro-572a59b0e735c236:01a207e2-a194-7af2-aa67-50ed4bb33b16`
returned the `RootChain.congr`, lifted-evaluation, recursive `atLeast` proof
shape, and quantifier-count argument.  Those ideas were adapted to the actual
`Vocabulary`/`EventSequence` satisfaction API and compiled here.  Its snippet
used an incompatible simplified `FOFormula.sat` signature and proved uniqueness
of a rank number at one point rather than uniqueness of the point at one rank;
those parts were not accepted.  The default-root totality and finite ordered
root interface were derived and checked locally.
-/

namespace RV.Extensions.RQC.Arithmetic

noncomputable section

variable {σ : Vocabulary}

/-- A strictly descending chain of `n` distinct points satisfying `P`, all
below `upper`.  Such a chain exists exactly when at least `n` distinct
`P`-points lie below `upper`. -/
def RootChain (P : ℝ → Prop) (upper : ℝ) : Nat → Prop
  | 0 => True
  | n + 1 => ∃ y : ℝ, y < upper ∧ P y ∧ RootChain P y n

theorem RootChain.congr {P Q : ℝ → Prop}
    (h : ∀ x, P x ↔ Q x) (upper : ℝ) (n : Nat) :
    RootChain P upper n ↔ RootChain Q upper n := by
  induction n generalizing upper with
  | zero => simp [RootChain]
  | succ n ih =>
      simp only [RootChain]
      constructor
      · rintro ⟨y, hy, hPy, htail⟩
        exact ⟨y, hy, (h y).mp hPy, (ih y).mp htail⟩
      · rintro ⟨y, hy, hQy, htail⟩
        exact ⟨y, hy, (h y).mpr hQy, (ih y).mpr htail⟩

/-- Under one new binder, use the new variable as the distinguished
polynomial variable, retain the old parameters, and ignore the old
distinguished variable. -/
def shiftDistinguished {V : Type} : Option V → Option (Option V)
  | none => none
  | some v => some (some v)

def liftDistinguished {V : Type} (p : Poly (Option V)) :
    Poly (Option (Option V)) :=
  p.rename shiftDistinguished

theorem eval_liftDistinguished {V : Type} (p : Poly (Option V))
    (ν : V → ℝ) (outer inner : ℝ) :
    (liftDistinguished p).eval (extend (extend ν outer) inner) =
      p.eval (extend ν inner) := by
  rw [liftDistinguished, Poly.eval_rename]
  congr 1
  funext v
  cases v <;> rfl

/-- `atLeastRootsBelow p n` says that at least `n` distinct real roots of
`p` lie strictly below the value assigned to `none`. -/
def atLeastRootsBelow {V : Type} (p : Poly (Option V)) :
    Nat → FOFormula σ (Option V)
  | 0 => FOFormula.truth
  | n + 1 =>
      .ex
        (.conj
          (.atom (.lt (.var none) (.var (some none))))
          (.conj
            (.atom (.eq (liftDistinguished p) (.const 0)))
            (atLeastRootsBelow (liftDistinguished p) n)))

theorem sat_atLeastRootsBelow {V : Type} (M : EventSequence σ) (t : ℝ)
    (ν : V → ℝ) (p : Poly (Option V)) (x : ℝ) (n : Nat) :
    FOFormula.sat M t (extend ν x) (atLeastRootsBelow p n) ↔
      RootChain (fun y => p.eval (extend ν y) = 0) x n := by
  induction n generalizing V p ν x with
  | zero =>
      simp [atLeastRootsBelow, RootChain, FOFormula.truth,
        FOFormula.sat, ArithAtom.eval, Poly.eval]
  | succ n ih =>
      simp only [atLeastRootsBelow, FOFormula.sat, ArithAtom.eval,
        Poly.eval, extend_none, extend_some, RootChain]
      constructor
      · rintro ⟨y, hyx, hroot, htail⟩
        refine ⟨y, hyx, ?_, ?_⟩
        · simpa [eval_liftDistinguished] using hroot
        · have htail' :=
            (ih (V := Option V) (p := liftDistinguished p)
              (ν := extend ν x) (x := y)).mp htail
          exact (RootChain.congr (fun z => by
            rw [eval_liftDistinguished]) y n).mp htail'
      · rintro ⟨y, hyx, hroot, htail⟩
        refine ⟨y, hyx, ?_, ?_⟩
        · simpa [eval_liftDistinguished] using hroot
        · apply (ih (V := Option V) (p := liftDistinguished p)
            (ν := extend ν x) (x := y)).mpr
          exact (RootChain.congr (fun z => by
            rw [eval_liftDistinguished]) y n).mpr htail

/-- The semantic property of being the zero-based `j`-th distinct root. -/
def RankedRoot (P : ℝ → Prop) (j : Nat) (x : ℝ) : Prop :=
  P x ∧ RootChain P x j ∧ ¬ RootChain P x (j + 1)

/-- A first-order formula defining the zero-based `j`-th distinct real root
of `p`.  The free variable `none` is the proposed root and `some v` denotes
the parameter `v`. -/
def isJthRoot {V : Type} (p : Poly (Option V)) (j : Nat) :
    FOFormula σ (Option V) :=
  .conj
    (.atom (.eq p (.const 0)))
    (.conj (atLeastRootsBelow p j) (.neg (atLeastRootsBelow p (j + 1))))

theorem sat_isJthRoot {V : Type} (M : EventSequence σ) (t : ℝ)
    (ν : V → ℝ) (p : Poly (Option V)) (j : Nat) (x : ℝ) :
    FOFormula.sat M t (extend ν x) (isJthRoot p j) ↔
      RankedRoot (fun y => p.eval (extend ν y) = 0) j x := by
  simp [isJthRoot, RankedRoot, FOFormula.sat, ArithAtom.eval, Poly.eval,
    sat_atLeastRootsBelow]

theorem RankedRoot.unique {P : ℝ → Prop} {j : Nat} {x y : ℝ}
    (hx : RankedRoot P j x) (hy : RankedRoot P j y) : x = y := by
  apply le_antisymm
  · exact not_lt.mp fun hyx => hx.2.2 ⟨y, hyx, hy.1, hy.2.1⟩
  · exact not_lt.mp fun hxy => hy.2.2 ⟨x, hxy, hx.1, hx.2.1⟩

theorem isJthRoot_functional {V : Type} (M : EventSequence σ) (t : ℝ)
    (ν : V → ℝ) (p : Poly (Option V)) (j : Nat) {x y : ℝ}
    (hx : FOFormula.sat M t (extend ν x) (isJthRoot p j))
    (hy : FOFormula.sat M t (extend ν y) (isJthRoot p j)) : x = y :=
  RankedRoot.unique (sat_isJthRoot M t ν p j x |>.mp hx)
    (sat_isJthRoot M t ν p j y |>.mp hy)

/-- The formula asserting that the `j`-th distinct root does not exist. -/
def missingJthRoot {V : Type} (p : Poly (Option V)) (j : Nat) :
    FOFormula σ V :=
  .neg (.ex (isJthRoot p j))

theorem sat_missingJthRoot {V : Type} (M : EventSequence σ) (t : ℝ)
    (ν : V → ℝ) (p : Poly (Option V)) (j : Nat) :
    FOFormula.sat M t ν (missingJthRoot p j) ↔
      ¬ ∃ x : ℝ, RankedRoot (fun y => p.eval (extend ν y) = 0) j x := by
  simp [missingJthRoot, FOFormula.sat, sat_isJthRoot]

/-- The graph of the manuscript's totalized `j`-th-root convention: use the
`j`-th distinct real root when it exists, and use `0` otherwise. -/
def isDefaultJthRoot {V : Type} (p : Poly (Option V)) (j : Nat) :
    FOFormula σ (Option V) :=
  FOFormula.or (isJthRoot p j)
    (.conj
      (.atom (.eq (.var none) (.const 0)))
      (FOFormula.rename some (missingJthRoot p j)))

theorem sat_isDefaultJthRoot {V : Type} (M : EventSequence σ) (t : ℝ)
    (ν : V → ℝ) (p : Poly (Option V)) (j : Nat) (x : ℝ) :
    FOFormula.sat M t (extend ν x) (isDefaultJthRoot p j) ↔
      RankedRoot (fun y => p.eval (extend ν y) = 0) j x ∨
        (x = 0 ∧ ¬ ∃ y : ℝ,
          RankedRoot (fun z => p.eval (extend ν z) = 0) j y) := by
  classical
  have hmissing :
      FOFormula.sat M t (extend ν x)
          (FOFormula.rename some (missingJthRoot p j)) ↔
        ¬ ∃ y : ℝ, RankedRoot (fun z => p.eval (extend ν z) = 0) j y := by
    rw [FOFormula.sat_rename]
    simpa using sat_missingJthRoot M t ν p j
  let second : FOFormula σ (Option V) :=
    .conj (.atom (.eq (.var none) (.const 0)))
      (FOFormula.rename some (missingJthRoot p j))
  have hor :
      FOFormula.sat M t (extend ν x) (isDefaultJthRoot p j) ↔
        FOFormula.sat M t (extend ν x) (isJthRoot p j) ∨
          FOFormula.sat M t (extend ν x) second := by
    dsimp [isDefaultJthRoot, second, FOFormula.or]
    simp only [FOFormula.sat]
    tauto
  have hsecond :
      FOFormula.sat M t (extend ν x) second ↔
        x = 0 ∧ ¬ ∃ y : ℝ,
          RankedRoot (fun z => p.eval (extend ν z) = 0) j y := by
    dsimp [second]
    simp only [FOFormula.sat]
    rw [hmissing]
    simp [ArithAtom.eval, Poly.eval]
  rw [hor, sat_isJthRoot, hsecond]

/-- The totalized root graph denotes exactly one real number for every index,
including missing roots below the syntactic degree bound. -/
theorem existsUnique_sat_isDefaultJthRoot {V : Type}
    (M : EventSequence σ) (t : ℝ) (ν : V → ℝ)
    (p : Poly (Option V)) (j : Nat) :
    ∃! x : ℝ, FOFormula.sat M t (extend ν x) (isDefaultJthRoot p j) := by
  classical
  let P : ℝ → Prop := fun y => p.eval (extend ν y) = 0
  by_cases hex : ∃ x : ℝ, RankedRoot P j x
  · rcases hex with ⟨x, hx⟩
    refine ⟨x, (sat_isDefaultJthRoot M t ν p j x).mpr (Or.inl hx), ?_⟩
    intro y hy
    rcases (sat_isDefaultJthRoot M t ν p j y).mp hy with hyRank | hyDefault
    · have hyRank' : RankedRoot P j y := by simpa [P] using hyRank
      exact (RankedRoot.unique (P := P) (j := j) (x := x) (y := y) hx hyRank').symm
    · exact False.elim (hyDefault.2 ⟨x, hx⟩)
  · refine ⟨0, (sat_isDefaultJthRoot M t ν p j 0).mpr
      (Or.inr ⟨rfl, hex⟩), ?_⟩
    intro y hy
    rcases (sat_isDefaultJthRoot M t ν p j y).mp hy with hyRank | hyDefault
    · exact False.elim (hex ⟨y, hyRank⟩)
    · exact hyDefault.1

/-! ## Static quantifier bounds -/

/-- Count unrestricted real quantifiers.  Active-domain binders do not count
here because the root definitions do not introduce any. -/
def unrestrictedQuantifiers {V : Type} : FOFormula σ V → Nat
  | .atom _ => 0
  | .rel _ _ _ => 0
  | .time _ => 0
  | .data _ => 0
  | .neg φ => unrestrictedQuantifiers φ
  | .conj φ ψ => unrestrictedQuantifiers φ + unrestrictedQuantifiers ψ
  | .ex φ => 1 + unrestrictedQuantifiers φ
  | .exAdom φ => unrestrictedQuantifiers φ

theorem unrestrictedQuantifiers_rename {V W : Type} (f : V → W)
    (φ : FOFormula σ V) :
    unrestrictedQuantifiers (FOFormula.rename f φ) =
      unrestrictedQuantifiers φ := by
  revert f W
  induction φ with
  | atom a => intro W f; rfl
  | rel r z xs => intro W f; rfl
  | time x => intro W f; rfl
  | data x => intro W f; rfl
  | neg φ ih =>
      intro W f
      exact ih f
  | conj φ ψ ihφ ihψ =>
      intro W f
      simp only [FOFormula.rename, unrestrictedQuantifiers]
      rw [ihφ f, ihψ f]
  | ex φ ih =>
      intro W f
      simp only [FOFormula.rename, unrestrictedQuantifiers]
      rw [ih (Option.map f)]
  | exAdom φ ih =>
      intro W f
      simp only [FOFormula.rename, unrestrictedQuantifiers]
      exact ih (Option.map f)

theorem unrestrictedQuantifiers_atLeastRootsBelow {V : Type}
    (p : Poly (Option V)) (n : Nat) :
    unrestrictedQuantifiers (σ := σ) (atLeastRootsBelow p n) = n := by
  induction n generalizing V p with
  | zero => rfl
  | succ n ih =>
      simp [atLeastRootsBelow, unrestrictedQuantifiers, ih]
      omega

theorem unrestrictedQuantifiers_isJthRoot {V : Type}
    (p : Poly (Option V)) (j : Nat) :
    unrestrictedQuantifiers (σ := σ) (isJthRoot p j) = 2 * j + 1 := by
  simp [isJthRoot, unrestrictedQuantifiers,
    unrestrictedQuantifiers_atLeastRootsBelow]
  omega

theorem unrestrictedQuantifiers_missingJthRoot {V : Type}
    (p : Poly (Option V)) (j : Nat) :
    unrestrictedQuantifiers (σ := σ) (missingJthRoot p j) = 2 * j + 2 := by
  simp [missingJthRoot, unrestrictedQuantifiers,
    unrestrictedQuantifiers_isJthRoot]
  omega

theorem unrestrictedQuantifiers_isDefaultJthRoot {V : Type}
    (p : Poly (Option V)) (j : Nat) :
    unrestrictedQuantifiers (σ := σ) (isDefaultJthRoot p j) = 4 * j + 3 := by
  simp [isDefaultJthRoot, FOFormula.or, unrestrictedQuantifiers,
    unrestrictedQuantifiers_isJthRoot,
    unrestrictedQuantifiers_missingJthRoot,
    unrestrictedQuantifiers_rename]
  omega

end

end RV.Extensions.RQC.Arithmetic
