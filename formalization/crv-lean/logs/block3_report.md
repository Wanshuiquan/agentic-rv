Block 3 builds successfully with Lean 4.36. `lake build CrvBlock3` exited 0. The source scan found zero `sorry`, `axiom`, or `native_decide` declarations, and Lean’s axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound` for the requested theorems.

Both `[M-1]` regressions pass. Nested elimination finds `x = 2`, the positive `{7}` relation query returns `true`, and the negated `{0}` query uses `[-1, 0, 1]` and returns `true`. Executable checks also covered guarded data parameters, tied timestamps, nonlinear-product rejection, and the parallel sampler.

The executable evaluator takes `RationalIndexedTrace`. A proved adapter covers real-backed `IndexedTrace` values whose snapshot coordinates are rational. Parameter-dependent coefficients are supported in arithmetic Boolean matrices under a single real binder with rational outer values. Nested real elimination uses constant coefficients. The cost bound uses indexed boundary occurrences and unit-cost rational operations.

### Exported modules

[CrvBlock3](/home/heyang-li/research/Rv/crv-lean/CrvBlock3.lean) publicly imports [CrvBlock3.SortedCells](/home/heyang-li/research/Rv/crv-lean/CrvBlock3/SortedCells.lean), [CrvBlock3.SymbolicNested](/home/heyang-li/research/Rv/crv-lean/CrvBlock3/SymbolicNested.lean), and [CrvBlock3.CompilerSoundness](/home/heyang-li/research/Rv/crv-lean/CrvBlock3/CompilerSoundness.lean).

The supporting modules are `CrvBlock3.CompiledRuntime`, `CrvBlock3.CompilerChecks`, `CrvBlock3.MergePartition`, `CrvBlock3.ParallelRootSort`, `CrvBlock3.ParametricAtoms`, `CrvBlock3.ParametricMatrix`, `CrvBlock3.RQCTiers`, `CrvBlock3.RankMerge`, `CrvBlock3.RationalEncoding`, `CrvBlock3.ScopeTightening`, and `CrvBlock3.SortedCellCost`.

### Theorem signatures

Names below are under `CRV`. `symbolicElim1_sound` and `symbolicElimMany_sound` are defined in `CRV.QFLinearFormula` and re-exported by `CRV`.

```lean
samplePointsQ_nonempty (rs : List ℚ) :
  samplePointsQ rs ≠ []

samplePointsQ_length_le (rs : List ℚ) :
  (samplePointsQ rs).length ≤ 2 * rs.length + 1

samplePointsQ_strictMono (rs : List ℚ) :
  List.Pairwise (· < ·) (samplePointsQ rs)

mem_samplePointsQ_of_mem (rs : List ℚ) {r : ℚ} (h : r ∈ rs) :
  r ∈ samplePointsQ rs

sorted_cell_sign_invariant {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : LinearAtom1D K) (rs : List K) {x y : K}
    (hroot : a.A ≠ 0 → a.B / a.A ∈ rs)
    (hc : ∀ r ∈ rs, (x < r ↔ y < r) ∧ (r < x ↔ r < y)) :
  a.eval x ↔ a.eval y

sorted_cell_rqc_complete_Q_to_R {V : Type*} (p : BoolLRA ℚ V) :
  (∃ z : ℝ, evalBoolLRAR p.cast z) ↔
    (samplePointsQ (rootsOf p)).any (evalBoolLRAQ p) = true
```

```lean
symbolicElim1_sound {V : Type}
    (p : QFLinearFormula (Option V)) (ν : V → ℝ) :
  (∃ z : ℝ, QFLinearFormula.sat (RV.extend ν z) p) ↔
    QFLinearFormula.sat ν (symbolicElim1 p)

symbolicElimMany_sound {V : Type} (n : Nat)
    (p : QFLinearFormula (QFLinearFormula.Bind V n)) (ν : V → ℝ) :
  QFLinearFormula.ExistsMany n ν (fun ρ => QFLinearFormula.sat ρ p) ↔
    QFLinearFormula.sat ν (symbolicElimMany n p)

nested_example_m1 :
  (∀ x : ℝ,
    QFLinearFormula.sat (RV.extend (fun v => nomatch v) x)
      (symbolicElim1 m1Matrix) ↔ x = 2) ∧
  QFLinearFormula.evalQFormula (fun v => nomatch v)
    (symbolicElimMany 2 m1Matrix) = true
```

```lean
instantiateRel_sound {σ : RV.Vocabulary} {V : Type}
    (τ : RationalIndexedTrace σ) (i : Fin τ.len) (positive : Bool)
    (r : σ.Rel) (xs : Fin (σ.arity r) → ConstAffineExpr V) (ν : V → ℝ) :
  QFLinearFormula.sat ν (instantiateRel τ i positive r xs) ↔
    (if positive then τ.toIndexedTrace.Holds i r (fun k => (xs k).eval ν)
     else ¬ τ.toIndexedTrace.Holds i r (fun k => (xs k).eval ν))

rel_example_m1 :
  (relM1Matrix 7 true).rootsOf = [7] ∧
  (relM1Matrix 0 false).rootsOf = [0] ∧
  samplePointsQ (relM1Matrix 0 false).rootsOf = [-1, 0, 1] ∧
  tieredDecide1 (relM1Matrix 7 true) = true ∧
  tieredDecide1 (relM1Matrix 0 false) = true ∧
  (relM1Query true).sat (relM1Trace 7).toIndexedTrace 0 (fun v => nomatch v) ∧
  (relM1Query false).sat (relM1Trace 0).toIndexedTrace 0 (fun v => nomatch v)

compileLRA_sound {σ : RV.Vocabulary} {V : Type}
    (p : CoreFormula σ V) (plan : CTRAPlan σ V)
    (h : compileLRA p = .ok plan)
    (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) :
  evalPlan plan τ i ν = true ↔
    CoreFormula.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) p

compileLRA_sound_indexedTrace {σ : RV.Vocabulary} {V : Type}
    (p : CoreFormula σ V) (plan : CTRAPlan σ V)
    (h : compileLRA p = .ok plan)
    (τ : IndexedTrace σ) (hτ : rationalTrace τ) (i : Fin τ.len) (ν : V → ℚ) :
  evalPlanOnIndexedTrace plan τ hτ i ν = true ↔
    CoreFormula.sat τ i (fun v => (ν v : ℝ)) p
```

```lean
sortedCellEvalWithCost {V : Type} (input : SortedCellCircuit V) : Bool × Cost

sortedCell_cost_bound {V : Type} (input : SortedCellCircuit V) :
  let p := input.matrix.nodeCount
  let d := input.matrix.depth
  let m := input.boundaries.size
  let s := (sortDedup input.boundaries.toList).length
  let cost := (sortedCellEvalWithCost input).2
  s ≤ m ∧ ∃ c : Nat, c = 40 ∧
    cost.work ≤ c * (m * (Nat.clog 2 (m + 2) + 1)^2 + (2 * s + 1) * p + 1) ∧
    cost.span ≤ c * ((Nat.clog 2 (m + 2) + 1)^2 + d + Nat.clog 2 (s + 2) + 1)
```