Block 2 is complete. `lake build CrvBlock2` exited `0`, and all three submodules passed direct Lean 4.36 checks. Lean’s axiom audit checked 190 theorem declarations and found dependencies only on `propext`, `Classical.choice`, and `Quot.sound`. The Block 2 sources contain no `sorry`, `axiom`, or `native_decide`.

[CrvBlock2](/home/heyang-li/research/Rv/crv-lean/CrvBlock2.lean) publicly imports all three modules below. The existing Lake glob selects the submodules, so I separately compiled and imported the aggregate. The build replayed one existing unused-`simp` warning in `CrvBase.lean`.

### [CrvBlock2.SignSplit](/home/heyang-li/research/Rv/crv-lean/CrvBlock2/SignSplit.lean)

Exports `CmpOp`, `CmpOp.eval`, `CmpOp.rev`, `ParamLinearAtom`, `signSplitEval`, `SignSplitBound`, and `signSplitBoundQ`. All theorem names below are in `CRV`.

```lean
CmpOp.rev_rev (op : CmpOp) : op.rev.rev = op

CmpOp.eval_rev {α : Type*} [LT α] [LE α] (op : CmpOp) (x y : α) :
  op.rev.eval x y ↔ op.eval y x

signSplit_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : K) (op : CmpOp) (z : K) :
  signSplitEval A B op z ↔ op.eval (A * z) B

signSplitBoundQ_sound (A B : ℚ) (op : CmpOp) (z : ℝ) :
  (signSplitBoundQ A B op).holds z ↔ op.eval ((A : ℝ) * z) (B : ℝ)
```

### [CrvBlock2.HellyRQC](/home/heyang-li/research/Rv/crv-lean/CrvBlock2/HellyRQC.lean)

Exports both bound types with `LinearOrder` instances, their satisfaction predicates, the extrema operations, the guarded decision procedures, and the rational-to-real casts. The real bridge quantifies over every real witness.

```lean
-- With {K : Type*} [LinearOrder K]
leLower_finite (a b : K) (sa sb : Bool) :
  leLower (.finite a sa) (.finite b sb) ↔ a < b ∨ (a = b ∧ sa ≤ sb)
leUpper_finite (a b : K) (sa sb : Bool) :
  leUpper (.finite a sa) (.finite b sb) ↔ a < b ∨ (a = b ∧ sb ≤ sa)
leLower_negInf (a : LowerBound K) : leLower .negInf a
leUpper_posInf (a : UpperBound K) : leUpper a .posInf

maxLower_assoc (a b c : LowerBound K) :
  maxLower (maxLower a b) c = maxLower a (maxLower b c)
maxLower_comm (a b : LowerBound K) : maxLower a b = maxLower b a
maxLower_left_id (a : LowerBound K) : maxLower .negInf a = a
maxLower_right_id (a : LowerBound K) : maxLower a .negInf = a

minUpper_assoc (a b c : UpperBound K) :
  minUpper (minUpper a b) c = minUpper a (minUpper b c)
minUpper_comm (a b : UpperBound K) : minUpper a b = minUpper b a
minUpper_left_id (a : UpperBound K) : minUpper .posInf a = a
minUpper_right_id (a : UpperBound K) : minUpper a .posInf = a

maxLower_satisfies (a b : LowerBound K) (z : K) :
  (maxLower a b).satisfies z ↔ a.satisfies z ∧ b.satisfies z
minUpper_satisfies (a b : UpperBound K) (z : K) :
  (minUpper a b).satisfies z ↔ a.satisfies z ∧ b.satisfies z

foldl_maxLower_satisfies (L : List (LowerBound K)) (z : K) :
  (∀ b ∈ L, b.satisfies z) ↔ (L.foldl maxLower .negInf).satisfies z
foldl_minUpper_satisfies (U : List (UpperBound K)) (z : K) :
  (∀ b ∈ U, b.satisfies z) ↔ (U.foldl minUpper .posInf).satisfies z
```

```lean
hellyDecideK_iff_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (guards : Bool) (L : List (LowerBound K))
    (U : List (UpperBound K)) (E : List K) :
  hellyDecideK guards L U E = true ↔
    guards = true ∧ ∃ z : K, satisfiesConj K L U E z

hellyDecideQ_iff_exists_real (guards : Bool) (L : List (LowerBound ℚ))
    (U : List (UpperBound ℚ)) (E : List ℚ) :
  hellyDecideQ guards L U E = true ↔
    guards = true ∧ ∃ z : ℝ,
      satisfiesConjR (L.map castLower) (U.map castUpper)
        (E.map (fun x : ℚ => (x : ℝ))) z
```

### [CrvBlock2.HellyComplexity](/home/heyang-li/research/Rv/crv-lean/CrvBlock2/HellyComplexity.lean)

Exports `treeReduce` and `hellyEvalWithCost`. Both bounds use `c = 4` in the unit-operation model for indexed leaves. The exclusion tree runs only for a closed singleton after the guards pass. Executable smoke checks covered strict ties, empty and unbounded intervals, singleton membership, and exclusion-work independence for a positive-width interval.

```lean
-- Common parameters:
-- (G0 : List Bool) (L : List (LowerBound ℚ)) (U : List (UpperBound ℚ))

hellyEvalWithCost_fst_eq G0 L U (E : List ℚ) :
  (hellyEvalWithCost G0 L U E).1 = hellyDecideQ (G0.all id) L U E

hellyEvalWithCost_work_le G0 L U (E : List ℚ) :
  (hellyEvalWithCost G0 L U E).2.work ≤
    4 * (G0.length + L.length + U.length + E.length + 1)

hellyEvalWithCost_span_le G0 L U (E : List ℚ) :
  (hellyEvalWithCost G0 L U E).2.span ≤
    4 * (Nat.clog 2 (G0.length + L.length + U.length + E.length + 2) + 1)

hellyEvalWithCost_skips_E_when_open G0 L U (E E' : List ℚ)
    (openInterval : L.foldl maxLower .negInf = .negInf ∨
      U.foldl minUpper .posInf = .posInf ∨
      ∃ (l u : ℚ) (ls us : Bool), L.foldl maxLower .negInf = .finite l ls ∧
        U.foldl minUpper .posInf = .finite u us ∧ l < u) :
  (hellyEvalWithCost G0 L U E).2.work =
    (hellyEvalWithCost G0 L U E').2.work
```