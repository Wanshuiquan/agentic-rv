Implemented [CrvBlock4](/home/heyang-li/research/Rv/crv-lean/CrvBlock4.lean). `lake build CrvBlock4` exited 0. Lean’s axiom audit covered **62 exported theorems** and found only `propext`, `Classical.choice`, and `Quot.sound` among their dependencies. The Block 4 sources contain zero `sorry`, `axiom`, or `native_decide`.

Executable checks passed for empty traces, duplicate timestamps, all four endpoint combinations, unbounded intervals, batch expiry, and repeated Helly exclusions. The work/span bounds describe the parallel schedule. The Lean evaluator runs sequentially. The queue bounds count logical pushes and removals, and list append and reversal can traverse live entries.

**Exported module paths**

- `CrvBlock4.DualScan`, `CrvBlock4.SinceQueue`, and `CrvBlock4.HellyDeque` are the three public entry points.
- `CrvBlock4.RankMerge`, `CrvBlock4.ScanTree`, `CrvBlock4.QueueCost`, `CrvBlock4.WindowChain`, and `CrvBlock4.ExclCounts` are public dependencies.

### DualScan

The satisfaction bridges share the following binders. [DualScan.lean](/home/heyang-li/research/Rv/crv-lean/CrvBlock4/DualScan.lean:36)

```lean
{σ : RV.Vocabulary} {V : Type} (τ : CRV.IndexedTrace σ) (ν : V → ℝ)
(φ ψ : CRV.CoreFormula σ V) (ts : Array ℚ) (θ η : Array Bool)
(I : RV.Interval) (i : Fin τ.len)
(hlen : ts.size = τ.len) (hts : ∀ k : Fin τ.len, qAt ts k = τ.ts k)
(hθ : ∀ k : Fin τ.len, bAt θ k = true ↔ CRV.CoreFormula.sat τ k ν φ)
(hη : ∀ k : Fin τ.len, bAt η k = true ↔ CRV.CoreFormula.sat τ k ν ψ)

untilSpec_iff_sat : untilSpec ts θ η I i ↔ CRV.CoreFormula.sat τ i ν (.until I φ ψ)
sinceSpec_iff_sat : sinceSpec ts θ η I i ↔ CRV.CoreFormula.sat τ i ν (.since I φ ψ)
```

The length and correctness signatures use `(ts : Array ℚ) (θ η : Array Bool) (I : RV.Interval)`. [Length and correctness proofs](/home/heyang-li/research/Rv/crv-lean/CrvBlock4/DualScan.lean:407)

```lean
parallelUntil_length : (parallelUntil ts θ η I).size = ts.size
parallelSince_length : (parallelSince ts θ η I).size = ts.size

parallelUntil_correct
  (hθ : θ.size = ts.size) (hη : η.size = ts.size)
  (hm : MonotoneTimes ts) (hI : I.WellFormed) (i : Nat) (hi : i < ts.size) :
  (parallelUntil ts θ η I)[i]! = true ↔ untilSpec ts θ η I i

parallelSince_correct
  (_hθ : θ.size = ts.size) (_hη : η.size = ts.size)
  (hm : MonotoneTimes ts) (_hI : I.WellFormed) (i : Nat) (hi : i < ts.size) :
  (parallelSince ts θ η I)[i]! = true ↔ sinceSpec ts θ η I i
```

The cost signatures also take `(hθ : θ.size = ts.size) (hη : η.size = ts.size)`. Both use the explicit constant `64`. [Work and span proofs](/home/heyang-li/research/Rv/crv-lean/CrvBlock4/DualScan.lean:550)

```lean
parallelScan_merge_work_span :
  ∀ c ∈ [(parallelUntilMergeWithCost ts θ η I).2,
         (parallelSinceMergeWithCost ts θ η I).2],
    c.work ≤ 64 * (ts.size + 1) ∧ c.span ≤ 64 * (Nat.clog 2 (ts.size + 2) + 1)

parallelScan_bsearch_work_span :
  let c := (parallelUntilBSearchWithCost ts θ η I).2
  c.work ≤ 64 * (ts.size * (Nat.clog 2 (ts.size + 2) + 1) + 1) ∧
    c.span ≤ 64 * (Nat.clog 2 (ts.size + 2) + 1)
```

### SinceQueue

The FIFO preserves duplicate anchors and expires the full stale prefix. The cost proof gives `2 * n` operations over a run, and the well-formed single-step bound gives `n` for a step ending a prefix of length `n`. [SinceQueue.lean](/home/heyang-li/research/Rv/crv-lean/CrvBlock4/SinceQueue.lean:114)

```lean
sinceQueue_inv_preserved (I : RV.Interval) (hist : List SinceEvent)
  (st : SinceQueueState) (t : ℚ) (θ η : Bool)
  (hm : hist.Pairwise (fun a b => a.1 ≤ b.1)) (ht : ∀ e ∈ hist, e.1 ≤ t)
  (h : SinceQueueInvariant I hist st) :
  SinceQueueInvariant I (hist ++ [(t, θ, η)]) (SinceQueue.step I st t θ η).2

sinceQueue_run_correct (I : RV.Interval) (_hI : I.WellFormed)
  (hist : List SinceEvent) (t : ℚ) (θ η : Bool)
  (hm : (hist ++ [(t, θ, η)]).Pairwise (fun a b => a.1 ≤ b.1)) :
  let es := hist ++ [(t, θ, η)]
  (SinceQueue.step I (sinceQueueState I hist) t θ η).1 = true ↔
    sinceSpec (historyTimes es) (historyTheta es) (historyEta es) I hist.length

sinceQueue_amortized_bound (I : RV.Interval) (hist : List SinceEvent) :
  sinceQueueRunCost I hist ≤ 2 * hist.length

sinceQueue_stepCost_le_of_wellFormed (I : RV.Interval) (hI : I.WellFormed)
  (st : SinceQueueState) (e : SinceEvent) (n : Nat) (hlen : st.anchors.length < n) :
  stepCost I st e ≤ n

singleAnchor_correct (I : RV.Interval) (h0 : I.Contains (0 : ℝ))
  (q : SinceQueueState) (s : SingleAnchorState) (t : ℚ) (θ η : Bool)
  (hs : s = q.anchors.getLast?) (hm : q.anchors.Pairwise (· ≤ ·))
  (ht : ∀ a ∈ q.anchors, a ≤ t) :
  (SingleAnchor.step I s t θ η).1 = (SinceQueue.step I q t θ η).1 ∧
    (SingleAnchor.step I s t θ η).2 = (SinceQueue.step I q t θ η).2.anchors.getLast?

singleAnchor_worstCase_O1 (I : RV.Interval) (s : SingleAnchorState)
  (t : ℚ) (θ η : Bool) :
  SingleAnchor.stepCost I s t θ η ≤ 4 ∧
    ((SingleAnchor.step I s t θ η).2.toList).length ≤ 1
```

### HellyDeque

The first three theorems share the binders below. The invariant relates all four components to the full active window, including the exact exclusion multiplicities. [HellyDeque.lean](/home/heyang-li/research/Rv/crv-lean/CrvBlock4/HellyDeque.lean:325)

```lean
(W prev : ℚ) (hist : List HellyContribution) (st : HellyDequeState)
(c : HellyContribution) (hW : 0 ≤ W) (hnow : prev ≤ c.ts)
(hm : hist.Pairwise (fun a b => a.ts ≤ b.ts)) (hhist : ∀ e ∈ hist, e.ts ≤ prev)
(h : HellyDeque.Invariant W prev hist st)

hellyDeque_inv_preserved :
  HellyDeque.Invariant W c.ts (hist ++ [c]) (HellyDeque.step W st c).2

hellyDeque_step_correct :
  (HellyDeque.step W st c).1 =
    HellyDeque.decideWindow (HellyDeque.activeAt W c.ts (hist ++ [c]))

hellyDeque_step_correct_real :
  (HellyDeque.step W st c).1 = true ↔
    ∃ z : ℝ, ∀ e ∈ HellyDeque.activeAt W c.ts (hist ++ [c]),
      HellyDeque.ContributionHolds e z
```

The deque-operation bound and the association-list visit bound are explicit. [HellyDeque cost proofs](/home/heyang-li/research/Rv/crv-lean/CrvBlock4/HellyDeque.lean:523)

```lean
hellyDeque_amortized_bound (W : ℚ) (hist : List HellyContribution) :
  HellyDeque.runCost W hist ≤ 8 * hist.length

HellyDeque.exclCounts_work_le (W now : ℚ) (hist : List HellyContribution)
  (st : HellyDequeState) (h : HellyDeque.Invariant W now hist st)
  (x : ℚ) (f : Nat → Nat) :
  lookupVisits x st.exclCounts ≤ (HellyDeque.activeAt W now hist).length ∧
    adjustVisits f x st.exclCounts ≤ (HellyDeque.activeAt W now hist).length + 1
```