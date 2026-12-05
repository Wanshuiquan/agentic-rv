Implemented [CrvBlock1](/home/heyang-li/research/Rv/crv-lean/CrvBlock1.lean) and its three public submodules. `lake build CrvBlock1` exited 0. The existing Lake glob selects the child modules, so I also checked `CrvBlock1.lean` directly with Lean.

The kernel audit checked 1,444 declarations, including 696 theorem declarations. Their only axiom dependencies were `propext`, `Classical.choice`, and `Quot.sound`. The four source files contain zero `sorry`, `axiom`, or `native_decide`. Dogwood regression checks passed for value equality, clamped sums, unresolved inequality, static closure, and `Since` anchor binding.

### `CrvBlock1.StrictBridge`

[StrictBridge.lean](/home/heyang-li/research/Rv/crv-lean/CrvBlock1/StrictBridge.lean)

```lean
CRV.indexedTrace_iff_eventSequence_of_strict
  {σ : RV.Vocabulary} {V : Type}
  (τ : CRV.IndexedTrace σ) (strict : StrictMono τ.ts)
  (φ : RV.TemporalFormula σ V) (wf : φ.WellFormed)
  (i : Fin τ.len) (ν : V → ℝ) :
  CRV.CoreFormula.sat τ i ν (CRV.embedCommon φ) ↔
    RV.TemporalFormula.sat τ.toEventSequence (τ.ts i : ℝ) ν φ

CRV.CoreFormula.sat_rename
  {σ : RV.Vocabulary} {V W : Type}
  (τ : CRV.IndexedTrace σ) (i : Fin τ.len)
  (φ : CRV.CoreFormula σ V) (f : V → W) (ν : W → ℝ) :
  sat τ i ν (rename f φ) ↔ sat τ i (fun v => ν (f v)) φ
```

The following theorems are also in `CRV.CoreFormula`. They share parameters `{σ : RV.Vocabulary} {V : Type} (τ : CRV.IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ)`. Here `S` abbreviates `sat τ i ν`.

| Theorem | Remaining parameters and result |
|---|---|
| `sat_neg_conj` | `(φ ψ : CoreFormula σ V)` → `S (.neg (.conj φ ψ)) ↔ ¬ S φ ∨ ¬ S ψ` |
| `sat_neg_disj` | `(φ ψ : CoreFormula σ V)` → `S (.neg (.disj φ ψ)) ↔ ¬ S φ ∧ ¬ S ψ` |
| `sat_neg_neg` | `(φ : CoreFormula σ V)` → `S (.neg (.neg φ)) ↔ S φ` |
| `sat_neg_exR` | `(φ : CoreFormula σ (Option V))` → `S (.neg (.exR φ)) ↔ ∀ a : ℝ, ¬ sat τ i (RV.extend ν a) φ` |
| `sat_neg_exAdom` | `(φ : CoreFormula σ (Option V))` → `S (.neg (.exAdom φ)) ↔ ∀ a ∈ τ.dataDomain, ¬ sat τ i (RV.extend ν a) φ` |
| `exR_disj` | `(φ ψ : CoreFormula σ (Option V))` → `S (.exR (.disj φ ψ)) ↔ S (.exR φ) ∨ S (.exR ψ)` |
| `exR_conj_indep` | `(φ : CoreFormula σ V) (ψ : CoreFormula σ (Option V))` → `S (.exR (.conj (rename (fun v => some v) φ) ψ)) ↔ S φ ∧ S (.exR ψ)` |
| `exR_once` | `(I : RV.Interval) (φ : CoreFormula σ (Option V))` → `S (.exR (.once I φ)) ↔ S (.once I (.exR φ))` |
| `exR_eventually` | `(I : RV.Interval) (φ : CoreFormula σ (Option V))` → `S (.exR (.eventually I φ)) ↔ S (.eventually I (.exR φ))` |
| `exR_prev` | `(I : RV.Interval) (φ : CoreFormula σ (Option V))` → `S (.exR (.prev I φ)) ↔ S (.prev I (.exR φ))` |
| `exR_next` | `(I : RV.Interval) (φ : CoreFormula σ (Option V))` → `S (.exR (.next I φ)) ↔ S (.next I (.exR φ))` |

### `CrvBlock1.HorizonLocality`

[HorizonLocality.lean](/home/heyang-li/research/Rv/crv-lean/CrvBlock1/HorizonLocality.lean)

The horizon uses `Option ℚ` per side, with `none` meaning `+∞`. `sliceTrace` retains all timestamp ties in the window and preserves global timepoint indices. `witness_mem_slice_dataDomain` gives the data-domain corollary.

The signatures below are in `CRV`, with `CoreFormula.sat` opened and common implicit parameters `{σ : RV.Vocabulary} {V : Type} [DecidableEq V]`.

```lean
witness_localization
  (τ : IndexedTrace σ) (i : Fin τ.len) (φ : CoreFormula σ V) (ν : V → ℝ)
  (x : V) (hx : x ∈ guaranteedBoundVars φ) (hs : sat τ i ν φ)
  (wf : φ.AllWellFormed) {dm dp : ℚ} (hh : horizon φ = (some dm, some dp)) :
  ∃ k : Fin τ.len, k ∈ windowSet τ i dm dp ∧ ν x ∈ τ.snapshotData k

horizon_locality
  (τ : IndexedTrace σ) (i : Fin τ.len) (φ : CoreFormula σ V) (ν : V → ℝ)
  (wf : φ.AllWellFormed) (hg : EventGuardedAdom φ)
  {dm dp : ℚ} (hh : horizon φ = (some dm, some dp))
  (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
  sat τ i ν φ ↔ sat (sliceTrace τ i dm dp hm hp) (sliceIndex τ i dm dp hm hp) ν φ

past_only_prefix_invariance
  {τ τext : IndexedTrace σ} (ext : τ.PrefixExtension τext) (i : Fin τ.len)
  (φ : CoreFormula σ V) (ν : V → ℝ) (past : φ.PastOnly = true)
  (_wf : φ.AllWellFormed) (hg : EventGuardedAdom φ) :
  sat τ i ν φ ↔ sat τext (Fin.castLE ext.len_le i) ν φ

watermark_stability
  {τ τext : IndexedTrace σ} (ext : τ.PrefixExtension τext) (i : Fin τ.len)
  (φ : CoreFormula σ V) (ν : V → ℝ) (wf : φ.AllWellFormed) (hg : EventGuardedAdom φ)
  {dp : ℚ} (hf : (horizon φ).2 = some dp)
  (wm : ∀ j : Fin τext.len, τ.len ≤ j.val →
    (τext.ts j : ℝ) > (τ.ts i : ℝ) + (dp : ℝ)) :
  sat τ i ν φ ↔ sat τext (Fin.castLE ext.len_le i) ν φ
```

### `CrvBlock1.DogwoodBridge`

[DogwoodBridge.lean](/home/heyang-li/research/Rv/crv-lean/CrvBlock1/DogwoodBridge.lean)

`toCorePlan` lowers the closed, range-restricted past fragment to separately typed Boolean and relational plans. `NonOverflowing` records checked interval multiplication, timestamp subtraction, and integer arithmetic for the operations each entry point visits.

```lean
CRV.Dogwood.dogwood_safe_fragment_sound
  (safe : SafeFragment) (tr : Trace) (i : Fin tr.length) (env : Env)
  (hb : NonOverflowing (boolAudit tr i.val env safe.formula))
  (hr : NonOverflowing (rowsAudit tr i.val env safe.formula)) :
  evalCheckedPlan (toCorePlan safe).1 tr i.val env =
    some (evalBool tr i.val env safe.formula) ∧
  evalCheckedPlan (toCorePlan safe).2 tr i.val env =
    some (evalRows tr i.val env safe.formula)

CRV.Dogwood.open_tp_modes_diverge :
  evalBool singletonTrace 0 [] openTpComparison = false ∧
  (evalRows singletonTrace 0 [] openTpComparison).length = 1

CRV.Dogwood.exists_tp_modes_agree :
  evalBool singletonTrace 0 [] (.exists "t" openTpComparison) = true ∧
  (evalRows singletonTrace 0 [] (.exists "t" openTpComparison)).length = 1
```