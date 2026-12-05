module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.SymbolicNested

@[expose] public section

namespace CRV

open RV

/-! Rational runtime shadow of `IndexedTrace`.  Lists are used deliberately:
they are executable and preserve duplicate tuples until the relational algebra
layer performs its explicit distinct operation. -/

structure RationalIndexedTrace (σ : Vocabulary) where
  len : Nat
  nonempty : 0 < len
  baseIdx : Nat := 0
  ts : Fin len → ℚ
  mono : Monotone ts
  snapshot : Fin len → (r : σ.Rel) → List (Fin (σ.arity r) → ℚ)
  relations : List σ.Rel
  relations_complete : ∀ r : σ.Rel, r ∈ relations

namespace RationalIndexedTrace

noncomputable def toIndexedTrace {σ : Vocabulary} (τ : RationalIndexedTrace σ) :
    IndexedTrace σ where
  len := τ.len
  nonempty := τ.nonempty
  baseIdx := τ.baseIdx
  ts := τ.ts
  mono := τ.mono
  snapshot := fun i r =>
    (τ.snapshot i r).toFinset.image (fun a k => (a k : ℝ))

@[simp] theorem toIndexedTrace_ts {σ : Vocabulary} (τ : RationalIndexedTrace σ) :
    τ.toIndexedTrace.ts = τ.ts := rfl

@[simp] theorem toIndexedTrace_len {σ : Vocabulary} (τ : RationalIndexedTrace σ) :
    τ.toIndexedTrace.len = τ.len := rfl

@[simp] theorem mem_toIndexedTrace_snapshot {σ : Vocabulary}
    (τ : RationalIndexedTrace σ) (i : Fin τ.len) (r : σ.Rel)
    (a : Fin (σ.arity r) → ℚ) :
    (fun k => (a k : ℝ)) ∈ τ.toIndexedTrace.snapshot i r ↔ a ∈ τ.snapshot i r := by
  classical
  constructor
  · intro h
    simp only [toIndexedTrace, Finset.mem_image, List.mem_toFinset] at h
    rcases h with ⟨b, hb, he⟩
    have hba : b = a := by
      funext k
      exact_mod_cast congrFun he k
    simpa [hba] using hb
  · intro h
    simp only [toIndexedTrace, Finset.mem_image, List.mem_toFinset]
    exact ⟨a, h, rfl⟩

theorem toIndexedTrace_holds_iff {σ : Vocabulary} (τ : RationalIndexedTrace σ)
    (i : Fin τ.len) (r : σ.Rel) (a : Fin (σ.arity r) → ℚ) :
    τ.toIndexedTrace.Holds i r (fun k => (a k : ℝ)) ↔ a ∈ τ.snapshot i r := by
  exact mem_toIndexedTrace_snapshot τ i r a

end RationalIndexedTrace

namespace RationalIndexedTrace

def dataValues {σ : Vocabulary} (τ : RationalIndexedTrace σ) : List ℚ :=
  (List.finRange τ.len).flatMap (fun i =>
    τ.relations.flatMap (fun r =>
      (τ.snapshot i r).flatMap (fun a => (List.finRange (σ.arity r)).map a)))

def dataValuesReal {σ : Vocabulary} (τ : RationalIndexedTrace σ) : List ℝ :=
  τ.dataValues.map (fun q : ℚ => (q : ℝ))

theorem mem_dataValues_iff {σ : Vocabulary} (τ : RationalIndexedTrace σ) (x : ℚ) :
    x ∈ τ.dataValues ↔ ∃ (i : Fin τ.len) (r : σ.Rel), r ∈ τ.relations ∧
      ∃ (a : Fin (σ.arity r) → ℚ), a ∈ τ.snapshot i r ∧
      ∃ (k : Fin (σ.arity r)), a k = x := by
  simp [dataValues]

theorem dataDomain_mem_iff {σ : Vocabulary} (τ : RationalIndexedTrace σ) (x : ℚ) :
    (x : ℝ) ∈ τ.toIndexedTrace.dataDomain ↔ x ∈ τ.dataValues := by
  classical
  simp [IndexedTrace.mem_dataDomain, dataValues, toIndexedTrace,
    List.mem_flatMap, List.mem_map, τ.relations_complete]

end RationalIndexedTrace

/-! Indexed plan family.  The index is intentionally on the right of the
colon: binder projection changes `V` to `Option V` without storing a semantic
`CoreFormula` or a trace. -/

inductive QueryPlan (σ : Vocabulary) : Type → Type 1 where
  | atom {V : Type} : CRV.ConstAffineAtom V → QueryPlan σ V
  | rel {V : Type} : (r : σ.Rel) → (Fin (σ.arity r) → CRV.ConstAffineExpr V) → QueryPlan σ V
  | tp {V : Type} : V → QueryPlan σ V
  | neg {V : Type} : QueryPlan σ V → QueryPlan σ V
  | conj {V : Type} : QueryPlan σ V → QueryPlan σ V → QueryPlan σ V
  | disj {V : Type} : QueryPlan σ V → QueryPlan σ V → QueryPlan σ V
  | adom {V : Type} : QueryPlan σ (Option V) → QueryPlan σ V
  | project {V : Type} : QueryPlan σ (Option V) → QueryPlan σ V
  | prev {V : Type} : Interval → QueryPlan σ V → QueryPlan σ V
  | once {V : Type} : Interval → QueryPlan σ V → QueryPlan σ V
  | since {V : Type} : Interval → QueryPlan σ V → QueryPlan σ V → QueryPlan σ V
  | next {V : Type} : Interval → QueryPlan σ V → QueryPlan σ V
  | eventually {V : Type} : Interval → QueryPlan σ V → QueryPlan σ V
  | until {V : Type} : Interval → QueryPlan σ V → QueryPlan σ V → QueryPlan σ V

open QFLinearFormula

def instantiateTuple {σ : Vocabulary} {r : σ.Rel} (xs : Fin (σ.arity r) → ConstAffineExpr V)
    (a : Fin (σ.arity r) → ℚ) : QFLinearFormula V :=
  andAll ((List.finRange (σ.arity r)).map
    (fun k => .atom (.cmp .eq (xs k) (.const (a k)))))

/-- Expand a relation into a disjunction over its visible tuples. A negative
occurrence negates the whole disjunction, preserving its boundary equalities. -/
def instantiateRel (τ : RationalIndexedTrace σ) (i : Fin τ.len) (positive : Bool)
    (r : σ.Rel) (xs : Fin (σ.arity r) → ConstAffineExpr V) : QFLinearFormula V :=
  let rows := orAll ((τ.snapshot i r).map (instantiateTuple xs))
  if positive then rows else .neg rows

theorem instantiateRel_sound (τ : RationalIndexedTrace σ) (i : Fin τ.len) (positive : Bool)
    (r : σ.Rel) (xs : Fin (σ.arity r) → ConstAffineExpr V) (ν : V → ℝ) :
    (instantiateRel τ i positive r xs).sat ν ↔
      (if positive then τ.toIndexedTrace.Holds i r (fun k => (xs k).eval ν)
        else ¬ τ.toIndexedTrace.Holds i r (fun k => (xs k).eval ν)) := by
  classical
  have hp :
      (orAll ((τ.snapshot i r).map (instantiateTuple xs))).sat ν ↔
        τ.toIndexedTrace.Holds i r (fun k => (xs k).eval ν) := by
    simp [sat_orAll, instantiateTuple, QFLinearFormula.sat, CmpOp.eval, ConstAffineAtom.eval,
      ConstAffineExpr.eval, RationalIndexedTrace.toIndexedTrace, funext_iff, eq_comm]
  cases positive <;> simp [instantiateRel, QFLinearFormula.sat, hp]

theorem RationalIndexedTrace.mem_dataValuesReal (τ : RationalIndexedTrace σ) (x : ℝ) :
    x ∈ τ.dataValuesReal ↔ x ∈ τ.toIndexedTrace.dataDomain := by
  classical
  simp only [dataValuesReal, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (τ.dataDomain_mem_iff q).mpr hq
  · intro hx
    obtain ⟨i, r, a, ha, k, hk⟩ := (IndexedTrace.mem_dataDomain τ.toIndexedTrace x).mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b k, (τ.mem_dataValues_iff _).mpr
      ⟨i, r, τ.relations_complete r, b, List.mem_toFinset.mp hb, k, rfl⟩, hk⟩

private def windowMap (valid : Fin n → Prop) [DecidablePred valid]
    (f : Fin n → α) : List α :=
  ((List.finRange n).filter (fun j => decide (valid j))).map f

private theorem sat_orWindow (ν : V → ℝ) (valid : Fin n → Prop) [DecidablePred valid]
    (f : Fin n → QFLinearFormula V) :
    (orAll (windowMap valid f)).sat ν ↔ ∃ j, valid j ∧ (f j).sat ν := by
  simp [windowMap]

private theorem sat_andWindow (ν : V → ℝ) (valid : Fin n → Prop) [DecidablePred valid]
    (f : Fin n → QFLinearFormula V) :
    (andAll (windowMap valid f)).sat ν ↔ ∀ j, valid j → (f j).sat ν := by
  simp [windowMap]

/-- Expand only finite temporal index choices and data-domain choices.
Real projection becomes a finite Boolean combination of affine substitutions. -/
@[no_expose] def instantiatePlan (τ : RationalIndexedTrace σ) (i : Fin τ.len) :
    QueryPlan σ V → QFLinearFormula V
  | .atom a => .atom a
  | .rel r xs => instantiateRel τ i true r xs
  | .tp v => .atom (.cmp .eq (.var v) (.const ((τ.baseIdx + i.val : Nat) : ℚ)))
  | .neg p => .neg (instantiatePlan τ i p)
  | .conj p q => .conj (instantiatePlan τ i p) (instantiatePlan τ i q)
  | .disj p q => .disj (instantiatePlan τ i p) (instantiatePlan τ i q)
  | .adom p => orAll (τ.dataValues.map (fun q => (instantiatePlan τ i p).subst (.const q)))
  | .project p => symbolicElim1 (instantiatePlan τ i p)
  | .prev I p =>
      if 0 < i.val then
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        if containsQ I (τ.ts i - τ.ts j) then instantiatePlan τ j p else falsum
      else falsum
  | .next I p =>
      if h : i.val + 1 < τ.len then
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        if containsQ I (τ.ts j - τ.ts i) then instantiatePlan τ j p else falsum
      else falsum
  | .once I p => orAll (windowMap (fun j => j ≤ i ∧ containsQ I (τ.ts i - τ.ts j))
      (fun j => instantiatePlan τ j p))
  | .eventually I p => orAll (windowMap (fun j => i ≤ j ∧ containsQ I (τ.ts j - τ.ts i))
      (fun j => instantiatePlan τ j p))
  | .since I p q => orAll (windowMap (fun j => j ≤ i ∧ containsQ I (τ.ts i - τ.ts j))
      (fun j => .conj (instantiatePlan τ j q)
        (andAll (windowMap (fun k => j < k ∧ k ≤ i) (fun k => instantiatePlan τ k p)))))
  | .until I p q => orAll (windowMap (fun j => i ≤ j ∧ containsQ I (τ.ts j - τ.ts i))
      (fun j => .conj (instantiatePlan τ j q)
        (andAll (windowMap (fun k => i ≤ k ∧ k < j) (fun k => instantiatePlan τ k p)))))

/-- Real reference semantics of a compiled query. The runtime implements
projection through finite elimination; this reference quantifies over all reals. -/
def QueryPlan.sat (τ : IndexedTrace σ) (i : Fin τ.len) (ν : V → ℝ) : QueryPlan σ V → Prop
  | .atom a => a.eval ν
  | .rel r xs => τ.Holds i r (fun k => (xs k).eval ν)
  | .tp v => ((τ.baseIdx + i.val : Nat) : ℝ) = ν v
  | .neg p => ¬ p.sat τ i ν
  | .conj p q => p.sat τ i ν ∧ q.sat τ i ν
  | .disj p q => p.sat τ i ν ∨ q.sat τ i ν
  | .project p => ∃ a : ℝ, p.sat τ i (extend ν a)
  | .adom p => ∃ a ∈ τ.dataDomain, p.sat τ i (extend ν a)
  | .prev I p => ∃ _h : 0 < i.val,
      let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ p.sat τ j ν
  | .once I p => ∃ j : Fin τ.len, j ≤ i ∧
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ p.sat τ j ν
  | .since I p q => ∃ j : Fin τ.len, j ≤ i ∧
      I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) ∧ q.sat τ j ν ∧
      ∀ k : Fin τ.len, j < k → k ≤ i → p.sat τ k ν
  | .next I p => ∃ h : i.val + 1 < τ.len,
      let j : Fin τ.len := ⟨i.val + 1, h⟩
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ p.sat τ j ν
  | .eventually I p => ∃ j : Fin τ.len, i ≤ j ∧
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ p.sat τ j ν
  | .until I p q => ∃ j : Fin τ.len, i ≤ j ∧
      I.Contains ((τ.ts j : ℝ) - (τ.ts i : ℝ)) ∧ q.sat τ j ν ∧
      ∀ k : Fin τ.len, i ≤ k → k < j → p.sat τ k ν

private theorem containsQ_delta (τ : RationalIndexedTrace σ) (I : Interval)
    (i j : Fin τ.len) :
    containsQ I (τ.ts i - τ.ts j) = true ↔ I.Contains ((τ.ts i : ℝ) - (τ.ts j : ℝ)) := by
  simpa only [Rat.cast_sub] using containsQ_iff I (τ.ts i - τ.ts j)

theorem instantiatePlan_sound (τ : RationalIndexedTrace σ) (p : QueryPlan σ V)
    (i : Fin τ.len) (ν : V → ℝ) :
    (instantiatePlan τ i p).sat ν ↔ p.sat τ.toIndexedTrace i ν := by
  induction p generalizing i with
  | atom a => rfl
  | rel r xs => exact instantiateRel_sound τ i true r xs ν
  | tp v =>
      simp [instantiatePlan, QFLinearFormula.sat, ConstAffineAtom.eval, ConstAffineExpr.eval,
        QueryPlan.sat, CmpOp.eval, eq_comm, RationalIndexedTrace.toIndexedTrace]
  | neg p ih => exact not_congr (ih i ν)
  | conj p q ihp ihq => exact and_congr (ihp i ν) (ihq i ν)
  | disj p q ihp ihq => exact or_congr (ihp i ν) (ihq i ν)
  | project p ih =>
      simp only [instantiatePlan, ← symbolicElim1_sound, QueryPlan.sat]
      exact exists_congr (fun z => ih i (extend ν z))
  | adom p ih =>
      simp only [instantiatePlan, sat_orAll, List.mem_map, exists_exists_and_eq_and, sat_subst,
        ConstAffineExpr.eval, QueryPlan.sat, ih]
      constructor
      · rintro ⟨q, hq, hs⟩
        exact ⟨q, (τ.dataDomain_mem_iff q).mpr hq, hs⟩
      · rintro ⟨_, hx, hs⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((τ.mem_dataValuesReal _).mpr hx)
        exact ⟨q, hq, hs⟩
  | prev I p ih | next I p ih =>
      simp only [instantiatePlan, QueryPlan.sat, τ.toIndexedTrace_ts, τ.toIndexedTrace_len,
        ← containsQ_delta]
      split
      · split <;> simp_all
      · simp_all
  | once I p ih | eventually I p ih =>
      simp only [instantiatePlan, sat_orWindow, QueryPlan.sat, containsQ_delta, ih,
        τ.toIndexedTrace_ts, and_assoc]
      rfl
  | since I p q ihp ihq | «until» I p q ihp ihq =>
      simp only [instantiatePlan, sat_orWindow, sat_andWindow, QueryPlan.sat, QFLinearFormula.sat,
        containsQ_delta, ihp, ihq, τ.toIndexedTrace_ts, and_assoc, and_imp]
      rfl

end CRV
