module

public import CrvBase
public import CrvBlock1
public import CrvBlock2
public import CrvBlock3.CompiledRuntime
public import CrvBlock3.CompilerChecks
public import CrvBlock3.ScopeTightening
public import CrvBlock3.RQCTiers
public import CrvBlock3.RationalEncoding
public import CrvBlock3.SortedCellCost
public import CrvBlock3.ParametricMatrix

@[expose] public section

namespace CRV

open RV QFLinearFormula

inductive CompileError where
  | nonAffineProduct
  | malformedInterval
  | unboundedHorizon
  | unguardedAdom
  deriving DecidableEq, Repr

inductive ExecutableQuery (σ : Vocabulary) : Type → Type 1 where
  | affine {V : Type} : QueryPlan σ V → ExecutableQuery σ V
  | parametric {V : Type} : ParametricMatrix V → ExecutableQuery σ V
  | neg {V : Type} : ExecutableQuery σ V → ExecutableQuery σ V
  | conj {V : Type} : ExecutableQuery σ V → ExecutableQuery σ V → ExecutableQuery σ V
  | disj {V : Type} : ExecutableQuery σ V → ExecutableQuery σ V → ExecutableQuery σ V
  | adom {V : Type} : ExecutableQuery σ (Option V) → ExecutableQuery σ V
  | prev {V : Type} : Interval → ExecutableQuery σ V → ExecutableQuery σ V
  | next {V : Type} : Interval → ExecutableQuery σ V → ExecutableQuery σ V
  | once {V : Type} : Interval → ExecutableQuery σ V → ExecutableQuery σ V
  | eventually {V : Type} : Interval → ExecutableQuery σ V → ExecutableQuery σ V
  | since {V : Type} : Interval → ExecutableQuery σ V → ExecutableQuery σ V → ExecutableQuery σ V
  | until {V : Type} : Interval → ExecutableQuery σ V → ExecutableQuery σ V → ExecutableQuery σ V

/-- A trace-independent query program together with its certified finite window. -/
structure CTRAPlan (σ : Vocabulary) (V : Type) where
  body : ExecutableQuery σ V
  past : ℚ
  future : ℚ
  pastNonnegative : 0 ≤ past
  futureNonnegative : 0 ≤ future

def compileBody : CoreFormula σ V → Option (QueryPlan σ V)
  | .atom a => (compileAffineAtom a).map QueryPlan.atom
  | .rel r xs => some (.rel r (fun k => .var (xs k)))
  | .tp v => some (.tp v)
  | .neg p => return .neg (← compileBody p)
  | .conj p q => return .conj (← compileBody p) (← compileBody q)
  | .disj p q => return .disj (← compileBody p) (← compileBody q)
  | .prev I p => return .prev I (← compileBody p)
  | .once I p => return .once I (← compileBody p)
  | .since I p q => return .since I (← compileBody p) (← compileBody q)
  | .next I p => return .next I (← compileBody p)
  | .eventually I p => return .eventually I (← compileBody p)
  | .until I p q => return .until I (← compileBody p) (← compileBody q)
  | .exAdom p => return .adom (← compileBody p)
  | .exR p => return .project (← compileBody p)

theorem compileBody_sound (τ : IndexedTrace σ) (p : CoreFormula σ V) :
    ∀ (i : Fin τ.len) (ν : V → ℝ) (q : QueryPlan σ V),
      compileBody p = some q → (q.sat τ i ν ↔ p.sat τ i ν) := by
  induction p <;> intro i ν q h
  all_goals
    simp only [compileBody, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  case atom a =>
    obtain ⟨qa, ha, rfl⟩ := h
    exact compileAffineAtom_sound ν ha
  all_goals
    first
    | (subst q; rfl)
    | (obtain ⟨q', hq', rfl⟩ := h; simp [QueryPlan.sat, CoreFormula.sat, *])
    | (obtain ⟨q', hq', r', hr', rfl⟩ := h; simp [QueryPlan.sat, CoreFormula.sat, *])

/-- Compile affine subtrees symbolically. The fallback runs only in contexts
where all outer values are rational, including a finite data-domain choice. -/
def compileProgram (p : CoreFormula σ V) : Option (ExecutableQuery σ V) :=
  match compileBody p.tightenRealScopes with
  | some body => some (.affine body)
  | none =>
      match p with
      | .exR body => (compileParametricMatrix body).map ExecutableQuery.parametric
      | .exAdom body => return .adom (← compileProgram body)
      | .neg body => return .neg (← compileProgram body)
      | .conj p q => return .conj (← compileProgram p) (← compileProgram q)
      | .disj p q => return .disj (← compileProgram p) (← compileProgram q)
      | .prev I p => return .prev I (← compileProgram p)
      | .next I p => return .next I (← compileProgram p)
      | .once I p => return .once I (← compileProgram p)
      | .eventually I p => return .eventually I (← compileProgram p)
      | .since I p q => return .since I (← compileProgram p) (← compileProgram q)
      | .until I p q => return .until I (← compileProgram p) (← compileProgram q)
      | _ => none

/-- The guarded, well-formed affine fragment with a finite two-sided horizon. -/
def SupportedLRA (p : CoreFormula σ V) [DecidableEq V] : Prop :=
  p.AllWellFormed ∧ EventGuardedAdom p ∧
    (∃ dm dp : ℚ, horizon p = (some dm, some dp)) ∧
    (compileProgram p).isSome

def compileLRA (p : CoreFormula σ V) : Except CompileError (CTRAPlan σ V) :=
  if !wellFormedQ p then .error .malformedInterval
  else if !guardedAdomQ p then .error .unguardedAdom
  else
    match horizon p with
    | (some dm, some dp) =>
      if h : 0 ≤ dm ∧ 0 ≤ dp then
        match compileProgram p with
        | some body => .ok ⟨body, dm, dp, h.1, h.2⟩
        | none => .error .nonAffineProduct
      else .error .malformedInterval
    | _ => .error .unboundedHorizon

private theorem compileLRA_success (p : CoreFormula σ V) (plan : CTRAPlan σ V)
    (h : compileLRA p = .ok plan) :
    wellFormedQ p = true ∧ guardedAdomQ p = true ∧
      horizon p = (some plan.past, some plan.future) ∧
      compileProgram p = some plan.body := by
  unfold compileLRA at h
  split at h
  · contradiction
  · rename_i hw
    split at h
    · contradiction
    · rename_i hg
      split at h
      · rename_i dm dp hh
        split at h
        · split at h
          · rename_i body hb
            cases h
            simpa using ⟨by simpa using hw, by simpa using hg, hh, hb⟩
          · contradiction
        · contradiction
      · contradiction

def linearizeAtomQ (ν : V → ℚ) : ConstAffineAtom (Option V) → LinearAtom1D ℚ
  | .cmp op a b =>
      let lhs := split a
      let rhs := split b
      ⟨lhs.1 - rhs.1, evalQ ν rhs.2 - evalQ ν lhs.2, op⟩

private theorem linearizeAtomQ_sound (ν : V → ℚ) (z : ℝ) (a : ConstAffineAtom (Option V)) :
    (BoolLRA.atom (V := V) (linearizeAtomQ ν a)).evalR z ↔
      a.eval (extend (fun v => (ν v : ℝ)) z) := by
  cases a with
  | cmp op a b =>
      simp only [linearizeAtomQ, BoolLRA.evalR, ConstAffineAtom.eval, split_reconstruct,
        Rat.cast_sub, evalQ_cast_local]
      exact (cmp_rearrange ..).symm

/-- Evaluate the remaining parameters while retaining the final real variable. -/
def linearizeQ (ν : V → ℚ) : QFLinearFormula (Option V) → BoolLRA ℚ V
  | .atom a => .atom (linearizeAtomQ ν a)
  | .neg p => .neg (linearizeQ ν p)
  | .conj p q => .conj (linearizeQ ν p) (linearizeQ ν q)
  | .disj p q => .disj (linearizeQ ν p) (linearizeQ ν q)

theorem linearizeQ_sound (ν : V → ℚ) (z : ℝ) (p : QFLinearFormula (Option V)) :
    (linearizeQ ν p).evalR z ↔ p.sat (extend (fun v => (ν v : ℝ)) z) := by
  induction p with
  | atom a => exact linearizeAtomQ_sound ν z a
  | neg p ih => exact not_congr ih
  | conj p q ihp ihq => exact and_congr ihp ihq
  | disj p q ihp ihq => exact or_congr ihp ihq

namespace RationalIndexedTrace

/-- Window selection uses only the timestamp and index projection of a trace. -/
def clock (τ : RationalIndexedTrace σ) : IndexedTrace σ where
  len := τ.len
  nonempty := τ.nonempty
  baseIdx := τ.baseIdx
  ts := τ.ts
  mono := τ.mono
  snapshot := fun _ _ => ∅

def sliceRange (τ : RationalIndexedTrace σ) (lo hi : Nat) (hl : lo ≤ hi) (hh : hi < τ.len) :
    RationalIndexedTrace σ where
  len := hi - lo + 1
  nonempty := by omega
  baseIdx := τ.baseIdx + lo
  ts := fun i => τ.ts ⟨lo + i.val, by omega⟩
  mono := by
    intro i j h
    apply τ.mono
    exact Nat.add_le_add_left h lo
  relations := τ.relations
  relations_complete := τ.relations_complete
  snapshot := fun i r => τ.snapshot ⟨lo + i.val, by omega⟩ r

def window (τ : RationalIndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : RationalIndexedTrace σ :=
  let ne := windowNonempty τ.clock i dm dp hm hp
  τ.sliceRange (windowLo τ.clock i dm dp ne) (windowHi τ.clock i dm dp ne)
    (windowLo_le_windowHi τ.clock i dm dp ne) (windowHi_lt_len τ.clock i dm dp ne)

def windowIndex (τ : RationalIndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) : Fin (τ.window i dm dp hm hp).len :=
  sliceIndex τ.clock i dm dp hm hp

theorem window_toIndexedTrace (τ : RationalIndexedTrace σ) (i : Fin τ.len)
    (dm dp : ℚ) (hm : 0 ≤ dm) (hp : 0 ≤ dp) :
    (τ.window i dm dp hm hp).toIndexedTrace = sliceTrace τ.toIndexedTrace i dm dp hm hp := by
  rfl

end RationalIndexedTrace

private def evalLocal (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) :
    QueryPlan σ V → Bool
  | .project p => tieredDecide1 (linearizeQ ν (instantiatePlan τ i p))
  | p => evalQFormula ν (instantiatePlan τ i p)

private theorem evalLocal_sound (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ)
    (p : QueryPlan σ V) : evalLocal τ i ν p = true ↔ p.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) := by
  cases p <;> try exact (evalQ_iff ..).trans (instantiatePlan_sound ..)
  case project p =>
    rw [evalLocal, tieredDecide1_sound]
    exact exists_congr (fun z => (linearizeQ_sound ..).trans (instantiatePlan_sound ..))

private def evalProgram (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) :
    ExecutableQuery σ V → Bool
  | .affine p => evalLocal τ i ν p
  | .parametric matrix => tieredDecide1 (matrix.instantiate ν)
  | .neg p => !evalProgram τ i ν p
  | .conj p q => evalProgram τ i ν p && evalProgram τ i ν q
  | .disj p q => evalProgram τ i ν p || evalProgram τ i ν q
  | .adom p => τ.dataValues.any (fun a => evalProgram τ i (fun o => o.elim a ν) p)
  | .prev I p =>
      if 0 < i.val then
        let j : Fin τ.len := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        containsQ I (τ.ts i - τ.ts j) && evalProgram τ j ν p
      else false
  | .next I p =>
      if h : i.val + 1 < τ.len then
        let j : Fin τ.len := ⟨i.val + 1, h⟩
        containsQ I (τ.ts j - τ.ts i) && evalProgram τ j ν p
      else false
  | .once I p => (List.finRange τ.len).any (fun j =>
      decide (j ≤ i) && containsQ I (τ.ts i - τ.ts j) && evalProgram τ j ν p)
  | .eventually I p => (List.finRange τ.len).any (fun j =>
      decide (i ≤ j) && containsQ I (τ.ts j - τ.ts i) && evalProgram τ j ν p)
  | .since I p q => (List.finRange τ.len).any (fun j =>
      decide (j ≤ i) && containsQ I (τ.ts i - τ.ts j) && evalProgram τ j ν q &&
        (List.finRange τ.len).all (fun k => if j < k ∧ k ≤ i then evalProgram τ k ν p else true))
  | .until I p q => (List.finRange τ.len).any (fun j =>
      decide (i ≤ j) && containsQ I (τ.ts j - τ.ts i) && evalProgram τ j ν q &&
        (List.finRange τ.len).all (fun k => if i ≤ k ∧ k < j then evalProgram τ k ν p else true))

private theorem evalProgram_affine_sound (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ)
    (p : CoreFormula σ V) (q : QueryPlan σ V)
    (h : compileBody p.tightenRealScopes = some q) :
    evalProgram τ i ν (.affine q) = true ↔ p.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) :=
  (evalLocal_sound τ i ν q).trans
    ((compileBody_sound τ.toIndexedTrace _ i _ q h).trans
      (CoreFormula.tightenRealScopes_sound τ.toIndexedTrace i _ p))

private theorem boolWhen_iff (p : Prop) [Decidable p] (b : Bool) :
    (if p then b else true) = true ↔ p → b = true := by
  by_cases h : p <;> simp [h]

private theorem evalProgram_sound (τ : RationalIndexedTrace σ) (p : CoreFormula σ V) :
    ∀ (i : Fin τ.len) (ν : V → ℚ) (q : ExecutableQuery σ V), compileProgram p = some q →
      (evalProgram τ i ν q = true ↔ p.sat τ.toIndexedTrace i (fun v => (ν v : ℝ))) := by
  induction p <;> intro i ν compiled h
  case atom a =>
    cases he : compileBody (CoreFormula.atom a : CoreFormula σ _).tightenRealScopes with
    | none => simp [compileProgram, he] at h
    | some body =>
      simp only [compileProgram, he, Option.some.injEq] at h
      subst compiled
      exact evalProgram_affine_sound τ i ν _ body he
  case rel r xs =>
    simp [compileProgram, CoreFormula.tightenRealScopes, compileBody] at h
    subst compiled
    exact evalProgram_affine_sound τ i ν _ _ rfl
  case tp v =>
    simp [compileProgram, CoreFormula.tightenRealScopes, compileBody] at h
    subst compiled
    exact evalProgram_affine_sound τ i ν _ _ rfl
  case exR p ih =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.map_eq_some_iff] at h)
    obtain ⟨q, hq, rfl⟩ := h
    rw [evalProgram, tieredDecide1_sound]
    exact exists_congr (fun z => compileParametricMatrix_sound p q hq τ.toIndexedTrace i ν z)
  case exAdom p ih =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    have env (a : ℚ) :
        (fun o : Option _ => ((o.elim a ν : ℚ) : ℝ)) = RV.extend (fun v => (ν v : ℝ)) (a : ℝ) :=
      funext (fun o => by cases o <;> rfl)
    simp only [evalProgram, List.any_eq_true, CoreFormula.sat]
    constructor
    · rintro ⟨a, ha, hs⟩
      refine ⟨a, (τ.dataDomain_mem_iff a).mpr ha, ?_⟩
      rw [← env]
      exact (ih i _ q hq).mp hs
    · rintro ⟨a, ha, hs⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((τ.mem_dataValuesReal a).mpr ha)
      rw [← env] at hs
      exact ⟨b, hb, (ih i _ q hq).mpr hs⟩
  case neg p ih =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp [evalProgram, Bool.eq_false_iff, CoreFormula.sat, ih i ν q hq]
  case conj p q ihp ihq =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    simp [evalProgram, CoreFormula.sat, ihp i ν p' hp, ihq i ν q' hq]
  case disj p q ihp ihq =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    simp [evalProgram, CoreFormula.sat, ihp i ν p' hp, ihq i ν q' hq]
  case prev I p ih | next I p ih =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp only [evalProgram, CoreFormula.sat, RationalIndexedTrace.toIndexedTrace_ts,
      RationalIndexedTrace.toIndexedTrace_len, ← Rat.cast_sub, ← containsQ_iff]
    split <;> simp_all [Bool.and_eq_true]
  case once I p ih | eventually I p ih =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨q, hq, rfl⟩ := h
    simp [evalProgram, CoreFormula.sat, List.any_eq_true, ih _ ν q hq,
      ← Rat.cast_sub, ← containsQ_iff, and_assoc]
    rfl
  case since I p q ihp ihq | «until» I p q ihp ihq =>
    rw [compileProgram] at h
    split at h <;> first
      | (injection h with hbody; subst compiled;
         exact evalProgram_affine_sound τ i ν _ _ (by assumption))
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h)
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    simp only [evalProgram, CoreFormula.sat, List.any_eq_true, List.all_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, boolWhen_iff,
      ihp _ ν p' hp, ihq _ ν q' hq, RationalIndexedTrace.toIndexedTrace_ts,
      RationalIndexedTrace.toIndexedTrace_len, ← Rat.cast_sub, ← containsQ_iff, and_assoc,
      and_imp, true_implies]
    rfl

/-- Execute a compiled program within the anchor's finite rational window. -/
@[no_expose] def evalPlan (plan : CTRAPlan σ V) (τ : RationalIndexedTrace σ)
    (i : Fin τ.len) (ν : V → ℚ) : Bool :=
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  evalProgram w j ν plan.body

theorem compileLRA_sound (p : CoreFormula σ V) (plan : CTRAPlan σ V)
    (h : compileLRA p = .ok plan) (τ : RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) :
    evalPlan plan τ i ν = true ↔ p.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)) := by
  classical
  obtain ⟨hw, hg, hh, hb⟩ := compileLRA_success p plan h
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let ρ := fun v => (ν v : ℝ)
  have hl := horizon_locality τ.toIndexedTrace i p ρ ((wellFormedQ_iff p).mp hw)
    ((guardedAdomQ_iff p).mp hg) hh plan.pastNonnegative plan.futureNonnegative
  exact (evalProgram_sound w p j ν plan.body hb).trans hl.symm

/-- Compatibility entry point for snapshots whose coordinates are stored as real numbers.
The rational input API above executes directly on the encoded data. -/
noncomputable def evalPlanOnIndexedTrace (plan : CTRAPlan σ V) (τ : IndexedTrace σ)
    (hτ : rationalTrace τ) (i : Fin τ.len) (ν : V → ℚ) : Bool :=
  evalPlan plan (RationalIndexedTrace.ofIndexedTrace τ hτ) i ν

theorem compileLRA_sound_indexedTrace (p : CoreFormula σ V) (plan : CTRAPlan σ V)
    (h : compileLRA p = .ok plan) (τ : IndexedTrace σ) (hτ : rationalTrace τ)
    (i : Fin τ.len) (ν : V → ℚ) :
    evalPlanOnIndexedTrace plan τ hτ i ν = true ↔ p.sat τ i (fun v => (ν v : ℝ)) := by
  have transfer (υ : IndexedTrace σ) (he : υ = τ) (j : Fin υ.len) (hj : j.val = i.val) :
      p.sat υ j (fun v => (ν v : ℝ)) ↔ p.sat τ i (fun v => (ν v : ℝ)) := by
    subst υ
    rw [Fin.ext hj]
  exact (compileLRA_sound p plan h (RationalIndexedTrace.ofIndexedTrace τ hτ) i ν).trans
    (transfer _ (toIndexedTrace_ofIndexedTrace τ hτ) i rfl)

abbrev relM1Vocabulary : RV.Vocabulary where
  Rel := Unit
  finite := inferInstance
  arity := fun _ => 1

abbrev relM1Trace (q : ℚ) : RationalIndexedTrace relM1Vocabulary where
  len := 1
  nonempty := by decide
  ts := fun _ => 0
  mono := fun _ _ _ => le_rfl
  snapshot := fun _ _ => [fun _ => q]
  relations := [()]
  relations_complete := by
    intro r
    exact List.mem_singleton.mpr (Subsingleton.elim _ _)

def relM1Query (positive : Bool) : CoreFormula relM1Vocabulary Empty :=
  let atom : CoreFormula relM1Vocabulary (Option Empty) := .rel () (fun _ => none)
  .exR (if positive then atom else .neg atom)

def relM1Matrix (q : ℚ) (positive : Bool) : BoolLRA ℚ Empty :=
  linearizeQ (fun v : Empty => nomatch v)
    (instantiateRel (relM1Trace q) 0 positive () (fun _ => .var none))

private theorem relM1Roots (q : ℚ) (positive : Bool) : (relM1Matrix q positive).rootsOf = [q] := by
  cases positive <;>
    simp [relM1Matrix, instantiateRel, instantiateTuple, orAll, andAll, List.finRange_succ,
      linearizeQ, linearizeAtomQ, BoolLRA.rootsOf, LinearAtom1D.root, split, evalQ, verum, falsum]

theorem rel_example_m1 :
    (relM1Matrix 7 true).rootsOf = [7] ∧
    (relM1Matrix 0 false).rootsOf = [0] ∧
    samplePointsQ (relM1Matrix 0 false).rootsOf = [-1, 0, 1] ∧
    tieredDecide1 (relM1Matrix 7 true) = true ∧ tieredDecide1 (relM1Matrix 0 false) = true ∧
    (relM1Query true).sat (relM1Trace 7).toIndexedTrace (0 : Fin 1) (fun v => nomatch v) ∧
    (relM1Query false).sat (relM1Trace 0).toIndexedTrace (0 : Fin 1) (fun v => nomatch v) := by
  have hpos : (relM1Query true).sat (relM1Trace 7).toIndexedTrace (0 : Fin 1) (fun v => nomatch v) := by
    refine ⟨7, ?_⟩
    apply (RationalIndexedTrace.mem_toIndexedTrace_snapshot (relM1Trace 7) 0 () (fun _ => 7)).mpr
    simp
  have hneg : (relM1Query false).sat (relM1Trace 0).toIndexedTrace (0 : Fin 1) (fun v => nomatch v) := by
    refine ⟨-1, ?_⟩
    intro h
    change (fun _ : Fin 1 => (-1 : ℝ)) ∈ (relM1Trace 0).toIndexedTrace.snapshot (0 : Fin 1) () at h
    have h' : (fun _ : Fin 1 => (-1 : ℚ)) ∈ (relM1Trace 0).snapshot 0 () := by
      apply (RationalIndexedTrace.mem_toIndexedTrace_snapshot (relM1Trace 0) 0 () _).mp
      simpa only [Rat.cast_neg, Rat.cast_one] using h
    have h₀ : (-1 : ℚ) = 0 := by
      have he : (fun _ : Fin 1 => (-1 : ℚ)) = fun _ => 0 := List.mem_singleton.mp h'
      exact congrFun he 0
    norm_num at h₀
  refine ⟨relM1Roots .., relM1Roots .., ?_, ?_, ?_, hpos, hneg⟩
  · rw [relM1Roots]
    norm_num [samplePointsQ, sortDedup, dedupSorted, dedupAfter, samplePointsK, sampleTailK]
  · obtain ⟨z, hz⟩ := hpos
    exact (tieredDecide1_sound _).mpr ⟨z, (linearizeQ_sound _ z _).mpr
      ((instantiateRel_sound _ _ true _ _ _).mpr hz)⟩
  · obtain ⟨z, hz⟩ := hneg
    exact (tieredDecide1_sound _).mpr ⟨z, (linearizeQ_sound _ z _).mpr
      ((instantiateRel_sound _ _ false _ _ _).mpr hz)⟩

end CRV
