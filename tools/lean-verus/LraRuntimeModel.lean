module

public import CrvBlock3.RqcLRA
import all CrvBlock3.RqcLRA
import all CrvBlock3.CompilerSoundness
import all CrvBlock3.CompiledRuntime

@[expose] public section

namespace LeanVerus.LraRuntime

variable {F P T E S Q : Type*}

/-- Runtime views separate finite Rust storage from the Lean mathematical trace
and valuation. Correspondence with the concrete Lean predicates is explicit
in the soundness lemmas that consume these views. -/
structure EvalOps (F P T E : Type*) where
  traceWf : T → Bool
  traceLen : T → Nat
  envWf : E → Bool
  envLen : E → Nat
  formulaEnvLen : F → Nat
  planWf : P → Bool
  planEnvLen : P → Nat
  needsTimes : P → Bool
  timesInDomain : T → Prop
  eventTimes : T → Bool
  formulaEval : F → T → Nat → E → Prop
  planEval : P → T → Nat → E → Prop

inductive RuntimeError where
  | malformedTrace
  | malformedEnv
  | invalidPlan
  | timesNotInDomain
  | malformedInterval
  | unguardedAdom
  | nonlinearTarget
  | boundTp
  | unboundedHorizon
  deriving DecidableEq

structure InputChecks (F : Type*) where
  formulaWf : F → Bool
  guardedAdom : F → Bool
  linearTargets : F → Bool
  noBoundTp : F → Bool
  horizon : F → Option ℚ × Option ℚ

structure CompileViews (F P S : Type*) where
  horizon : F → Option ℚ × Option ℚ
  collapse : Bool → F → S
  compileBody : S → Option S
  noExR : S → Prop
  body : P → Option S
  sepTp : P → Bool
  past : P → ℚ
  future : P → ℚ

def collapseSound (ops : EvalOps F P T E) (sepTp : Bool)
    (source collapsed : F) (trace : T) (anchor : Nat) (env : E) : Prop :=
  (ops.traceWf trace = true ∧ anchor < ops.traceLen trace ∧ ops.envWf env = true ∧
    ops.formulaEnvLen source ≤ ops.envLen env ∧ (sepTp = true → ops.timesInDomain trace)) →
    (ops.formulaEval collapsed trace anchor env ↔ ops.formulaEval source trace anchor env)

def evalProjection (projectPlan : P → Q) (eval : Q → T → Nat → E → Prop)
    (plan : P) (trace : T) (anchor : Nat) (env : E) : Prop :=
  eval (projectPlan plan) trace anchor env

/-- Diagnostic precedence from the Rust API. Lean source evaluation takes a
finite index and a total valuation, so these conditions arise at the boundary. -/
def evalError (ops : EvalOps F P T E) (plan : P) (trace : T) (anchor : Nat) (env : E) :
    Option RuntimeError :=
  if !ops.traceWf trace || decide (ops.traceLen trace ≤ anchor) then some .malformedTrace
  else if !ops.envWf env then some .malformedEnv
  else if !ops.planWf plan then some .invalidPlan
  else if decide (ops.envLen env < ops.planEnvLen plan) then some .malformedEnv
  else if ops.needsTimes plan && !ops.eventTimes trace then some .timesNotInDomain
  else none

def evalSound (ops : EvalOps F P T E) (source : F) (plan : P)
    (trace : T) (anchor : Nat) (env : E) : Prop :=
  ((evalError ops plan trace anchor env).isNone = true ∧ ops.formulaEnvLen source ≤ ops.envLen env) →
    (ops.planEval plan trace anchor env ↔ ops.formulaEval source trace anchor env)

/-- Early diagnostics of the Rust compiler. A successful preflight still
leaves representation overflow and affine body compilation to later stages. -/
def inputError (checks : InputChecks F) (sepTp : Bool) (f : F) : Option RuntimeError :=
  if !checks.formulaWf f then some .malformedInterval
  else if !checks.guardedAdom f then some .unguardedAdom
  else if !checks.linearTargets f then some .nonlinearTarget
  else if !sepTp && !checks.noBoundTp f then some .boundTp
  else
    let h := checks.horizon f
    if !h.1.isSome || !h.2.isSome then some .unboundedHorizon
    else if decide (h.1.getD 0 < 0 ∨ h.2.getD 0 < 0) then some .malformedInterval
    else none

def compiled (ops : EvalOps F P T E) (views : CompileViews F P S)
    (sepTp : Bool) (f : F) (plan : P) : Prop :=
  let collapsed := views.collapse sepTp f
  let h := views.horizon f
  let body := views.compileBody collapsed
  ops.planWf plan = true ∧ views.sepTp plan = sepTp ∧
    ops.planEnvLen plan = ops.formulaEnvLen f ∧
    h.1 = some (views.past plan) ∧ h.2 = some (views.future plan) ∧
    views.noExR collapsed ∧ body.isSome = true ∧
    views.body plan = body ∧
    ∀ (trace : T) (anchor : Nat) (env : E), evalSound ops f plan trace anchor env

/-- Machine representation observations used by the Rust interface. Lean's
collapse uses unbounded indices and has no machine overflow diagnostic. -/
structure BoundaryViews (F S : Type*) where
  shape : F → S
  noExR : F → Bool
  indicesFit : Bool → S → Bool
  exactEnvLen : F → Nat
  indexMax : Nat

def collapseGuards (checks : InputChecks F) (sepTp : Bool) (f : F) : Bool × Bool :=
  (!checks.linearTargets f, !sepTp && !checks.noBoundTp f)

def collapseSuccess (ops : EvalOps F P T E) (checks : InputChecks F)
    (views : CompileViews F P S) (boundary : BoundaryViews F S)
    (sepTp : Bool) (f collapsed : F) : Prop :=
  boundary.shape collapsed = views.collapse sepTp f ∧
    boundary.noExR collapsed = true ∧
    ops.formulaEnvLen collapsed ≤ ops.formulaEnvLen f ∧
    (checks.formulaWf f = true → checks.formulaWf collapsed = true) ∧
    ∀ (trace : T) (anchor : Nat) (env : E), collapseSound ops sepTp f collapsed trace anchor env

def indexFailure (boundary : BoundaryViews F S) (sepTp : Bool) (f : F) : Bool :=
  !boundary.indicesFit sepTp (boundary.shape f)

def compileObservations (ops : EvalOps F P T E) (checks : InputChecks F)
    (views : CompileViews F P S) (boundary : BoundaryViews F S)
    (sepTp : Bool) (f : F) (plan : P) : Option RuntimeError × Prop × Prop × Bool :=
  (inputError checks sepTp f, boundary.indexMax < boundary.exactEnvLen f,
    compiled ops views sepTp f plan, (views.compileBody (views.collapse sepTp f)).isNone)

def evalObservations (ops : EvalOps F P T E) (plan : P) (trace : T) (anchor : Nat)
    (env : E) : Option RuntimeError × Prop :=
  (evalError ops plan trace anchor env, ops.planEval plan trace anchor env)

theorem evalError_none {ops : EvalOps F P T E} {plan : P} {trace : T} {anchor : Nat} {env : E}
    (h : (evalError ops plan trace anchor env).isNone = true) :
    anchor < ops.traceLen trace ∧ (ops.needsTimes plan = true → ops.eventTimes trace = true) := by
  unfold evalError at h
  split at h
  · contradiction
  rename_i hTrace
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hTimes
  constructor
  · apply lt_of_not_ge
    intro bound
    exact hTrace (by simp [bound])
  · intro hn
    cases he : ops.eventTimes trace
    · exact False.elim (hTimes (by simp [hn, he]))
    · rfl

/-- The Philly affine plan is the affine alternative of the Lean CTRA plan.
Both evaluators use the same anchored window and the same affine program. -/
def asCtra {σ : RV.Vocabulary} {V : Type} (plan : CRV.LraPhillyPlan σ V) : CRV.CTRAPlan σ V :=
  ⟨.affine plan.body, plan.past, plan.future, plan.pastNonnegative, plan.futureNonnegative⟩

theorem evalProjection_affine {σ : RV.Vocabulary} {V : Type}
    (plan : CRV.LraPhillyPlan σ V) (τ : CRV.RationalIndexedTrace σ) (i : Fin τ.len) (ν : V → ℚ) :
    CRV.evalPlan (asCtra plan) τ i ν = CRV.evalLraPhillyPlan plan τ i ν := by
  let w := τ.window i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  let j := τ.windowIndex i plan.past plan.future plan.pastNonnegative plan.futureNonnegative
  change CRV.evalLocal w j ν plan.body = CRV.QFLinearFormula.evalQFormula ν (CRV.instantiatePlan w j plan.body)
  apply Bool.eq_iff_iff.mpr
  rw [CRV.evalLocal_sound]
  exact ((CRV.QFLinearFormula.evalQ_iff ν _).trans (CRV.instantiatePlan_sound w plan.body j _)).symm

theorem collapseSound_lean {σ : RV.Vocabulary} {V : Type}
    (ops : EvalOps (CRV.CoreFormula σ V) P (CRV.IndexedTrace σ) (V → ℝ))
    (sep : Bool) (f : CRV.CoreFormula σ V) (τ : CRV.IndexedTrace σ) (a : Nat) (ν : V → ℝ)
    (hlen : ops.traceLen τ = τ.len)
    (hlin : CRV.hasLinearExRTargets f = true)
    (htp : sep = false → CRV.noBoundRealLraTp f = true)
    (hdom : ops.timesInDomain τ → CRV.LraTimesInDataDomain τ)
    (hEval : ∀ (p : CRV.CoreFormula σ V) (i : Fin τ.len),
      ops.formulaEval p τ i.val ν ↔ p.sat τ i ν) :
    collapseSound ops sep f (CRV.rqcCollapseLraPhilly sep f) τ a ν := by
  intro ⟨_, hb, _, _, h⟩
  let i : Fin τ.len := ⟨a, hlen ▸ hb⟩
  exact (hEval _ i).trans <|
    (CRV.rqcCollapseLraPhilly_sound sep τ f hlin (fun hs => hdom (h hs)) htp i ν).trans
      (hEval f i).symm

theorem evalSound_lean {σ : RV.Vocabulary} {V : Type}
    (ops : EvalOps (CRV.CoreFormula σ V) (CRV.LraPhillyPlan σ V) (CRV.RationalIndexedTrace σ) (V → ℚ))
    (sep : Bool) (f : CRV.CoreFormula σ V) (p : CRV.LraPhillyPlan σ V)
    (τ : CRV.RationalIndexedTrace σ) (a : Nat) (ν : V → ℚ)
    (hCompile : CRV.compileLraPhillyRqc sep f = .ok p)
    (hlen : ops.traceLen τ = τ.len) (hsep : ops.needsTimes p = sep)
    (hEvent : ops.eventTimes τ = true → CRV.LraEventTimesInSnapshot τ.toIndexedTrace)
    (hFormula : ∀ i : Fin τ.len, ops.formulaEval f τ i.val ν ↔
      f.sat τ.toIndexedTrace i (fun v => (ν v : ℝ)))
    (hPlan : ∀ i : Fin τ.len, ops.planEval p τ i.val ν ↔ CRV.evalPlan (asCtra p) τ i ν = true) :
    evalSound ops f p τ a ν := by
  intro ⟨ok, _⟩
  obtain ⟨bound, hneed⟩ := evalError_none ok
  let i : Fin τ.len := ⟨a, hlen ▸ bound⟩
  have domain (hs : sep = true) : CRV.LraEventTimesInSnapshot τ.toIndexedTrace :=
    hEvent (hneed (hsep.trans hs))
  exact (hPlan i).trans <| by
    rw [evalProjection_affine]
    exact (CRV.compileLraPhillyRqc_sound sep f p hCompile τ domain i ν).trans (hFormula i).symm

def leanInputChecks {σ : RV.Vocabulary} {V : Type} : InputChecks (CRV.CoreFormula σ V) :=
  ⟨CRV.wellFormedQ, CRV.guardedAdomQ, CRV.hasLinearExRTargets, CRV.noBoundRealLraTp, CRV.horizon⟩

/-- Compilation success establishes the exact structural results checked by
the Rust view. Rust-specific layout and AST correspondences are separate. -/
theorem compiled_shape {σ : RV.Vocabulary} {V : Type} (sep : Bool) (f : CRV.CoreFormula σ V)
    (plan : CRV.LraPhillyPlan σ V) (h : CRV.compileLraPhillyRqc sep f = .ok plan) :
    inputError leanInputChecks sep f = none ∧
    CRV.horizon f = (some plan.past, some plan.future) ∧
    CRV.compileBody (CRV.rqcCollapseLraPhilly sep f) = some plan.body ∧
    CRV.lraNoExR (CRV.rqcCollapseLraPhilly sep f) = true := by
  unfold CRV.compileLraPhillyRqc at h
  unfold inputError leanInputChecks
  dsimp only
  split at h
  · contradiction
  rename_i hw
  split at h
  · contradiction
  rename_i hg
  split at h
  · contradiction
  rename_i hl
  split at h
  · contradiction
  rename_i ht
  split at h
  · rename_i dm dp hh
    split at h
    · rename_i hnonneg
      split at h
      · rename_i q hq
        cases h
        have hmath : ¬ (dm < 0 ∨ dp < 0) :=
          not_or.mpr ⟨not_lt_of_ge hnonneg.1, not_lt_of_ge hnonneg.2⟩
        simp [hw, hg, hl, ht, hh, hq, hmath, CRV.rqcCollapseLraPhilly_noExR]
      · contradiction
    · contradiction
  · contradiction

end LeanVerus.LraRuntime
