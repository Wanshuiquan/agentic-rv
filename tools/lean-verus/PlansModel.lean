import NumericModel
import CrvBlock3.RqcLRA
import CrvBlock5.RqcLIA
import CrvBlock6.RqcNRA

namespace LeanVerus.Plans

open LeanVerus.Numeric

/-- Storage view of a compiled query and its finite window. The actual encoding
of the query stays explicit, since the current Rust query types have opaque
Verus views and the Lean query datatypes differ by logic. -/
structure Plan (Body : Type) where
  body : Body
  past : Pair
  future : Pair

namespace Plan

def wf {Body : Type} (p : Plan Body) (queryWf : Body → Prop) : Prop :=
  queryWf p.body ∧ rat_wf p.past ∧ rat_wf p.future ∧
    rat_le rat_zero p.past ∧ rat_le rat_zero p.future

def ofHorizon {Body : Type} (body : Body) (past future : ℚ) : Plan Body :=
  ⟨body, ofRat past, ofRat future⟩

theorem ofHorizon_wf {Body : Type} (body : Body) (past future : ℚ) (queryWf : Body → Prop)
    (hbody : queryWf body) (hpast : 0 ≤ past) (hfuture : 0 ≤ future) :
    (ofHorizon body past future).wf queryWf := by
  refine ⟨hbody, wf_ofRat past, wf_ofRat future, ?_, ?_⟩
  · simpa only [ofHorizon, rat_le_iff wf_zero (wf_ofRat past), value_zero, value_ofRat] using hpast
  · simpa only [ofHorizon, rat_le_iff wf_zero (wf_ofRat future), value_zero, value_ofRat] using hfuture

def ofLra {σ : RV.Vocabulary} {V Body : Type} (p : CRV.CTRAPlan σ V)
    (encode : CRV.ExecutableQuery σ V → Body) : Plan Body :=
  ofHorizon (encode p.body) p.past p.future

def ofLia {σ : RV.Vocabulary} {V Body : Type} (p : CRV.LiaCTRAPlan σ V)
    (encode : CRV.LiaExecutableQuery σ V → Body) : Plan Body :=
  ofHorizon (encode p.body) p.past p.future

def ofNra {σ : RV.Vocabulary} {V Body : Type} (p : CRV.NraCTRAPlan σ V)
    (encode : CRV.NraProgram σ V → Body) : Plan Body :=
  ofHorizon (encode p.body) p.past p.future

/-- The Lean Philly LRA plan holds a QueryPlan. Its Rust wrapper embeds the
query under the affine alternative of the CTRA plan. Encoding that alternative
into an actual Rust executable query is outside this projection theorem. -/
def ofPhillyLra {σ : RV.Vocabulary} {V Body : Type} (p : CRV.LraPhillyPlan σ V)
    (encode : CRV.ExecutableQuery σ V → Body) : Plan Body :=
  ofHorizon (encode (.affine p.body)) p.past p.future

theorem ofLra_wf {σ : RV.Vocabulary} {V Body : Type} (p : CRV.CTRAPlan σ V)
    (encode : CRV.ExecutableQuery σ V → Body) (queryWf : Body → Prop)
    (h : queryWf (encode p.body)) : (ofLra p encode).wf queryWf :=
  ofHorizon_wf _ _ _ queryWf h p.pastNonnegative p.futureNonnegative

theorem ofLia_wf {σ : RV.Vocabulary} {V Body : Type} (p : CRV.LiaCTRAPlan σ V)
    (encode : CRV.LiaExecutableQuery σ V → Body) (queryWf : Body → Prop)
    (h : queryWf (encode p.body)) : (ofLia p encode).wf queryWf :=
  ofHorizon_wf _ _ _ queryWf h p.pastNonnegative p.futureNonnegative

theorem ofNra_wf {σ : RV.Vocabulary} {V Body : Type} (p : CRV.NraCTRAPlan σ V)
    (encode : CRV.NraProgram σ V → Body) (queryWf : Body → Prop)
    (h : queryWf (encode p.body)) : (ofNra p encode).wf queryWf :=
  ofHorizon_wf _ _ _ queryWf h p.pastNonnegative p.futureNonnegative

theorem ofPhillyLra_wf {σ : RV.Vocabulary} {V Body : Type} (p : CRV.LraPhillyPlan σ V)
    (encode : CRV.ExecutableQuery σ V → Body) (queryWf : Body → Prop)
    (h : queryWf (encode (.affine p.body))) : (ofPhillyLra p encode).wf queryWf :=
  ofHorizon_wf _ _ _ queryWf h p.pastNonnegative p.futureNonnegative

end Plan

/-- The Philly Rust layouts retain compiler inputs and environment sizing.
These fields are absent from Lean's CTRA plan. The environment count depends
on how named or abstract Lean variables are encoded into Rust slots. -/
structure Collapsed (Body : Type) where
  plan : Plan Body
  sepTp : Bool
  needsTimesInDomain : Bool
  minEnvLen : Nat

namespace Collapsed

variable {Body : Type}

def body (c : Collapsed Body) : Body := c.plan.body

def past (c : Collapsed Body) : Pair := c.plan.past

def future (c : Collapsed Body) : Pair := c.plan.future

def wfLra (c : Collapsed Body) (planWf : Plan Body → Prop) (bodyMinEnv : Body → Nat) : Prop :=
  planWf c.plan ∧ c.needsTimesInDomain = c.sepTp ∧ bodyMinEnv c.body ≤ c.minEnvLen

def wfLia (c : Collapsed Body) (planWf : Plan Body → Prop) (noProject : Body → Prop)
    (bodyMinEnv : Body → Nat) : Prop :=
  planWf c.plan ∧ noProject c.body ∧ c.needsTimesInDomain = c.sepTp ∧
    bodyMinEnv c.body ≤ c.minEnvLen

def ofPlan (plan : Plan Body) (sepTp : Bool) (sourceEnvLen : Nat) : Collapsed Body :=
  ⟨plan, sepTp, sepTp, sourceEnvLen⟩

@[simp] theorem ofPlan_projects (plan : Plan Body) (sepTp : Bool) (sourceEnvLen : Nat) :
    (ofPlan plan sepTp sourceEnvLen).body = plan.body ∧
    (ofPlan plan sepTp sourceEnvLen).past = plan.past ∧
    (ofPlan plan sepTp sourceEnvLen).future = plan.future ∧
    (ofPlan plan sepTp sourceEnvLen).needsTimesInDomain = sepTp ∧
    (ofPlan plan sepTp sourceEnvLen).minEnvLen = sourceEnvLen := by
  simp [ofPlan, body, past, future]

theorem ofPlan_wfLra (plan : Plan Body) (sepTp : Bool) (sourceEnvLen : Nat)
    (planWf : Plan Body → Prop) (bodyMinEnv : Body → Nat) (hw : planWf plan)
    (hEnvironment : bodyMinEnv plan.body ≤ sourceEnvLen) :
    (ofPlan plan sepTp sourceEnvLen).wfLra planWf bodyMinEnv :=
  ⟨hw, rfl, hEnvironment⟩

/-- Lift the actual LIA compile theorem. The runtime encoder must preserve
the proved NoProject constraint and the layout must bound the body's slot
count by the source count. No assumption is imported as an axiom. -/
theorem ofLiaCompiled_wf {σ : RV.Vocabulary} {V : Type} (sepTp : Bool) (f : CRV.IntFormula σ V)
    (plan : CRV.LiaCTRAPlan σ V) (success : CRV.compileLiaPhillyRqcWith sepTp f = .ok plan)
    (encode : CRV.LiaExecutableQuery σ V → Body) (planWf : Plan Body → Prop)
    (noProject : Body → Prop) (bodyMinEnv : Body → Nat) (sourceEnvLen : Nat)
    (hp : planWf (Plan.ofLia plan encode))
    (hNoProject : ∀ q : CRV.LiaQueryPlan σ V, q.NoProject = true →
      noProject (encode (.affine q)))
    (hEnvironment : bodyMinEnv (encode plan.body) ≤ sourceEnvLen) :
    (ofPlan (Plan.ofLia plan encode) sepTp sourceEnvLen).wfLia planWf noProject bodyMinEnv := by
  obtain ⟨q, hq, hn⟩ := CRV.compileLiaPhillyRqcWith_noProject sepTp f plan success
  refine ⟨hp, ?_, rfl, hEnvironment⟩
  simpa only [ofPlan, body, Plan.ofLia, Plan.ofHorizon, hq] using hNoProject q hn

end Collapsed

end LeanVerus.Plans
