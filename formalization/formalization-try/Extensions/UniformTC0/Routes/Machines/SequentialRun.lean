module

public import Extensions.UniformTC0.Routes.Machines.Sequential

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Embedding

theorem handoffCfg_eq_leftCfg (A B : BoolMachine) (c : A.Cfg)
    (rs : B.σ) (r : B.K → List Bool) (hc : c.l ≠ none) :
    handoffCfg A B c rs r = leftCfg A B c rs r := by
  cases c with
  | mk label state store =>
    cases label with
    | none => exact (hc rfl).elim
    | some l => rfl

theorem step_leftThen_of_step (A B : BoolMachine) (a z : A.Cfg)
    (rs : B.σ) (r : B.K → List Bool) (h : A.step a = some z) :
    (thenMachine A B).step (leftCfg A B a rs r) = some (handoffCfg A B z rs r) := by
  cases a with
  | mk label state store =>
    cases label with
    | none => simp [BoolMachine.step, TM2.step] at h
    | some l =>
      have hz : TM2.stepAux (A.m l) state store = z := by
        simpa [BoolMachine.step, TM2.step] using h
      rw [step_leftThenCfg, hz]

/-- A positive source run can be simulated exactly up to its reached state.
If that state is halted, the same final transition has already selected the
right program's entry label. No extra source steps are assumed. -/
theorem iterate_leftThen (A B : BoolMachine) (n : Nat)
    (a z : A.Cfg) (rs : B.σ) (r : B.K → List Bool)
    (hn : 0 < n) (h : (flip bind A.step)^[n] (some a) = some z) :
    (flip bind (thenMachine A B).step)^[n]
      (some (leftCfg A B a rs r)) = some (handoffCfg A B z rs r) := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change A.step a = some z at h
      change (thenMachine A B).step (leftCfg A B a rs r) = some (handoffCfg A B z rs r)
      exact step_leftThen_of_step A B a z rs r h
    | succ n =>
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hp : (flip bind A.step)^[n+1] (some a) with
      | none =>
        rw [hp] at h
        change none = some z at h
        contradiction
      | some p =>
        have hs : A.step p = some z := by
          rw [hp] at h
          exact h
        have hpLive : p.l ≠ none := by
          intro hlabel
          have hz : A.step p = none := by
            cases p with
            | mk lab st store =>
              simp only [TM2.Cfg.l] at hlabel
              subst lab
              rfl
          rw [hz] at hs
          contradiction
        rw [ih p (by omega) hp, handoffCfg_eq_leftCfg A B p rs r hpLive]
        simpa only [flip, Option.bind_eq_bind, Option.bind_some] using
          step_leftThen_of_step A B p z rs r hs

theorem iterate_leftThen_to_halt (A B : BoolMachine) (n : Nat)
    (a z : A.Cfg) (rs : B.σ) (r : B.K → List Bool)
    (hn : 0 < n) (_hz : z.l = none)
    (h : (flip bind A.step)^[n] (some a) = some z) :
    (flip bind (thenMachine A B).step)^[n]
      (some (leftCfg A B a rs r)) = some (handoffCfg A B z rs r) :=
  iterate_leftThen A B n a z rs r hn h

def evalsLeftThen {A B : BoolMachine} {a z : A.Cfg} {bound : Nat}
    (rs : B.σ) (r : B.K → List Bool)
    (h : EvalsToInTime A.step a (some z) bound) (hz : z.l = none)
    (hpos : 0 < h.steps) :
    EvalsToInTime (thenMachine A B).step (leftCfg A B a rs r)
      (some (handoffCfg A B z rs r)) bound :=
  { steps := h.steps
    steps_le_m := h.steps_le_m
    evals_in_steps := iterate_leftThen_to_halt A B h.steps a z rs r hpos hz h.evals_in_steps }

theorem iterate_rightThen (A B : BoolMachine) (n : Nat) (c : B.Cfg)
    (ls : A.σ) (left : A.K → List Bool) :
    (flip bind (thenMachine A B).step)^[n]
        (some (rightCfg A B c ls left)) =
      Option.map (fun c' => rightCfg A B c' ls left) ((flip bind B.step)^[n] (some c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases h : (flip bind B.step)^[n] (some c) with
    | none => rfl
    | some c' =>
      simpa only [flip, Option.map_some, Option.bind_eq_bind, Option.bind_some] using
        step_rightThenCfg A B ls left c'

def evalsRightThen {A B : BoolMachine} {a : B.Cfg} {b : Option B.Cfg} {bound : Nat}
    (ls : A.σ) (left : A.K → List Bool) (h : EvalsToInTime B.step a b bound) :
    EvalsToInTime (thenMachine A B).step (rightCfg A B a ls left)
      (b.map (fun c => rightCfg A B c ls left)) bound := by
  refine { steps := h.steps, steps_le_m := h.steps_le_m, evals_in_steps := ?_ }
  rw [iterate_rightThen,h.evals_in_steps]

theorem handoffCfg_halted (A B : BoolMachine) (z : A.Cfg)
    (rs : B.σ) (r : B.K → List Bool) (hz : z.l = none) :
    handoffCfg A B z rs r = rightCfg A B ⟨some B.main, rs, r⟩ z.var z.stk := by
  cases z with
  | mk label state store =>
    simp only at hz
    subst label
    rfl

/-- Two actual executions compose with the sum of their bounds. The right
input must already be present; copying/routing that input is a separate run. -/
def evalsThen {A B : BoolMachine} {a z : A.Cfg} {b : Option B.Cfg}
    {boundA boundB : Nat} (rs : B.σ) (r : B.K → List Bool)
    (hA : EvalsToInTime A.step a (some z) boundA) (hz : z.l = none)
    (hpos : 0 < hA.steps)
    (hB : EvalsToInTime B.step ⟨some B.main, rs, r⟩ b boundB) :
    EvalsToInTime (thenMachine A B).step (leftCfg A B a rs r)
      (b.map (fun c => rightCfg A B c z.var z.stk)) (boundA + boundB) := by
  have hleft := evalsLeftThen rs r hA hz hpos
  have hright := evalsRightThen (A := A) z.var z.stk hB
  rw [handoffCfg_halted A B z rs r hz] at hleft
  simpa only [Nat.add_comm] using
    EvalsToInTime.trans (thenMachine A B).step boundA boundB _ _ _ hleft hright

end RV.Extensions.UniformTC0.Routes.Machines.Embedding
