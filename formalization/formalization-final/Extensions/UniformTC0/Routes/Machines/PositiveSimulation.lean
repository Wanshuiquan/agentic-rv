module

public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines

/-- A simulator may translate a terminal source configuration to a continuation
label. As long as it agrees with ordinary embedding at live source states,
every positive source run lifts with exactly the same step count. -/
theorem positive_simulation {α β : Type} (source : α → Option α)
    (target : β → Option β) (entry finish : α → β)
    (hstep : ∀ a z, source a = some z → target (entry a) = some (finish z))
    (halign : ∀ a z, source a = some z → finish a = entry a)
    (steps : Nat) (a z : α) (hpos : 0 < steps)
    (h : (flip bind source)^[steps] (some a) = some z) :
    (flip bind target)^[steps] (some (entry a)) = some (finish z) := by
  induction steps generalizing z with
  | zero => omega
  | succ steps ih =>
    cases steps with
    | zero =>
      change source a = some z at h
      change target (entry a) = some (finish z)
      exact hstep a z h
    | succ steps =>
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hp : (flip bind source)^[steps+1] (some a) with
      | none =>
        rw [hp] at h
        change none = some z at h
        contradiction
      | some p =>
        have hs : source p = some z := by rw [hp] at h; exact h
        rw [ih p (by omega) hp,halign p z hs]
        exact hstep p z hs

/-- Bounded version of the continuation-aware simulation, preserving the
source witness's exact number of steps and its time bound. -/
def positiveSimulationRun {α β : Type} (source : α → Option α)
    (target : β → Option β) (entry finish : α → β)
    (hstep : ∀ a z, source a = some z → target (entry a) = some (finish z))
    (halign : ∀ a z, source a = some z → finish a = entry a)
    {a z : α} {bound : Nat} (h : EvalsToInTime source a (some z) bound)
    (hpos : 0 < h.steps) : EvalsToInTime target (entry a) (some (finish z)) bound :=
  { steps := h.steps
    steps_le_m := h.steps_le_m
    evals_in_steps := positive_simulation source target entry finish hstep halign
      h.steps a z hpos h.evals_in_steps }

/-- Canonical input and halt configurations have different control labels,
so a canonical successful computation always has a positive step witness. -/
theorem init_to_halt_steps_pos (M : FinTM2)
    (input : List (M.Γ M.k₀)) (output : List (M.Γ M.k₁)) (bound : Nat)
    (h : EvalsToInTime M.step (initList M input) (some (haltList M output)) bound) :
    0 < h.steps := by
  by_contra hn
  have hz : h.steps = 0 := by omega
  have he := h.evals_in_steps
  rw [hz] at he
  have hc : initList M input = haltList M output := Option.some.inj he
  have hl := congrArg (fun c : M.Cfg => c.l) hc
  simp [initList,haltList] at hl

end RV.Extensions.UniformTC0.Routes.Machines
