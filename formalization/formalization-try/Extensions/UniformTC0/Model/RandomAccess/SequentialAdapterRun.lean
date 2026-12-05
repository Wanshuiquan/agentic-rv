module

public import Extensions.UniformTC0.Model.RandomAccess.SequentialAdapter

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess

def oneStep (M : FinTM2) {source target : AdapterCfg M}
    (h : adapterStep M source = some target) :
    EvalsToInTime (adapterStep M) source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

/-- Copy the unread input suffix to the reverse work stack, accounting for the
one transition that detects the right endmarker. -/
def scanWord (M : FinTM2) (left word reverse : List (M.Γ M.k₀)) (sim : M.Cfg) :
    EvalsToInTime (adapterStep M)
      ⟨.copy, ⟨left, word⟩, reverse, sim⟩
      (some ⟨.restore, ⟨word.reverse ++ left, []⟩,
        word.reverse ++ reverse, sim⟩)
      (word.length + 1) := by
  induction word generalizing left reverse with
  | nil =>
      simpa using oneStep M (adapterStep_copy_nil M left reverse sim)
  | cons bit word ih =>
      have hfirst := oneStep M
        (adapterStep_copy_cons M left reverse bit word sim)
      have hrest := ih (bit :: left) (bit :: reverse)
      have h := EvalsToInTime.trans (adapterStep M) 1 (word.length + 1)
        _ _ _ hfirst hrest
      convert h using 1 <;> simp [List.reverse_cons, List.append_assoc]

/-- Restore a reversed word onto the simulated input stack. -/
def restoreWord (M : FinTM2) (input : InputTape (M.Γ M.k₀))
    (reverse : List (M.Γ M.k₀)) (sim : M.Cfg) :
    EvalsToInTime (adapterStep M)
      ⟨.restore, input, reverse, sim⟩
      (some ⟨.simulate, input, [],
        ({ sim with stk := (Function.update sim.stk M.k₀
          (reverse.reverse ++ sim.stk M.k₀)) } : M.Cfg)⟩)
      (reverse.length + 1) := by
  induction reverse generalizing sim with
  | nil =>
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
      rw [Function.update_eq_self]
      exact oneStep M (adapterStep_restore_nil M input sim)
  | cons bit reverse ih =>
      have hfirst := oneStep M
        (adapterStep_restore_cons M input bit reverse sim)
      let sim' : M.Cfg :=
        { sim with stk := Function.update sim.stk M.k₀ (bit :: sim.stk M.k₀) }
      have hrest := ih sim'
      have h := EvalsToInTime.trans (adapterStep M) 1 (reverse.length + 1)
        _ _ _ hfirst hrest
      convert h using 1
      simp [sim', List.reverse_cons, List.append_assoc, Function.update]


@[simp] theorem initList_empty_input (M : FinTM2) :
    (initList M []).stk M.k₀ = [] := by
  simp [initList]

@[simp] theorem initList_replace_store (M : FinTM2)
    (word : List (M.Γ M.k₀)) :
    ({ initList M [] with stk := (initList M word).stk } : M.Cfg) =
      initList M word := by
  rfl

@[simp] theorem update_initList_empty (M : FinTM2)
    (word : List (M.Γ M.k₀)) :
    Function.update (initList M []).stk M.k₀ word = (initList M word).stk := by
  funext k
  by_cases hk : k = M.k₀
  · subst k
    simp [initList, Function.update]
  · simp [initList, Function.update, hk]

/-- Copying the read-only input produces exactly Mathlib's ordinary initial
stack configuration. -/
def copyInput (M : FinTM2) (word : List (M.Γ M.k₀)) :
    EvalsToInTime (adapterStep M) (adapterInit M word)
      (some (simulatedCfg M word (initList M word))) (2 * word.length + 2) := by
  have hs := scanWord M [] word [] (initList M [])
  have hr := restoreWord M ⟨word.reverse, []⟩ word.reverse (initList M [])
  have hs' : EvalsToInTime (adapterStep M) (adapterInit M word)
      (some ⟨.restore, ⟨word.reverse, []⟩, word.reverse, initList M []⟩)
      (word.length + 1) := by
    simpa [adapterInit, InputTape.initial] using hs
  have h := EvalsToInTime.trans (adapterStep M)
    (word.length + 1) (word.reverse.length + 1) _ _ _ hs' hr
  have hfinal : EvalsToInTime (adapterStep M) (adapterInit M word)
      (some (simulatedCfg M word (initList M word)))
      (word.reverse.length + 1 + (word.length + 1)) := by
    simpa [simulatedCfg] using h
  have hle : hfinal.steps ≤ 2 * word.length + 2 := by
    have hh := hfinal.steps_le_m
    simp at hh ⊢
    omega
  exact ⟨hfinal.toEvalsTo, hle⟩

/-- Once copying is complete, adapter iteration is exactly framed TM2
iteration. This is a macro-step simulation; lowering each fixed TM2 statement
to ordinary tape-head transitions is a separate compiler theorem. -/
theorem iterate_simulate (M : FinTM2) (n : Nat)
    (input : InputTape (M.Γ M.k₀)) (reverse : List (M.Γ M.k₀)) (c : M.Cfg) :
    (flip bind (adapterStep M))^[n] (some ⟨.simulate, input, reverse, c⟩) =
      Option.map (fun c' => (⟨.simulate, input, reverse, c'⟩ : AdapterCfg M))
        ((flip bind M.step)^[n] (some c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases h : (flip bind M.step)^[n] (some c) with
      | none => rfl
      | some c' =>
        simpa only [flip, Option.map_some, Option.bind_eq_bind, Option.bind_some] using
          adapterStep_simulate M input reverse c'

/-- Exact bounded execution lift after the input-copy phase. -/
def simulateRun (M : FinTM2) (word : List (M.Γ M.k₀))
    {a : M.Cfg} {b : Option M.Cfg} {bound : Nat}
    (h : EvalsToInTime M.step a b bound) :
    EvalsToInTime (adapterStep M) (simulatedCfg M word a)
      (b.map (simulatedCfg M word)) bound := by
  refine { steps := h.steps, steps_le_m := h.steps_le_m, evals_in_steps := ?_ }
  simpa [simulatedCfg] using iterate_simulate M h.steps ⟨word.reverse, []⟩ [] a |>.trans
    (congrArg (Option.map (simulatedCfg M word)) h.evals_in_steps)

/-- Complete macro-adapter execution. The explicit read-only input conversion
costs exactly `2 * length + 2`; the simulated TM2 bound is then preserved. -/
def adapterRun (M : FinTM2) (word : List (M.Γ M.k₀))
    {target : Option M.Cfg} {bound : Nat}
    (h : EvalsToInTime M.step (initList M word) target bound) :
    EvalsToInTime (adapterStep M) (adapterInit M word)
      (target.map (simulatedCfg M word)) ((2 * word.length + 2) + bound) :=
  by
    simpa [Nat.add_comm] using
      EvalsToInTime.trans (adapterStep M) (2 * word.length + 2) bound _ _ _
        (copyInput M word) (simulateRun M word h)

end RV.Extensions.UniformTC0.Model.RandomAccess
