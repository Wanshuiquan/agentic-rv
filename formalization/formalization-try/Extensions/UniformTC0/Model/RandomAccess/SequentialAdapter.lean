module

public import Extensions.UniformTC0.Model.QuerySize

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess

/-- A read-only input tape is represented by the symbols strictly left of the
head (nearest first) and the suffix beginning at the head. This is the
sequential-input fragment available on every standard random-access multitape
TM; the separate address/index facility is not needed by this adapter. -/
structure InputTape (α : Type) where
  left : List α
  right : List α

namespace InputTape

def initial (word : List α) : InputTape α := ⟨[], word⟩

def advance : InputTape α → InputTape α
  | ⟨left, []⟩ => ⟨left, []⟩
  | ⟨left, x :: right⟩ => ⟨x :: left, right⟩

end InputTape

inductive Phase where | copy | restore | simulate
  deriving DecidableEq

instance : Fintype Phase := Fintype.ofList [.copy, .restore, .simulate]
  (by intro p; cases p <;> simp)

/-- Configuration of the explicit adapter. The input is copied without being
modified, then the original finite TM2 runs on its ordinary stack store. -/
structure AdapterCfg (M : FinTM2) where
  phase : Phase
  input : InputTape (M.Γ M.k₀)
  reverse : List (M.Γ M.k₀)
  sim : M.Cfg

/-- Initially all TM2 stacks are empty; the query is present only on the
read-only sequential input tape. -/
def adapterInit (M : FinTM2) (word : List (M.Γ M.k₀)) : AdapterCfg M where
  phase := .copy
  input := .initial word
  reverse := []
  sim := initList M []

/-- One macro step of the adapter. Copy and restore are genuine single-symbol
moves. In `simulate`, one fixed TM2 labelled instruction is executed. -/
def adapterStep (M : FinTM2) : AdapterCfg M → Option (AdapterCfg M)
  | c@⟨.copy, ⟨left, []⟩, reverse, sim⟩ =>
      some { c with phase := .restore }
  | c@⟨.copy, ⟨left, bit :: right⟩, reverse, sim⟩ =>
      some { c with input := ⟨bit :: left, right⟩, reverse := bit :: reverse }
  | c@⟨.restore, input, [], sim⟩ =>
      some { c with phase := .simulate }
  | c@⟨.restore, input, bit :: reverse, sim⟩ =>
      some { c with
        reverse := reverse
        sim := { sim with stk := Function.update sim.stk M.k₀ (bit :: sim.stk M.k₀) } }
  | ⟨.simulate, input, reverse, sim⟩ =>
      (M.step sim).map fun sim' => ⟨.simulate, input, reverse, sim'⟩

/-- A framed simulated configuration after the input-copy phase. -/
def simulatedCfg (M : FinTM2) (word : List (M.Γ M.k₀)) (sim : M.Cfg) : AdapterCfg M :=
  ⟨.simulate, ⟨word.reverse, []⟩, [], sim⟩

@[simp] theorem adapterStep_copy_cons (M : FinTM2)
    (left reverse : List (M.Γ M.k₀)) (bit : M.Γ M.k₀)
    (right : List (M.Γ M.k₀)) (sim : M.Cfg) :
    adapterStep M ⟨.copy, ⟨left, bit :: right⟩, reverse, sim⟩ =
      some ⟨.copy, ⟨bit :: left, right⟩, bit :: reverse, sim⟩ := rfl

@[simp] theorem adapterStep_copy_nil (M : FinTM2)
    (left reverse : List (M.Γ M.k₀)) (sim : M.Cfg) :
    adapterStep M ⟨.copy, ⟨left, []⟩, reverse, sim⟩ =
      some ⟨.restore, ⟨left, []⟩, reverse, sim⟩ := rfl

@[simp] theorem adapterStep_restore_cons (M : FinTM2)
    (input : InputTape (M.Γ M.k₀)) (bit : M.Γ M.k₀)
    (reverse : List (M.Γ M.k₀)) (sim : M.Cfg) :
    adapterStep M ⟨.restore, input, bit :: reverse, sim⟩ =
      some ⟨.restore, input, reverse,
        { sim with stk := Function.update sim.stk M.k₀ (bit :: sim.stk M.k₀) }⟩ := rfl

@[simp] theorem adapterStep_restore_nil (M : FinTM2)
    (input : InputTape (M.Γ M.k₀)) (sim : M.Cfg) :
    adapterStep M ⟨.restore, input, [], sim⟩ =
      some ⟨.simulate, input, [], sim⟩ := rfl

@[simp] theorem adapterStep_simulate (M : FinTM2)
    (input : InputTape (M.Γ M.k₀)) (reverse : List (M.Γ M.k₀)) (sim : M.Cfg) :
    adapterStep M ⟨.simulate, input, reverse, sim⟩ =
      (M.step sim).map (fun sim' => ⟨.simulate, input, reverse, sim'⟩) := rfl

end RV.Extensions.UniformTC0.Model.RandomAccess
