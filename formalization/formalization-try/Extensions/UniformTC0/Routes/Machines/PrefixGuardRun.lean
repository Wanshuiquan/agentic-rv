module

public import Extensions.UniformTC0.Routes.Machines.PrefixGuard

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.PrefixGuard

open Embedding

def inputStore (A : BoolMachine) (word : List Bool) : A.K → List Bool :=
  fun k => if k = A.k₀ then word else []

theorem inputStore_self (A : BoolMachine) (word : List Bool) : inputStore A word A.k₀ = word := by
  simp [inputStore]

theorem update_inputStore (A : BoolMachine) (old word : List Bool) :
    Function.update (inputStore A old) A.k₀ word = inputStore A word := by
  funext k
  by_cases h : k = A.k₀ <;> simp [inputStore, Function.update, h]

def cleanCfg (A : BoolMachine) (header : List Bool) (good : Bool) (word : List Bool) :
    (machine A header).Cfg where
  l := some (.inl true)
  var := (A.initialState,good)
  stk := inputStore A word

theorem step_check_match (A : BoolMachine) (header word : List Bool) :
    (machine A header).step (initList (machine A header) (header ++ word)) =
      some (embed A header (initList A.finTM2 word)) := by
  change some (TM2.stepAux (readStmt A _ header) (A.initialState,true)
    (inputStore A (header ++ word))) = _
  rw [readStmt_stepAux]
  simp only [inputStore_self, matches_append, Bool.true_and, List.drop_left,
    update_inputStore]
  rfl

theorem step_check_mismatch (A : BoolMachine) (header word : List Bool)
    (h : headerMatches header word = false) :
    (machine A header).step (initList (machine A header) word) =
      some (cleanCfg A header false (word.drop header.length)) := by
  change some (TM2.stepAux (readStmt A _ header) (A.initialState,true)
    (inputStore A word)) = _
  rw [readStmt_stepAux]
  simp only [inputStore_self, h, Bool.true_and, update_inputStore]
  rfl

theorem step_clean_cons (A : BoolMachine) (header : List Bool) (good b : Bool)
    (word : List Bool) :
    (machine A header).step (cleanCfg A header good (b :: word)) =
      some (cleanCfg A header false word) := by
  simp [machine, program, cleanCfg, FinTM2.step, TM2.step, TM2.stepAux,
    inputStore_self, update_inputStore]
  congr 2
  exact update_inputStore A (b :: word) word

theorem step_clean_nil (A : BoolMachine) (header : List Bool) (good : Bool) :
    (machine A header).step (cleanCfg A header good []) =
      some (haltList (machine A header) [false]) := by
  simp [machine, program, cleanCfg, FinTM2.step, TM2.step, TM2.stepAux,
    inputStore_self, update_inputStore, haltList]
  congr 2
  funext k
  by_cases h : k = A.k₁ <;> simp [inputStore, Function.update, h]

def cleanup (A : BoolMachine) (header : List Bool) (good : Bool) (word : List Bool) :
    EvalsToInTime (machine A header).step (cleanCfg A header good word)
      (some (haltList (machine A header) [false])) (word.length+1) := by
  induction word generalizing good with
  | nil => exact { steps := 1, evals_in_steps := step_clean_nil A header good, steps_le_m := le_rfl }
  | cons b word ih =>
    have hs : EvalsToInTime (machine A header).step (cleanCfg A header good (b :: word))
        (some (cleanCfg A header false word)) 1 :=
      { steps := 1, evals_in_steps := step_clean_cons A header good b word, steps_le_m := le_rfl }
    exact EvalsToInTime.trans (machine A header).step 1 (word.length+1) _ _ _ hs (ih false)

theorem embed_halt (A : BoolMachine) (header : List Bool) (answer : List Bool) :
    embed A header (haltList A.finTM2 answer) = haltList (machine A header) answer := rfl

/-- Correct tag selection followed by the original program, on the same
stacks and in the same finite machine. A fixed tag costs one TM2 macro-step. -/
def runMatch (A : BoolMachine) (header word : List Bool) (answer : Bool) (bound : Nat)
    (h : EvalsToInTime A.finTM2.step (initList A.finTM2 word)
      (some (haltList A.finTM2 [answer])) bound) :
    EvalsToInTime (machine A header).step
      (initList (machine A header) (header ++ word))
      (some (haltList (machine A header) [answer])) (bound+1) := by
  have hs : EvalsToInTime (machine A header).step
      (initList (machine A header) (header ++ word))
      (some (embed A header (initList A.finTM2 word))) 1 :=
    { steps := 1, evals_in_steps := step_check_match A header word, steps_le_m := le_rfl }
  have hr := runEmbedded A header h (init_to_halt_steps_pos A.finTM2 word [answer] bound h)
  have hall := EvalsToInTime.trans (machine A header).step 1 bound _ _ _ hs hr
  simpa only [embed_halt] using hall

/-- A different tag returns false and drains the unread input, so it composes
with other tag cases without leaving hidden scratch data. -/
def runMismatch (A : BoolMachine) (header word : List Bool)
    (h : headerMatches header word = false) :
    EvalsToInTime (machine A header).step (initList (machine A header) word)
      (some (haltList (machine A header) [false])) (word.length+2) := by
  have hs : EvalsToInTime (machine A header).step (initList (machine A header) word)
      (some (cleanCfg A header false (word.drop header.length))) 1 :=
    { steps := 1, evals_in_steps := step_check_mismatch A header word h, steps_le_m := le_rfl }
  have hr := cleanup A header false (word.drop header.length)
  have hall := EvalsToInTime.trans (machine A header).step 1
    ((word.drop header.length).length+1) _ _ _ hs hr
  exact { hall with
    steps_le_m := by
      apply le_trans hall.steps_le_m
      simp only [List.length_drop]
      omega }

end RV.Extensions.UniformTC0.Routes.Machines.PrefixGuard
