module

public import Extensions.UniformTC0.Model.RandomAccess.CompilerTape

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess
namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)

noncomputable local instance simulationKDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq
local instance simulationLambdaFintype : Fintype S.tm.Λ := S.tm.ΛFin
noncomputable local instance simulationLambdaDecidableEq : DecidableEq S.tm.Λ := Classical.decEq _
noncomputable local instance simulationStmtDecidableEq :
    DecidableEq (TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ) := Classical.decEq _

@[simp] theorem Standard.Tape.write_head (t : Standard.Tape Γ) : t.write t.head = t := by
  cases t <;> rfl

noncomputable def simConfig (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (point : S.ProgramPoint)
    (stores : ∀ k, List (S.tm.Γ k)) : Standard.Config S.compile where
  control := some (.simulate state point)
  input := input
  work
    | .inl k => S.stackTape k (free k) (stores k)
    | .inr 0 => scratchTape
    | .inr 1 => addressTape

def oneStandardStep (M : Standard.Machine) (word : List Bool)
    {source target : Standard.Config M} (h : M.step word source = some target) :
    EvalsToInTime (M.step word) source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

@[simp] theorem transition_goto (state : S.tm.σ) (f : S.tm.σ → S.tm.Λ)
    (h : some (TM2.Stmt.goto f) ∈ TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point (.goto f) h)) obs =
      S.action obs (some (.simulate state (S.root (f state)))) := by
  classical
  simp [transition, point]

@[simp] theorem transition_load (state : S.tm.σ) (f : S.tm.σ → S.tm.σ)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (TM2.Stmt.load f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point (.load f q) h)) obs =
      S.action obs (some (.simulate (f state)
        (S.descend (S.point (.load f q) h) (.load f q) q rfl
          (Finset.mem_insert_of_mem TM2.stmts₁_self)))) := by
  classical
  simp [transition, point]

theorem step_goto (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ)
    (f : S.tm.σ → S.tm.Λ)
    (h : some (TM2.Stmt.goto f) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.goto f) h) stores) =
    some (S.simConfig word input scratchTape addressTape free state
      (S.root (f state)) stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_goto, transition_load,
    action, simConfig, simulated, decodeCell_stackTape, Standard.Tape.act, Standard.Tape.move]

theorem step_load (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ)
    (f : S.tm.σ → S.tm.σ) (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.load f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.load f q) h) stores) =
    some (S.simConfig word input scratchTape addressTape free (f state)
      (S.descend (S.point (.load f q) h) (.load f q) q rfl
        (Finset.mem_insert_of_mem TM2.stmts₁_self)) stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_goto, transition_load,
    action, simConfig, simulated, decodeCell_stackTape, Standard.Tape.act, Standard.Tape.move]

@[simp] theorem transition_peek (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → Option (S.tm.Γ k) → S.tm.σ)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (TM2.Stmt.peek k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point (.peek k f q) h)) obs =
      S.action obs (some (.simulate
        (f state (S.decodeCell k (obs.work (S.simulated k))))
        (S.descend (S.point (.peek k f q) h) (.peek k f q) q rfl
          (Finset.mem_insert_of_mem TM2.stmts₁_self)))) := by
  classical
  simp [transition, point]

theorem step_peek (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → Option (S.tm.Γ k) → S.tm.σ)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.peek k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.peek k f q) h) stores) =
    some (S.simConfig word input scratchTape addressTape free
      (f state (stores k).head?)
      (S.descend (S.point (.peek k f q) h) (.peek k f q) q rfl
        (Finset.mem_insert_of_mem TM2.stmts₁_self)) stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_peek,
    action, simConfig, simulated, decodeCell_stackTape, Standard.Tape.act, Standard.Tape.move]

@[simp] theorem transition_branch (state : S.tm.σ) (f : S.tm.σ → Bool)
    (q r : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (TM2.Stmt.branch f q r) ∈ TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point (.branch f q r) h)) obs =
      S.action obs (some (.simulate state
        (if f state then
          S.descend (S.point (.branch f q r) h) (.branch f q r) q rfl
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
        else
          S.descend (S.point (.branch f q r) h) (.branch f q r) r rfl
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))))) := by
  classical
  simp [transition, point]

theorem step_branch (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (f : S.tm.σ → Bool)
    (q r : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.branch f q r) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.branch f q r) h) stores) =
    some (S.simConfig word input scratchTape addressTape free state
      (if f state then
        S.descend (S.point (.branch f q r) h) (.branch f q r) q rfl
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
      else
        S.descend (S.point (.branch f q r) h) (.branch f q r) r rfl
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self)))
      stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_branch,
    action, simConfig, simulated, decodeCell_stackTape, Standard.Tape.act, Standard.Tape.move]

noncomputable def answeredConfig (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (answer : Bool)
    (stores : ∀ k, List (S.tm.Γ k)) : Standard.Config S.compile where
  control := some (.answered answer)
  input := input
  work
    | .inl k => S.stackTape k (free k) (stores k)
    | .inr 0 => scratchTape
    | .inr 1 => addressTape

@[simp] theorem transition_halt (state : S.tm.σ)
    (h : some (TM2.Stmt.halt : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ) ∈
      TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point .halt h)) obs =
      S.action obs (some (.answered
        ((S.decodeCell S.tm.k₁ (obs.work (S.simulated S.tm.k₁))).map
          S.outputAlphabet |>.getD false))) := by
  classical
  simp [transition, point]

theorem step_halt (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ)
    (h : some (TM2.Stmt.halt : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ) ∈
      TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point .halt h) stores) =
    some (S.answeredConfig word input scratchTape addressTape free
      ((stores S.tm.k₁).head?.map S.outputAlphabet |>.getD false) stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_halt,
    action, simConfig, answeredConfig, simulated, decodeCell_stackTape,
    Standard.Tape.act, Standard.Tape.move]

@[simp] theorem result_answeredConfig (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (answer : Bool)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.result
      (S.answeredConfig word input scratchTape addressTape free answer stores) =
      some answer := rfl

@[simp] theorem transition_pop (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → Option (S.tm.Γ k) → S.tm.σ)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (TM2.Stmt.pop k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point (.pop k f q) h)) obs =
      let value := S.decodeCell k (obs.work (S.simulated k))
      {
        next := some (.simulate (f state value)
          (S.descend (S.point (.pop k f q) h) (.pop k f q) q rfl
            (Finset.mem_insert_of_mem TM2.stmts₁_self)))
        inputMove := .stay
        write := fun tape =>
          if tape = S.simulated k ∧ value.isSome then none else obs.work tape
        move := fun tape =>
          if tape = S.simulated k ∧ value.isSome then .right else .stay } := by
  classical
  simp [transition, point]

theorem step_pop_nil (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → Option (S.tm.Γ k) → S.tm.σ)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.pop k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) (hk : stores k = []) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.pop k f q) h) stores) =
    some (S.simConfig word input scratchTape addressTape free (f state none)
      (S.descend (S.point (.pop k f q) h) (.pop k f q) q rfl
        (Finset.mem_insert_of_mem TM2.stmts₁_self)) stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_pop,
    action, simConfig, simulated, decodeCell_stackTape, hk, Standard.Tape.act,
    Standard.Tape.move]

theorem step_pop_cons (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → Option (S.tm.Γ k) → S.tm.σ)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.pop k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) (value : S.tm.Γ k)
    (tail : List (S.tm.Γ k)) (hk : stores k = value :: tail) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.pop k f q) h) stores) =
    some (S.simConfig word input scratchTape addressTape
      (Function.update free k (free k + 1)) (f state (some value))
      (S.descend (S.point (.pop k f q) h) (.pop k f q) q rfl
        (Finset.mem_insert_of_mem TM2.stmts₁_self))
      (Function.update stores k tail)) := by
  classical
  simp only [Standard.Machine.step, compile, Standard.Machine.observe,
    transition_pop, simConfig, simulated, decodeCell_stackTape, hk,
    Option.isSome_some, Bool.true_eq, and_true, Option.bind_some]
  apply congrArg
  rw [Standard.Config.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext tape
  rcases tape with k' | i
  · by_cases hkk : k' = k
    · subst k'
      simpa [hk, Function.update] using
        S.pop_stackTape k (free k) value tail
    · simp [Function.update, hkk, Standard.Tape.act, Standard.Tape.move]
  · fin_cases i <;> simp [Function.update, Standard.Tape.act,
      Standard.Tape.move]

noncomputable def pushConfig (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (next : S.ProgramPoint)
    (k : S.tm.K) (value : S.tm.Γ k)
    (stores : ∀ k, List (S.tm.Γ k)) : Standard.Config S.compile := by
  classical
  let source := S.simConfig word input scratchTape addressTape free state next stores
  exact ⟨some (.pushWrite state next ⟨k, value⟩), input,
    fun tape => (source.work tape).move
      (if tape = S.simulated k then .left else .stay)⟩

@[simp] theorem transition_push (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → S.tm.Γ k) (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (TM2.Stmt.push k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (obs : Standard.Observation S.WorkTape S.Symbol) :
    S.transition (.simulate state (S.point (.push k f q) h)) obs =
      { next := some (.pushWrite state
          (S.descend (S.point (.push k f q) h) (.push k f q) q rfl
            (Finset.mem_insert_of_mem TM2.stmts₁_self)) ⟨k, f state⟩)
        inputMove := .stay
        write := obs.work
        move := fun tape => if tape = S.simulated k then .left else .stay } := by
  classical
  simp [transition, point]

theorem step_push_start (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → S.tm.Γ k) (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.push k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.push k f q) h) stores) =
    some (S.pushConfig word input scratchTape addressTape free state
      (S.descend (S.point (.push k f q) h) (.push k f q) q rfl
        (Finset.mem_insert_of_mem TM2.stmts₁_self)) k (f state) stores) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition_push,
    simConfig, pushConfig, Standard.Tape.act, Standard.Tape.write, Standard.Tape.move]
  funext tape
  rcases tape with k' | i
  · by_cases hkk : k' = k
    · subst k'; simp [simulated]
    · simp [simulated, hkk]
  · fin_cases i <;> simp [simulated]

theorem step_push_finish (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (next : S.ProgramPoint)
    (k : S.tm.K) (value : S.tm.Γ k)
    (stores : ∀ k, List (S.tm.Γ k)) :
    S.compile.step word
      (S.pushConfig word input scratchTape addressTape free state next k value stores) =
    some (S.simConfig word input scratchTape addressTape
      (Function.update free k (free k - 1)) state next
      (Function.update stores k (value :: stores k))) := by
  classical
  simp only [Standard.Machine.step, compile, Standard.Machine.observe, pushConfig,
    transition, simConfig, simulated, Option.bind_some]
  apply congrArg
  rw [Standard.Config.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext tape
  rcases tape with k' | i
  · by_cases hkk : k' = k
    · subst k'
      simpa [Function.update, Standard.Tape.act, Standard.Tape.move] using S.push_stackTape k (free k) value (stores k)
    · simp [Function.update, hkk, Standard.Tape.act, Standard.Tape.move]
  · fin_cases i <;> simp [Function.update, Standard.Tape.act, Standard.Tape.move]

noncomputable def run_push (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (k : S.tm.K)
    (f : S.tm.σ → S.tm.Γ k) (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (h : some (.push k f q) ∈ TM2.stmts S.tm.m Finset.univ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    EvalsToInTime (S.compile.step word)
      (S.simConfig word input scratchTape addressTape free state
        (S.point (.push k f q) h) stores)
      (some (S.simConfig word input scratchTape addressTape
        (Function.update free k (free k - 1)) state
        (S.descend (S.point (.push k f q) h) (.push k f q) q rfl
          (Finset.mem_insert_of_mem TM2.stmts₁_self))
        (Function.update stores k (f state :: stores k)))) 2 := by
  let next := S.descend (S.point (.push k f q) h) (.push k f q) q rfl
    (Finset.mem_insert_of_mem TM2.stmts₁_self)
  exact EvalsToInTime.trans (S.compile.step word) 1 1 _ _ _
    (oneStandardStep S.compile word (S.step_push_start word input scratchTape
      addressTape free state k f q h stores))
    (oneStandardStep S.compile word (S.step_push_finish word input scratchTape
      addressTape free state next k (f state) stores))

end FiniteAlphabetTM2
end RV.Extensions.UniformTC0.Model.RandomAccess
