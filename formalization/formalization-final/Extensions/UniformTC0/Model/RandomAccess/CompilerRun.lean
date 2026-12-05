module

public import Extensions.UniformTC0.Model.RandomAccess.CompilerSimulation

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess
namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)

noncomputable local instance runKDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq
local instance runLambdaFintype : Fintype S.tm.Λ := S.tm.ΛFin
noncomputable local instance runLambdaDecidableEq : DecidableEq S.tm.Λ := Classical.decEq _
noncomputable local instance runStmtDecidableEq :
    DecidableEq (TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ) := Classical.decEq _

def stmtCost : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ → Nat
  | .push _ _ q => stmtCost q + 2
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtCost q + 1
  | .branch _ q r => max (stmtCost q) (stmtCost r) + 1
  | .goto _ | .halt => 1

noncomputable def representedCfg (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (c : S.tm.Cfg) : Standard.Config S.compile :=
  match c.l with
  | some l => S.simConfig word input scratchTape addressTape free c.var (S.root l) c.stk
  | none => S.answeredConfig word input scratchTape addressTape free
      ((c.stk S.tm.k₁).head?.map S.outputAlphabet |>.getD false) c.stk

def EvalsToInTime.mono {M : Standard.Machine} {word : List Bool}
    {a : Standard.Config M} {b : Option (Standard.Config M)} {m n : Nat}
    (h : EvalsToInTime (M.step word) a b m) (hmn : m ≤ n) :
    EvalsToInTime (M.step word) a b n :=
  { h with steps_le_m := h.steps_le_m.trans hmn }

noncomputable def runStmt
    (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ)
    (hq : some q ∈ TM2.stmts S.tm.m Finset.univ)
    (free : S.tm.K → Nat) (state : S.tm.σ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    Σ free' : S.tm.K → Nat,
      EvalsToInTime (S.compile.step word)
        (S.simConfig word input scratchTape addressTape free state (S.point q hq) stores)
        (some (S.representedCfg word input scratchTape addressTape free'
          (TM2.stepAux q state stores)))
        (S.stmtCost q) := by
  induction q generalizing free state stores with
  | push k f q ih =>
      let hchild : some q ∈ TM2.stmts S.tm.m Finset.univ :=
        TM2.stmts_trans (Finset.mem_insert_of_mem TM2.stmts₁_self) hq
      let free₁ := Function.update free k (free k - 1)
      let stores₁ := Function.update stores k (f state :: stores k)
      obtain ⟨free', hrest⟩ := ih hchild free₁ state stores₁
      refine ⟨free', ?_⟩
      have hfirst := S.run_push word input scratchTape addressTape free state k f q hq stores
      have h := EvalsToInTime.trans (S.compile.step word) 2 (S.stmtCost q)
        _ _ _ hfirst hrest
      simpa [stmtCost, hchild, free₁, stores₁, point, descend] using h
  | peek k f q ih =>
      let hchild : some q ∈ TM2.stmts S.tm.m Finset.univ :=
        TM2.stmts_trans (Finset.mem_insert_of_mem TM2.stmts₁_self) hq
      let state₁ := f state (stores k).head?
      obtain ⟨free', hrest⟩ := ih hchild free state₁ stores
      refine ⟨free', ?_⟩
      have hfirst := oneStandardStep S.compile word
        (S.step_peek word input scratchTape addressTape free state k f q hq stores)
      have h := EvalsToInTime.trans (S.compile.step word) 1 (S.stmtCost q)
        _ _ _ hfirst hrest
      simpa [stmtCost, hchild, state₁, point, descend] using h
  | pop k f q ih =>
      let hchild : some q ∈ TM2.stmts S.tm.m Finset.univ :=
        TM2.stmts_trans (Finset.mem_insert_of_mem TM2.stmts₁_self) hq
      cases hs : stores k with
      | nil =>
          let state₁ := f state none
          let stores₁ := Function.update stores k []
          have hstores : stores₁ = stores := by
            funext j
            by_cases hkj : k = j
            · subst j
              simp [stores₁, hs]
            · simp only [stores₁, Function.update]
              exact dif_neg (fun h => hkj h.symm)
          obtain ⟨free', hrest⟩ := ih hchild free state₁ stores
          refine ⟨free', ?_⟩
          have hfirst := oneStandardStep S.compile word
            (S.step_pop_nil word input scratchTape addressTape free state k f q hq stores hs)
          have h := EvalsToInTime.trans (S.compile.step word) 1 (S.stmtCost q)
            _ _ _ hfirst hrest
          simpa [stmtCost, hchild, state₁, stores₁, hstores, point, descend, hs] using h
      | cons value tail =>
          let free₁ := Function.update free k (free k + 1)
          let state₁ := f state (some value)
          let stores₁ := Function.update stores k tail
          obtain ⟨free', hrest⟩ := ih hchild free₁ state₁ stores₁
          refine ⟨free', ?_⟩
          have hfirst := oneStandardStep S.compile word
            (S.step_pop_cons word input scratchTape addressTape free state k f q hq
              stores value tail hs)
          have h := EvalsToInTime.trans (S.compile.step word) 1 (S.stmtCost q)
            _ _ _ hfirst hrest
          simpa [stmtCost, hchild, free₁, state₁, stores₁, point, descend, hs] using h
  | load f q ih =>
      let hchild : some q ∈ TM2.stmts S.tm.m Finset.univ :=
        TM2.stmts_trans (Finset.mem_insert_of_mem TM2.stmts₁_self) hq
      obtain ⟨free', hrest⟩ := ih hchild free (f state) stores
      refine ⟨free', ?_⟩
      have hfirst := oneStandardStep S.compile word
        (S.step_load word input scratchTape addressTape free state f q hq stores)
      have h := EvalsToInTime.trans (S.compile.step word) 1 (S.stmtCost q)
        _ _ _ hfirst hrest
      simpa [stmtCost, hchild, point, descend] using h
  | branch f q r ihq ihr =>
      let hq' : some q ∈ TM2.stmts S.tm.m Finset.univ :=
        TM2.stmts_trans
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self)) hq
      let hr' : some r ∈ TM2.stmts S.tm.m Finset.univ :=
        TM2.stmts_trans
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self)) hq
      cases hf : f state with
      | false =>
          obtain ⟨free', hrest⟩ := ihr hr' free state stores
          refine ⟨free', ?_⟩
          have hfirst := oneStandardStep S.compile word
            (S.step_branch word input scratchTape addressTape free state f q r hq stores)
          have hfirst' := hfirst
          simp [hf, hq', hr', point, descend] at hfirst'
          have h := EvalsToInTime.trans (S.compile.step word) 1 (S.stmtCost r)
            _ _ _ hfirst' hrest
          have hm : S.stmtCost r + 1 ≤ S.stmtCost (.branch f q r) := by
            simp [stmtCost]
          have hbase : EvalsToInTime (S.compile.step word)
              (S.simConfig word input scratchTape addressTape free state
                (S.point (.branch f q r) hq) stores)
              (some (S.representedCfg word input scratchTape addressTape free'
                (TM2.stepAux r state stores))) (S.stmtCost r + 1) := by
            simpa [hf, hq', hr', point, descend] using h
          have hmrun := EvalsToInTime.mono hbase hm
          simpa [TM2.stepAux, hf] using hmrun
      | true =>
          obtain ⟨free', hrest⟩ := ihq hq' free state stores
          refine ⟨free', ?_⟩
          have hfirst := oneStandardStep S.compile word
            (S.step_branch word input scratchTape addressTape free state f q r hq stores)
          have hfirst' := hfirst
          simp [hf, hq', hr', point, descend] at hfirst'
          have h := EvalsToInTime.trans (S.compile.step word) 1 (S.stmtCost q)
            _ _ _ hfirst' hrest
          have hm : S.stmtCost q + 1 ≤ S.stmtCost (.branch f q r) := by
            simp [stmtCost]
          have hbase : EvalsToInTime (S.compile.step word)
              (S.simConfig word input scratchTape addressTape free state
                (S.point (.branch f q r) hq) stores)
              (some (S.representedCfg word input scratchTape addressTape free'
                (TM2.stepAux q state stores))) (S.stmtCost q + 1) := by
            simpa [hf, hq', hr', point, descend] using h
          have hmrun := EvalsToInTime.mono hbase hm
          simpa [TM2.stepAux, hf] using hmrun
  | goto f =>
      refine ⟨free, ?_⟩
      have h := oneStandardStep S.compile word
        (S.step_goto word input scratchTape addressTape free state f hq stores)
      simpa [stmtCost, representedCfg, TM2.stepAux, point, root] using h
  | halt =>
      refine ⟨free, ?_⟩
      have h := oneStandardStep S.compile word
        (S.step_halt word input scratchTape addressTape free state hq stores)
      simpa [stmtCost, representedCfg, TM2.stepAux, point] using h

end FiniteAlphabetTM2
end RV.Extensions.UniformTC0.Model.RandomAccess

namespace RV.Extensions.UniformTC0.Model.RandomAccess
namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)

noncomputable local instance run2KDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq
local instance run2LambdaFintype : Fintype S.tm.Λ := S.tm.ΛFin
noncomputable local instance run2LambdaDecidableEq : DecidableEq S.tm.Λ := Classical.decEq _

/-- A machine-dependent finite upper bound on the number of ordinary transitions
used to interpret one source TM2 transition. -/
noncomputable def macroCost : Nat :=
  ∑ l : S.tm.Λ, S.stmtCost (S.tm.m l)

private theorem stmtCost_pos (q : TM2.Stmt S.tm.Γ S.tm.Λ S.tm.σ) : 0 < S.stmtCost q := by
  induction q <;> simp [stmtCost, *] <;> omega

 theorem stmtCost_le_macroCost (l : S.tm.Λ) :
    S.stmtCost (S.tm.m l) ≤ S.macroCost := by
  classical
  unfold macroCost
  exact Finset.single_le_sum (f := fun i => S.stmtCost (S.tm.m i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ l)

noncomputable def runMacro (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (free : S.tm.K → Nat) (state : S.tm.σ) (label : S.tm.Λ)
    (stores : ∀ k, List (S.tm.Γ k)) :
    Σ free' : S.tm.K → Nat,
      EvalsToInTime (S.compile.step word)
        (S.representedCfg word input scratchTape addressTape free
          ⟨some label, state, stores⟩)
        (some (S.representedCfg word input scratchTape addressTape free'
          (TM2.stepAux (S.tm.m label) state stores))) S.macroCost := by
  obtain ⟨free', h⟩ := S.runStmt word input scratchTape addressTape
    (S.tm.m label) (S.root label).2 free state stores
  refine ⟨free', ?_⟩
  have hm := EvalsToInTime.mono h (S.stmtCost_le_macroCost label)
  have hp : S.point (S.tm.m label) (S.root label).2 = S.root label := by
    apply Subtype.ext
    rfl
  simpa [representedCfg, hp] using hm

/-- Iterating `n` source TM2 macro steps is simulated by at most `n * macroCost`
ordinary local transitions.  The free blank prefix of each simulated stack may
change, but the represented source configuration is exact. -/
noncomputable def runSteps (word : List Bool) (input : Standard.Tape Bool)
    (scratchTape addressTape : Standard.Tape S.Symbol)
    (n : Nat) (start target : S.tm.Cfg) (free : S.tm.K → Nat)
    (hiter : (flip bind S.tm.step)^[n] start = some target) :
    Σ free' : S.tm.K → Nat,
      EvalsToInTime (S.compile.step word)
        (S.representedCfg word input scratchTape addressTape free start)
        (some (S.representedCfg word input scratchTape addressTape free' target))
        (n * S.macroCost) := by
  induction n generalizing start free with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hiter
      subst target
      refine ⟨free, ?_⟩
      simpa using EvalsToInTime.refl (S.compile.step word)
        (S.representedCfg word input scratchTape addressTape free start)
  | succ n ih =>
      cases start with
      | mk label state stores =>
        cases label with
        | none =>
            have hnone : ∀ m : Nat,
                (flip bind S.tm.step)^[m] (none : Option S.tm.Cfg) = none := by
              intro m
              induction m with
              | zero => rfl
              | succ m ih =>
                  rw [Function.iterate_succ_apply]
                  change (flip bind S.tm.step)^[m] none = none
                  exact ih
            rw [Function.iterate_succ_apply] at hiter
            change (flip bind S.tm.step)^[n] none = some target at hiter
            rw [hnone] at hiter
            contradiction
        | some label =>
            let next := TM2.stepAux (S.tm.m label) state stores
            have htail : (flip bind S.tm.step)^[n] (some next) = some target := by
              rw [Function.iterate_succ_apply] at hiter
              change (flip bind S.tm.step)^[n] (some next) = some target at hiter
              exact hiter
            obtain ⟨free₁, hfirst⟩ :=
              S.runMacro word input scratchTape addressTape free state label stores
            obtain ⟨free₂, hrest⟩ := ih next free₁ htail
            refine ⟨free₂, ?_⟩
            have h := EvalsToInTime.trans (S.compile.step word)
              S.macroCost (n * S.macroCost) _ _ _ hfirst hrest
            simpa [Nat.succ_mul, Nat.add_comm] using h

end FiniteAlphabetTM2
end RV.Extensions.UniformTC0.Model.RandomAccess
