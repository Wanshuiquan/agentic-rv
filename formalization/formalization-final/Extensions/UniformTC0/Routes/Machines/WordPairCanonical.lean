module

public import Extensions.UniformTC0.Routes.Machines.WordPairEmbedding
public import Extensions.UniformTC0.Routes.Machines.WordPairReplayRun
public import Extensions.UniformTC0.Routes.Machines.WordPairOutputRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.WordPair
open Embedding

/-- The replay phase leaves this fixed control-state frame. -/
def replayFrame (A B : BoolMachine) : State A B :=
  remember (remember (initialState A B) none) none

@[simp] theorem component_init_eq (A : BoolMachine) (word : List Bool) :
    initList A.finTM2 word =
      (⟨some A.main, A.initialState, Function.update (fun _ => []) A.k₀ word⟩ : A.Cfg) := by
  unfold initList
  congr 2
  funext k
  by_cases hk : k = A.k₀
  · subst k
    simp
  · simp [hk,Function.update]

theorem copyToLeft (A B : BoolMachine)  (word : List Bool) :
    cfg A B (some (leftLabel A.main)) (replayFrame A B) [] [] []
      (Function.update (fun _ => []) A.k₀ word) (Function.update (fun _ => []) B.k₀ word) =
    leftCfg A B (initList A.finTM2 word) (replayFrame A B) [] [] []
      (initList B.finTM2 word).stk := by
  rw [component_init_eq A word,component_init_eq B word]
  rfl

theorem leftToRight (A B : BoolMachine) 
    (word : List Bool) (a : List Bool) :
    leftFinishCfg A B (haltList A.finTM2 a) (replayFrame A B) [] [] []
      (initList B.finTM2 word).stk =
    rightCfg A B (initList B.finTM2 word) (replayFrame A B) [] [] []
      (haltList A.finTM2 a).stk := by
  rfl

theorem rightToOutput (A B : BoolMachine) 
    (a b : List Bool) :
    rightFinishCfg A B (haltList B.finTM2 b) (replayFrame A B) [] [] []
      (haltList A.finTM2 a).stk =
    cfg A B (some readLeft) (replayFrame A B) [] [] []
      (haltList A.finTM2 a).stk (haltList B.finTM2 b).stk := by
  rfl

end RV.Extensions.UniformTC0.Routes.Machines.WordPair
