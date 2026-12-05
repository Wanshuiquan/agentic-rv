module

public import Extensions.UniformTC0.Routes.Machines.Pipeline

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.Pipeline
open Embedding

@[simp] theorem step_readLeft (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (s : State A B) (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool)
    (a : Bool) (tail : List Bool) (ha : ls A.k₁ = a :: tail) :
    (machine A B combine).step (cfg A B combine (some readLeft) s w m o ls rs) =
      some (cfg A B combine (some readRight) (saveLeft s (some a)) w m o
        (Function.update ls A.k₁ tail) rs) := by
  simp [FinTM2.step,machine,cfg,TM2.step,TM2.stepAux,readLeft,readRight,ha,
    saveLeft]
  congr 2
  exact update_store_left A B w m o ls rs A.k₁ tail

@[simp] theorem step_readRight (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (s : State A B) (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool)
    (b : Bool) (tail : List Bool) (hb : rs B.k₁ = b :: tail) :
    (machine A B combine).step (cfg A B combine (some readRight) s w m o ls rs) =
      some (cfg A B combine (some emit) (saveRight s (some b)) w m o
        ls (Function.update rs B.k₁ tail)) := by
  simp [FinTM2.step,machine,cfg,TM2.step,TM2.stepAux,readRight,emit,hb,
    saveRight]
  congr 2
  exact update_store_right A B w m o ls rs B.k₁ tail

@[simp] theorem step_emit (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (s : State A B) (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B combine).step (cfg A B combine (some emit) s w m o ls rs) =
      some (cfg A B combine (some done) (initialState A B) w m
        (answer combine s :: o) ls rs) := by
  simp [FinTM2.step,machine,cfg,TM2.step,TM2.stepAux,emit,done]
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> simp [store,RoutedReplay.output,Function.update]
  · rcases core with k | k <;> simp [store,RoutedReplay.output,Function.update]

@[simp] theorem step_done (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (s : State A B) (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B combine).step (cfg A B combine (some done) s w m o ls rs) =
      some (cfg A B combine none s w m o ls rs) := by
  simp [FinTM2.step,machine,cfg,TM2.step,TM2.stepAux,done]
  rfl

@[simp] theorem haltList_eq_cfg (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (bits : List Bool) :
    haltList (machine A B combine) bits =
      cfg A B combine none (initialState A B) [] [] bits (fun _ => []) (fun _ => []) := by
  unfold haltList cfg
  congr 2
  funext stack
  rcases stack with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k <;> rfl

@[simp] theorem component_halt_output (A : BoolMachine) (bits : List Bool) :
    (haltList A.finTM2 bits).stk A.k₁ = bits := by simp [haltList]

@[simp] theorem component_halt_erase (A : BoolMachine) (bits : List Bool) :
    Function.update (haltList A.finTM2 bits).stk A.k₁ [] = (fun _ => []) := by
  funext k
  by_cases hk : k = A.k₁
  · subst k
    simp
  · simp [Function.update,hk,haltList]

def oneStep (A B : BoolMachine) (combine : Bool → Bool → Bool)
    {source target : (machine A B combine).Cfg}
    (h : (machine A B combine).step source = some target) :
    EvalsToInTime (machine A B combine).step source (some target) 1 :=
  { steps := 1, evals_in_steps := h, steps_le_m := le_rfl }

/-- Canonical component outputs are consumed by the actual pipeline machine,
whose complete state and every auxiliary stack are reset before halting. -/
def runOutput (A B : BoolMachine) (combine : Bool → Bool → Bool)
    (s : State A B) (a b : Bool) :
    EvalsToInTime (machine A B combine).step
      (cfg A B combine (some readLeft) s [] [] []
        (haltList A.finTM2 [a]).stk (haltList B.finTM2 [b]).stk)
      (some (haltList (machine A B combine) [combine a b])) 4 := by
  let sA := saveLeft s (some a)
  let sB := saveRight sA (some b)
  have h0 : EvalsToInTime (machine A B combine).step
      (cfg A B combine (some readLeft) s [] [] []
        (haltList A.finTM2 [a]).stk (haltList B.finTM2 [b]).stk)
      (some (cfg A B combine (some readRight) sA [] [] []
        (fun _ => []) (haltList B.finTM2 [b]).stk)) 1 := by
    simpa only [sA, component_halt_erase A [a]] using oneStep A B combine (step_readLeft A B combine s [] [] []
      (haltList A.finTM2 [a]).stk (haltList B.finTM2 [b]).stk a [] (by simp))
  have h1 : EvalsToInTime (machine A B combine).step
      (cfg A B combine (some readRight) sA [] [] []
        (fun _ => []) (haltList B.finTM2 [b]).stk)
      (some (cfg A B combine (some emit) sB [] [] [] (fun _ => []) (fun _ => []))) 1 := by
    simpa only [sB, component_halt_erase B [b]] using oneStep A B combine (step_readRight A B combine sA [] [] []
      (fun _ => []) (haltList B.finTM2 [b]).stk b [] (by simp))
  have h2 : EvalsToInTime (machine A B combine).step
      (cfg A B combine (some emit) sB [] [] [] (fun _ => []) (fun _ => []))
      (some (cfg A B combine (some done) (initialState A B) [] [] [combine a b]
        (fun _ => []) (fun _ => []))) 1 := by
    simpa [answer,sB,sA,saveRight,saveLeft] using
      oneStep A B combine (step_emit A B combine sB [] [] [] (fun _ => []) (fun _ => []))
  have h3 : EvalsToInTime (machine A B combine).step
      (cfg A B combine (some done) (initialState A B) [] [] [combine a b]
        (fun _ => []) (fun _ => []))
      (some (haltList (machine A B combine) [combine a b])) 1 := by
    exact oneStep A B combine ((step_done A B combine (initialState A B) [] [] [combine a b]
      (fun _ => []) (fun _ => [])).trans
      (congrArg some (haltList_eq_cfg A B combine [combine a b]).symm))
  exact EvalsToInTime.trans (machine A B combine).step 3 1 _ _ _
    (EvalsToInTime.trans (machine A B combine).step 2 1 _ _ _
      (EvalsToInTime.trans (machine A B combine).step 1 1 _ _ _ h0 h1) h2) h3

end RV.Extensions.UniformTC0.Routes.Machines.Pipeline
