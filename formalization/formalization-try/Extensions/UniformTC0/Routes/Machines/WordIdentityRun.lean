module

public import Extensions.UniformTC0.Routes.Machines.WordIdentity

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.WordIdentity
open Embedding

def scanWord (s : State) (w r m o : List Bool) :
    EvalsToInTime machine.step (cfg (some .scan) s w r m o)
      (some (cfg (some .restore) (remember s none) []
        (w.reverse ++ r) m o)) (w.length+1) := by
  induction w generalizing s r with
  | nil => exact oneStep (step_scan_nil s r m o)
  | cons b w ih =>
      have h := EvalsToInTime.trans machine.step 1 (w.length+1) _ _ _
        (oneStep (step_scan_cons s b w r m o))
        (ih (remember s (some b)) (b::r))
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]

def restoreWord (s : State) (w i m o : List Bool) :
    EvalsToInTime machine.step (cfg (some .restore) s i w m o)
      (some (cfg (some .done) initialState i [] m
        (w.reverse ++ o))) (w.length+1) := by
  induction w generalizing s o with
  | nil => exact oneStep (step_restore_nil s i m o)
  | cons b w ih =>
      have h := EvalsToInTime.trans machine.step 1 (w.length+1) _ _ _
        (oneStep (step_restore_cons s b i w m o))
        (ih (remember s (some b)) (b::o))
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]

@[simp] theorem init_eq (w : List Bool) :
    initList machine w = cfg (some .scan) initialState w [] [] [] := by
  unfold initList cfg
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (w : List Bool) :
    haltList machine w = cfg none initialState [] [] [] w := by
  unfold haltList cfg
  congr 2
  funext k
  cases k <;> rfl

/-- Copy a word with canonical cleanup and a charged two-pass run. -/
def run (w : List Bool) :
    EvalsToInTime machine.step (initList machine w) (some (haltList machine w))
      (2*w.length+3) := by
  have hscan := scanWord initialState w [] [] []
  simp only [List.append_nil] at hscan
  have hrestore := restoreWord (remember initialState none) w.reverse [] [] []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrestore
  have hdone := oneStep (step_done initialState [] [] [] w)
  have h1 := EvalsToInTime.trans machine.step _ _ _ _ _ hscan hrestore
  have h2 := EvalsToInTime.trans machine.step _ _ _ _ _ h1 hdone
  rw [init_eq, halt_eq]
  exact {h2 with steps_le_m := by have := h2.steps_le_m; omega}

def witness {X : Type} (ix : X → List Bool) : WordLinearWitness ix ix id where
  program := program
  coefficient := 3
  coefficient_pos := by decide
  outputCoefficient := 1
  output_length x := by simp
  run x := by
    have h := run (ix x)
    exact {h with steps_le_m := by have := h.steps_le_m; omega}

end RV.Extensions.UniformTC0.Routes.Machines.WordIdentity
