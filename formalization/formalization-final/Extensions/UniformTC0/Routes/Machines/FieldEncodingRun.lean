module

public import Extensions.UniformTC0.Routes.Machines.FieldEncoding

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.FieldEncoding
open Embedding

theorem unary_cons (n : Nat) (tail : List Bool) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append] using congrArg (true :: ·) ih

def scanWord (s : State) (w r m o : List Bool) :
    EvalsToInTime machine.step (cfg (some .scan) s w r m o)
      (some (cfg (some .restore) (remember s none) []
        (w.reverse ++ r) (List.replicate w.length true ++ m) o)) (w.length+1) := by
  induction w generalizing s r m with
  | nil => exact oneStep (step_scan_nil s r m o)
  | cons b w ih =>
      have h := EvalsToInTime.trans machine.step 1 (w.length+1) _ _ _
        (oneStep (step_scan_cons s b w r m o))
        (ih (remember s (some b)) (b::r) (true::m))
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc,
          List.replicate_succ, unary_cons]

def restoreWord (s : State) (w i m o : List Bool) :
    EvalsToInTime machine.step (cfg (some .restore) s i w m o)
      (some (cfg (some .unary) (remember s none) i [] m
        (false :: (w.reverse ++ o)))) (w.length+1) := by
  induction w generalizing s o with
  | nil => exact oneStep (step_restore_nil s i m o)
  | cons b w ih =>
      have h := EvalsToInTime.trans machine.step 1 (w.length+1) _ _ _
        (oneStep (step_restore_cons s b i w m o))
        (ih (remember s (some b)) (b::o))
      convert h using 1 <;>
        simp [remember, Replay.remember, List.reverse_cons, List.append_assoc]

def unaryWord (s : State) (w i r o : List Bool) :
    EvalsToInTime machine.step (cfg (some .unary) s i r w o)
      (some (cfg (some .done) initialState i r []
        (List.replicate w.length true ++ o))) (w.length+1) := by
  induction w generalizing s o with
  | nil => exact oneStep (step_unary_nil s i r o)
  | cons b w ih =>
      have h := EvalsToInTime.trans machine.step 1 (w.length+1) _ _ _
        (oneStep (step_unary_cons s b i r w o))
        (ih (remember s (some b)) (true::o))
      convert h using 1 <;>
        simp [List.replicate_succ, unary_cons, List.append_assoc]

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

/-- Prefix the word with its unary length and a separator, charging all three
passes and the final halt. -/
def run (w : List Bool) :
    EvalsToInTime machine.step (initList machine w)
      (some (haltList machine (List.replicate w.length true ++ false::w)))
      (3*w.length+4) := by
  have hscan := scanWord initialState w [] [] []
  simp only [List.append_nil] at hscan
  have hrestore := restoreWord (remember initialState none) w.reverse []
    (List.replicate w.length true) []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrestore
  have hunary := unaryWord (remember (remember initialState none) none)
    (List.replicate w.length true) [] [] (false::w)
  simp only [List.length_replicate] at hunary
  have hdone := oneStep (step_done initialState [] [] []
    (List.replicate w.length true ++ false::w))
  have h1 := EvalsToInTime.trans machine.step _ _ _ _ _ hscan hrestore
  have h2 := EvalsToInTime.trans machine.step _ _ _ _ _ h1 hunary
  have h3 := EvalsToInTime.trans machine.step _ _ _ _ _ h2 hdone
  rw [init_eq, halt_eq]
  exact {h3 with steps_le_m := by have := h3.steps_le_m; omega}

/-- Encoding wrapper for any canonical binary natural number. -/
def numeric : WordLinearWitness Computability.encodeNat
    Model.LocalQuery.encodeField (id : Nat → Nat) where
  program := program
  coefficient := 4
  coefficient_pos := by decide
  outputCoefficient := 2
  output_length n := by simp [Model.LocalQuery.encodeField]; omega
  run n := by
    have h := run (Computability.encodeNat n)
    exact {h with steps_le_m := by have := h.steps_le_m; omega}

end RV.Extensions.UniformTC0.Routes.Machines.FieldEncoding
