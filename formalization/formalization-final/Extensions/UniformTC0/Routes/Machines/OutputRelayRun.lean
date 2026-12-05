module
public import Extensions.UniformTC0.Routes.Machines.OutputRelay
@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
open Embedding RoutedReplay
local instance (A : BoolMachine) : Fintype A.K := A.kFin

@[simp] theorem step_scan_cons (A B : BoolMachine) (s : State A B) (bit : Bool)
    (src w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some scan) s w m o
      (Function.update ls A.k₁ (bit::src)) rs) =
    some (cfg A B (some scan) (remember s (some bit)) (bit::w) m o
      (Function.update ls A.k₁ src) rs) := by
  simp [machine, cfg, store, scan, remember, rememberedBit, Replay.remember,
    Replay.rememberedBit, FinTM2.step, TM2.step, TM2.stepAux, Function.update,
    RoutedReplay.left, RoutedReplay.work]
  congr 2; funext k
  rcases k with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₁ <;> simp [store, Function.update, h]
    · simp [store, Function.update]

@[simp] theorem step_scan_nil (A B : BoolMachine) (s : State A B)
    (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some scan) s w m o
      (Function.update ls A.k₁ []) rs) =
    some (cfg A B (some restore) (remember s none) w m o
      (Function.update ls A.k₁ []) rs) := by
  simp [machine, cfg, store, scan, restore, remember, Replay.remember,
    FinTM2.step, TM2.step, TM2.stepAux, Function.update, RoutedReplay.left]
  congr 2; funext k
  rcases k with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · by_cases h : k = A.k₁ <;> simp [store, Function.update, h]
    · simp [store, Function.update]

@[simp] theorem step_restore_cons (A B : BoolMachine) (s : State A B) (bit : Bool)
    (w m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some restore) s (bit::w) m o ls rs) =
    some (cfg A B (some restore) (remember s (some bit)) w m o ls
      (Function.update rs B.k₀ (bit :: rs B.k₀))) := by
  simp [machine, cfg, store, scan, restore, remember, rememberedBit,
    Replay.remember, Replay.rememberedBit, FinTM2.step, TM2.step, TM2.stepAux,
    Function.update, RoutedReplay.right, RoutedReplay.work]
  congr 2; funext k
  rcases k with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k
    · simp [store, Function.update]
    · by_cases h : k = B.k₀ <;> simp [store, Function.update, h]

@[simp] theorem step_restore_nil (A B : BoolMachine) (s : State A B)
    (m o : List Bool) (ls : A.K → List Bool) (rs : B.K → List Bool) :
    (machine A B).step (cfg A B (some restore) s [] m o ls rs) =
    some (cfg A B (some (rightLabel B.main)) (remember s none) [] m o ls rs) := by
  simp [machine, cfg, store, scan, restore, rightLabel, remember, Replay.remember,
    FinTM2.step, TM2.step, TM2.stepAux, Function.update, RoutedReplay.work]
  congr 2; funext k
  rcases k with f | core
  · fin_cases f <;> rfl
  · rcases core with k | k <;> simp [store, Function.update]


def scanWord (A B : BoolMachine) (s : State A B) (word w m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some scan) s w m o (Function.update ls A.k₁ word) rs)
      (some (cfg A B (some restore) (remember s none) (word.reverse ++ w) m o
        (Function.update ls A.k₁ []) rs)) (word.length + 1) := by
  induction word generalizing s w with
  | nil =>
      simpa using (show EvalsToInTime (machine A B).step
        (cfg A B (some scan) s w m o (Function.update ls A.k₁ []) rs)
        (some (cfg A B (some restore) (remember s none) w m o
          (Function.update ls A.k₁ []) rs)) 1 from
        { steps := 1, evals_in_steps := step_scan_nil A B s w m o ls rs,
          steps_le_m := le_rfl })
  | cons bit word ih =>
      have hs : EvalsToInTime (machine A B).step
          (cfg A B (some scan) s w m o (Function.update ls A.k₁ (bit::word)) rs)
          (some (cfg A B (some scan) (remember s (some bit)) (bit::w) m o
            (Function.update ls A.k₁ word) rs)) 1 :=
        { steps := 1, evals_in_steps := step_scan_cons A B s bit word w m o ls rs,
          steps_le_m := le_rfl }
      have ht := ih (remember s (some bit)) (bit::w)
      have h := EvalsToInTime.trans (machine A B).step 1 (word.length+1) _ _ _ hs ht
      convert h using 1 <;> simp [remember, Replay.remember, List.reverse_cons,
        List.append_assoc]

def restoreWord (A B : BoolMachine) (s : State A B) (rev m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some restore) s rev m o ls rs)
      (some (cfg A B (some (rightLabel B.main)) (remember s none) [] m o ls
        (Function.update rs B.k₀ (rev.reverse ++ rs B.k₀))))
      (rev.length + 1) := by
  induction rev generalizing s rs with
  | nil =>
      simpa using (show EvalsToInTime (machine A B).step
        (cfg A B (some restore) s [] m o ls rs)
        (some (cfg A B (some (rightLabel B.main)) (remember s none) [] m o ls rs)) 1 from
        { steps := 1, evals_in_steps := step_restore_nil A B s m o ls rs,
          steps_le_m := le_rfl })
  | cons bit rev ih =>
      have hs : EvalsToInTime (machine A B).step
          (cfg A B (some restore) s (bit::rev) m o ls rs)
          (some (cfg A B (some restore) (remember s (some bit)) rev m o ls
            (Function.update rs B.k₀ (bit::rs B.k₀)))) 1 :=
        { steps := 1, evals_in_steps := step_restore_cons A B s bit rev m o ls rs,
          steps_le_m := le_rfl }
      have ht := ih (remember s (some bit)) (Function.update rs B.k₀ (bit::rs B.k₀))
      have h := EvalsToInTime.trans (machine A B).step 1 (rev.length+1) _ _ _ hs ht
      convert h using 1 <;> simp [remember, Replay.remember, Function.update,
        List.reverse_cons, List.append_assoc]

/-- Destructively relay a clean `A` output word into an empty `B` input stack,
then enter `B.main`. The word remains in its original reading order. -/
def relayWord (A B : BoolMachine) (s : State A B) (word m o : List Bool)
    (ls : A.K → List Bool) (rs : B.K → List Bool) :
    EvalsToInTime (machine A B).step
      (cfg A B (some scan) s [] m o (Function.update ls A.k₁ word)
        (Function.update rs B.k₀ []))
      (some (cfg A B (some (rightLabel B.main))
        (remember (remember s none) none) [] m o
        (Function.update ls A.k₁ []) (Function.update rs B.k₀ word)))
      (2 * word.length + 2) := by
  have hs := scanWord A B s word [] m o ls (Function.update rs B.k₀ [])
  have hr := restoreWord A B (remember s none) word.reverse m o
    (Function.update ls A.k₁ []) (Function.update rs B.k₀ [])
  have hs' : EvalsToInTime (machine A B).step
      (cfg A B (some scan) s [] m o (Function.update ls A.k₁ word)
        (Function.update rs B.k₀ []))
      (some (cfg A B (some restore) (remember s none) word.reverse m o
        (Function.update ls A.k₁ []) (Function.update rs B.k₀ [])))
      (word.length + 1) := by simpa using hs
  have hr' : EvalsToInTime (machine A B).step
      (cfg A B (some restore) (remember s none) word.reverse m o
        (Function.update ls A.k₁ []) (Function.update rs B.k₀ []))
      (some (cfg A B (some (rightLabel B.main))
        (remember (remember s none) none) [] m o
        (Function.update ls A.k₁ []) (Function.update rs B.k₀ word)))
      (word.length + 1) := by simpa using hr
  have h := EvalsToInTime.trans (machine A B).step (word.length+1)
    (word.length+1) _ _ _ hs' hr'
  refine { h with steps_le_m := ?_ }
  apply le_trans h.steps_le_m
  omega

end RV.Extensions.UniformTC0.Routes.Machines.OutputRelay
