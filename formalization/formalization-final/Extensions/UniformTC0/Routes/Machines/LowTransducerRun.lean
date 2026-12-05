module

public import Extensions.UniformTC0.Routes.Machines.LowTransducer

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.LowTransducer

open TripleScanner FlexibleQuery

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

def collectZeros (k : Nat) (middle right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .collect (List.replicate k false ++ [true]) middle right out)
      (some (cfg (some .scan) .collect [true] (middle.drop k)
        ((middle.take k).reverse ++ right) out)) k := by
  induction k generalizing middle right with
  | zero => simpa using EvalsToInTime.refl machine.step _
  | succ k ih =>
    cases middle with
    | nil =>
      have hs := oneStep (step_collect_false_nil
        (List.replicate k false ++ [true]) right out)
      have ht := ih [] right
      have h := EvalsToInTime.trans machine.step 1 k _ _ _ hs ht
      simpa [List.replicate_succ] using h
    | cons b middle =>
      have hs := oneStep (step_collect_false_cons b
        (List.replicate k false ++ [true]) middle right out)
      have ht := ih middle (b :: right)
      have h := EvalsToInTime.trans machine.step 1 k _ _ _ hs ht
      simpa [List.replicate_succ, List.reverse_cons, List.append_assoc] using h

def discardWord (middle right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .discard [] middle right out)
      (some (cfg (some .scan) .trim [] [] right out)) (middle.length + 1) := by
  induction middle with
  | nil => simpa using oneStep (step_discard_nil right out)
  | cons b middle ih =>
    have hs := oneStep (step_discard_cons b middle right out)
    have h := EvalsToInTime.trans machine.step 1 (middle.length+1) _ _ _ hs ih
    simpa using h

def restoreWord (right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .restore [] [] right out)
      (some (cfg none .collect [] [] [] (right.reverse ++ out)))
      (right.length + 1) := by
  induction right generalizing out with
  | nil => simpa using oneStep (step_restore_nil out)
  | cons b right ih =>
    have hs := oneStep (step_restore_cons b right out)
    have ht := ih (b :: out)
    have h := EvalsToInTime.trans machine.step 1 (right.length+1) _ _ _ hs ht
    simpa [List.reverse_cons, List.append_assoc] using h

def trimWord (scratch : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .trim [] [] scratch [])
      (some (cfg none .collect [] [] [] (normalize scratch.reverse)))
      (2*scratch.length+2) := by
  induction scratch with
  | nil =>
    have h := oneStep (step_trim_nil [])
    exact { h with steps_le_m := le_trans h.steps_le_m (by omega) }
  | cons b scratch ih =>
    cases b with
    | false =>
      have hs := oneStep (step_trim_false scratch [])
      have h := EvalsToInTime.trans machine.step 1 (2*scratch.length+2) _ _ _ hs ih
      have he : normalize (false :: scratch).reverse = normalize scratch.reverse := by
        simp [normalize]
      rw [he]
      exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons]; omega) }
    | true =>
      have hs := oneStep (step_trim_true scratch [])
      have ht := restoreWord scratch [true]
      have h := EvalsToInTime.trans machine.step 1 (scratch.length+1) _ _ _ hs ht
      have he : normalize (true :: scratch).reverse = scratch.reverse ++ [true] := by
        simp [normalize, List.reverse_cons]
      rw [he]
      exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons]; omega) }

def scanPowerTwo (k : Nat) (bits : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .collect (List.replicate k false ++ [true]) bits [] [])
      (some (cfg none .collect [] [] [] (normalize (bits.take k))))
      (5*(k+bits.length+1)) := by
  have hc := collectZeros k bits [] []
  have ht := oneStep (step_collect_true [] (bits.drop k) (bits.take k).reverse [])
  have hb := oneStep (step_boundary_nil (bits.drop k) (bits.take k).reverse [])
  have hd := discardWord (bits.drop k) (bits.take k).reverse []
  have hn := trimWord (bits.take k).reverse
  have hc' : EvalsToInTime machine.step
      (cfg (some .scan) .collect (List.replicate k false ++ [true]) bits [] [])
      (some (cfg (some .scan) .collect [true] (bits.drop k)
        (bits.take k).reverse [])) k := by simpa using hc
  have hct := EvalsToInTime.trans machine.step k 1 _ _ _ hc' ht
  have hctb := EvalsToInTime.trans machine.step (1+k) 1 _ _ _ hct hb
  have hctbd := EvalsToInTime.trans machine.step (1+(1+k))
    ((bits.drop k).length+1) _ _ _ hctb hd
  have h := EvalsToInTime.trans machine.step
    ((bits.drop k).length+1+(1+(1+k)))
    (2*((bits.take k).reverse).length+2) _ _ _ hctbd hn
  have h' : EvalsToInTime machine.step
      (cfg (some .scan) .collect (List.replicate k false ++ [true]) bits [] [])
      (some (cfg none .collect [] [] [] (normalize (bits.take k))))
      ((2*((bits.take k).reverse).length+2) +
        ((bits.drop k).length+1+(1+(1+k)))) := by
    simpa only [List.reverse_reverse] using h
  refine { h' with steps_le_m := le_trans h'.steps_le_m ?_ }
  rw [List.length_reverse]
  have hsplit := congrArg List.length (List.take_append_drop k bits)
  simp only [List.length_append] at hsplit
  omega

theorem init_eq (word : List Bool) :
    initList machine word =
      FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        word [] [] (fun _ => []) [] :=
  FlexibleQuery.init_eq control scan word

theorem halt_eq (out : List Bool) :
    haltList machine out = cfg none .collect [] [] [] out := by
  simp [haltList, cfg, machine, FlexibleQuery.scanCfg, FlexibleQuery.cfg,
    FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.store,
    initialState]
  congr 1
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.LowTransducer
