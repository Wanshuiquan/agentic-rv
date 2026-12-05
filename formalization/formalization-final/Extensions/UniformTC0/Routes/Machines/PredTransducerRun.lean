module

public import Extensions.UniformTC0.Routes.Machines.PredTransducer

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.PredTransducer

open TripleScanner FlexibleQuery

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

/-- Binary predecessor before canonical high-zero trimming. -/
def predBits : List Bool → List Bool
  | [] => []
  | false :: bits => true :: predBits bits
  | true :: bits => false :: bits

theorem predBits_length (bits : List Bool) : (predBits bits).length ≤ bits.length := by
  induction bits with
  | nil => simp [predBits]
  | cons b bits ih => cases b <;> simp [predBits, ih]

theorem step_discardM_cons (b : Bool) (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .discardM left (b :: middle) right out) =
      some (cfg (some .scan) .discardM left middle right out) := by
  cases b <;> simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, middleNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_discardM_nil (left right out : List Bool) :
    machine.step (cfg (some .scan) .discardM left [] right out) =
      some (cfg (some .scan) .discardR left [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, middleNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_discardR_cons (b : Bool) (left right out : List Bool) :
    machine.step (cfg (some .scan) .discardR left [] (b :: right) out) =
      some (cfg (some .scan) .discardR left [] right out) := by
  cases b <;> simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_discardR_nil (left out : List Bool) :
    machine.step (cfg (some .scan) .discardR left [] [] out) =
      some (cfg (some .scan) .borrow left [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_borrow_nil (scratch out : List Bool) :
    machine.step (cfg (some .scan) .borrow [] [] scratch out) =
      some (cfg (some .scan) .trim [] [] scratch out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_borrow_false (left scratch out : List Bool) :
    machine.step (cfg (some .scan) .borrow (false :: left) [] scratch out) =
      some (cfg (some .scan) .borrow left [] (true :: scratch) out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_borrow_true (left scratch out : List Bool) :
    machine.step (cfg (some .scan) .borrow (true :: left) [] scratch out) =
      some (cfg (some .scan) .copy left [] (false :: scratch) out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_copy_cons (b : Bool) (left scratch out : List Bool) :
    machine.step (cfg (some .scan) .copy (b :: left) [] scratch out) =
      some (cfg (some .scan) .copy left [] (b :: scratch) out) := by
  cases b <;> simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_copy_nil (scratch out : List Bool) :
    machine.step (cfg (some .scan) .copy [] [] scratch out) =
      some (cfg (some .scan) .trim [] [] scratch out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_trim_false (right out : List Bool) :
    machine.step (cfg (some .scan) .trim [] [] (false :: right) out) =
      some (cfg (some .scan) .trim [] [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_trim_true (right out : List Bool) :
    machine.step (cfg (some .scan) .trim [] [] (true :: right) out) =
      some (cfg (some .scan) .restore [] [] right (true :: out)) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_trim_nil (out : List Bool) :
    machine.step (cfg (some .scan) .trim [] [] [] out) =
      some (cfg none .discardM [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_cons (b : Bool) (right out : List Bool) :
    machine.step (cfg (some .scan) .restore [] [] (b :: right) out) =
      some (cfg (some .scan) .restore [] [] right (b :: out)) := by
  cases b <;> simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, rightNone, rightBit,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update] <;> (congr 2; funext k; cases k <;> rfl)

theorem step_restore_nil (out : List Bool) :
    machine.step (cfg (some .scan) .restore [] [] [] out) =
      some (cfg none .discardM [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

def discardMiddle (left middle right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .discardM left middle right out)
      (some (cfg (some .scan) .discardR left [] right out)) (middle.length + 1) := by
  induction middle with
  | nil => simpa using oneStep (step_discardM_nil left right out)
  | cons b middle ih =>
    have hs := oneStep (step_discardM_cons b left middle right out)
    have h := EvalsToInTime.trans machine.step 1 (middle.length+1) _ _ _ hs ih
    simpa using h

def discardRight (left right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .discardR left [] right out)
      (some (cfg (some .scan) .borrow left [] [] out)) (right.length + 1) := by
  induction right with
  | nil => simpa using oneStep (step_discardR_nil left out)
  | cons b right ih =>
    have hs := oneStep (step_discardR_cons b left right out)
    have h := EvalsToInTime.trans machine.step 1 (right.length+1) _ _ _ hs ih
    simpa using h

def copyWord (left scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .copy left [] scratch out)
      (some (cfg (some .scan) .trim [] [] (left.reverse ++ scratch) out))
      (left.length + 1) := by
  induction left generalizing scratch with
  | nil => simpa using oneStep (step_copy_nil scratch out)
  | cons b left ih =>
    have hs := oneStep (step_copy_cons b left scratch out)
    have ht := ih (b :: scratch)
    have h := EvalsToInTime.trans machine.step 1 (left.length+1) _ _ _ hs ht
    simpa [List.reverse_cons, List.append_assoc] using h

def borrowWord (left scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .borrow left [] scratch out)
      (some (cfg (some .scan) .trim [] [] ((predBits left).reverse ++ scratch) out))
      (left.length + 1) := by
  induction left generalizing scratch with
  | nil => simpa [predBits] using oneStep (step_borrow_nil scratch out)
  | cons b left ih =>
    cases b with
    | false =>
      have hs := oneStep (step_borrow_false left scratch out)
      have ht := ih (true :: scratch)
      have h := EvalsToInTime.trans machine.step 1 (left.length+1) _ _ _ hs ht
      simpa [predBits, List.reverse_cons, List.append_assoc] using h
    | true =>
      have hs := oneStep (step_borrow_true left scratch out)
      have ht := copyWord left (false :: scratch) out
      have h := EvalsToInTime.trans machine.step 1 (left.length+1) _ _ _ hs ht
      simpa [predBits, List.reverse_cons, List.append_assoc] using h

def restoreWord (right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .restore [] [] right out)
      (some (cfg none .discardM [] [] [] (right.reverse ++ out)))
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
      (some (cfg none .discardM [] [] [] (normalize scratch.reverse)))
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

def scanWords (left middle right : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .discardM left middle right [])
      (some (cfg none .discardM [] [] [] (normalize (predBits left))))
      (6*(left.length+middle.length+right.length+1)) := by
  have hm := discardMiddle left middle right []
  have hr := discardRight left right []
  have hb : EvalsToInTime machine.step
      (cfg (some .scan) .borrow left [] [] [])
      (some (cfg (some .scan) .trim [] [] (predBits left).reverse []))
      (left.length+1) := by
    simpa using borrowWord left [] []
  have ht : EvalsToInTime machine.step
      (cfg (some .scan) .trim [] [] (predBits left).reverse [])
      (some (cfg none .discardM [] [] [] (normalize (predBits left))))
      (2*(predBits left).reverse.length+2) := by
    simpa using trimWord (predBits left).reverse
  have hmr := EvalsToInTime.trans machine.step (middle.length+1)
    (right.length+1) _ _ _ hm hr
  have hmrb := EvalsToInTime.trans machine.step
    ((right.length+1)+(middle.length+1)) (left.length+1) _ _ _ hmr hb
  have h := EvalsToInTime.trans machine.step
    ((left.length+1)+((right.length+1)+(middle.length+1)))
    (2*(predBits left).reverse.length+2) _ _ _ hmrb ht
  refine { h with steps_le_m := le_trans h.steps_le_m ?_ }
  rw [List.length_reverse]
  have hlen := predBits_length left
  omega

theorem init_eq (word : List Bool) :
    initList machine word =
      FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        word [] [] (fun _ => []) [] :=
  FlexibleQuery.init_eq control scan word

theorem halt_eq (out : List Bool) :
    haltList machine out = cfg none .discardM [] [] [] out := by
  simp [haltList, cfg, machine, FlexibleQuery.scanCfg, FlexibleQuery.cfg,
    FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.store,
    initialState]
  congr 1
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.PredTransducer
