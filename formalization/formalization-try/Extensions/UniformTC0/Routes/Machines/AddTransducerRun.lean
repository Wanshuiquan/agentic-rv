module

public import Extensions.UniformTC0.Routes.Machines.AddTransducer

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.AddTransducer

open TripleScanner FlexibleQuery

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

def phase (c : Bool) : Phase := if c then .add1 else .add0

def ripple : Bool → List Bool → List Bool → List Bool
  | c, [], [] => if c then [true] else []
  | c, a :: as, [] => (a != c) :: ripple (a && c) as []
  | c, [], b :: bs => (b != c) :: ripple (b && c) [] bs
  | c, a :: as, b :: bs =>
      ((a != b) != c) :: ripple ((a && b) || (a && c) || (b && c)) as bs

theorem step_phase_cons_cons (c a b : Bool) (left middle scratch out : List Bool) :
    machine.step (cfg (some .scan) (phase c)
      (a :: left) (b :: middle) scratch out) =
      some (cfg (some .scan)
        (phase ((a && b) || (a && c) || (b && c)))
        left middle (((a != b) != c) :: scratch) out) := by
  cases c <;> cases a <;> cases b <;>
    simp [machine, cfg, scan, phase, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
      middleNone, middleBit, carry, done, sumBit, nextCarry, nextAdd,
      FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_phase_cons_nil (c a : Bool) (left scratch out : List Bool) :
    machine.step (cfg (some .scan) (phase c) (a :: left) [] scratch out) =
      some (cfg (some .scan) (phase (a && c))
        left [] ((a != c) :: scratch) out) := by
  cases c <;> cases a <;>
    simp [machine, cfg, scan, phase, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
      middleNone, middleBit, carry, done, sumBit, nextCarry, nextAdd,
      FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_phase_nil_cons (c b : Bool) (middle scratch out : List Bool) :
    machine.step (cfg (some .scan) (phase c) [] (b :: middle) scratch out) =
      some (cfg (some .scan) (phase (b && c))
        [] middle ((b != c) :: scratch) out) := by
  cases c <;> cases b <;>
    simp [machine, cfg, scan, phase, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, leftNone, leftBit,
      middleNone, middleBit, carry, done, sumBit, nextCarry, nextAdd,
      FinTM2.step, TM2.step, TM2.stepAux, rememberLeft, rememberMiddle,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem ripple_length (c : Bool) (left middle : List Bool) :
    (ripple c left middle).length ≤ left.length + middle.length + 1 := by
  induction left generalizing middle c with
  | nil =>
    induction middle generalizing c with
    | nil => cases c <;> simp [ripple]
    | cons b middle ih =>
      simp only [ripple, List.length_cons, List.length_nil, Nat.zero_add]
      have h : (ripple (b && c) [] middle).length ≤ middle.length+1 := by
        simpa using ih (b && c)
      omega
  | cons a left ih =>
    cases middle with
    | nil =>
      simp only [ripple, List.length_cons, List.length_nil, Nat.add_zero]
      have h : (ripple (a && c) left []).length ≤ left.length+1 := by
        simpa using ih (a && c) []
      omega
    | cons b middle =>
      simp only [ripple, List.length_cons]
      have h := ih ((a && b) || (a && c) || (b && c)) middle
      omega

def discardWord (right left middle out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .discard left middle right out)
      (some (cfg (some .scan) .add0 left middle [] out)) (right.length + 1) := by
  induction right with
  | nil => simpa using oneStep (step_discard_nil left middle out)
  | cons b right ih =>
    have hs := oneStep (step_discard_cons b right left middle out)
    have h := EvalsToInTime.trans machine.step 1 (right.length+1) _ _ _ hs ih
    simpa using h

def addLoop (c : Bool) (left middle scratch out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) (phase c) left middle scratch out)
      (some (cfg (some .scan) .trim [] []
        ((ripple c left middle).reverse ++ scratch) out))
      (left.length + middle.length + 1) := by
  induction left generalizing middle c scratch with
  | nil =>
    induction middle generalizing c scratch with
    | nil =>
      cases c
      · simpa [phase, ripple] using oneStep (step_add0_nil_nil scratch out)
      · simpa [phase, ripple] using oneStep (step_add1_nil_nil scratch out)
    | cons b middle ih =>
      have hs := oneStep (step_phase_nil_cons c b middle scratch out)
      have ht : EvalsToInTime machine.step
          (cfg (some .scan) (phase (b && c)) [] middle ((b != c) :: scratch) out)
          (some (cfg (some .scan) .trim [] []
            ((ripple (b && c) [] middle).reverse ++ ((b != c) :: scratch)) out))
          (middle.length+1) := by
        simpa using ih (b && c) ((b != c) :: scratch)
      have h := EvalsToInTime.trans machine.step 1 (middle.length+1) _ _ _ hs ht
      simpa [ripple, List.reverse_cons, List.append_assoc] using h
  | cons a left ih =>
    cases middle with
    | nil =>
      have hs := oneStep (step_phase_cons_nil c a left scratch out)
      have ht := ih (a && c) [] ((a != c) :: scratch)
      have h := EvalsToInTime.trans machine.step 1 (left.length+1) _ _ _ hs ht
      simpa [ripple, List.reverse_cons, List.append_assoc] using h
    | cons b middle =>
      have hs := oneStep (step_phase_cons_cons c a b left middle scratch out)
      have ht := ih ((a && b) || (a && c) || (b && c)) middle
        (((a != b) != c) :: scratch)
      have h := EvalsToInTime.trans machine.step 1
        (left.length+middle.length+1) _ _ _ hs ht
      have h' : EvalsToInTime machine.step
          (cfg (some .scan) (phase c) (a :: left) (b :: middle) scratch out)
          (some (cfg (some .scan) .trim [] []
            ((ripple c (a :: left) (b :: middle)).reverse ++ scratch) out))
          (left.length+middle.length+2) := by
        simpa [ripple, List.reverse_cons, List.append_assoc] using h
      exact { h' with steps_le_m := le_trans h'.steps_le_m (by simp; omega) }

def restoreWord (right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .restore [] [] right out)
      (some (cfg none .discard [] [] [] (right.reverse ++ out)))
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
      (some (cfg none .discard [] [] [] (normalize scratch.reverse)))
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
      have hb : h.steps ≤ 2*(false :: scratch).length+2 :=
        le_trans h.steps_le_m (by simp only [List.length_cons]; omega)
      exact { h with steps_le_m := hb }
    | true =>
      have hs := oneStep (step_trim_true scratch [])
      have ht := restoreWord scratch [true]
      have h := EvalsToInTime.trans machine.step 1 (scratch.length+1) _ _ _ hs ht
      have he : normalize (true :: scratch).reverse = scratch.reverse ++ [true] := by
        simp [normalize, List.reverse_cons]
      rw [he]
      have hb : h.steps ≤ 2*(true :: scratch).length+2 :=
        le_trans h.steps_le_m (by simp only [List.length_cons]; omega)
      exact { h with steps_le_m := hb }

def scanWords (left middle right : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .discard left middle right [])
      (some (cfg none .discard [] [] []
        (normalize (ripple false left middle))))
      (6*(left.length+middle.length+right.length+1)) := by
  have hd := discardWord right left middle []
  have ha : EvalsToInTime machine.step
      (cfg (some .scan) .add0 left middle [] [])
      (some (cfg (some .scan) .trim [] [] (ripple false left middle).reverse []))
      (left.length+middle.length+1) := by
    simpa [phase] using addLoop false left middle [] []
  have ht : EvalsToInTime machine.step
      (cfg (some .scan) .trim [] [] (ripple false left middle).reverse [])
      (some (cfg none .discard [] [] [] (normalize (ripple false left middle))))
      (2*(ripple false left middle).reverse.length+2) := by
    simpa using trimWord (ripple false left middle).reverse
  have hda := EvalsToInTime.trans machine.step (right.length+1)
    (left.length+middle.length+1) _ _ _ hd ha
  have h := EvalsToInTime.trans machine.step
    ((left.length+middle.length+1)+(right.length+1))
    (2*(ripple false left middle).reverse.length+2) _ _ _ hda ht
  have hlen := ripple_length false left middle
  simpa only [List.reverse_reverse] using
    { h with steps_le_m := le_trans h.steps_le_m (by
        rw [List.length_reverse]
        omega) }

theorem init_eq (word : List Bool) :
    initList machine word =
      FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        word [] [] (fun _ => []) [] :=
  FlexibleQuery.init_eq control scan word

theorem halt_eq (out : List Bool) :
    haltList machine out = cfg none .discard [] [] [] out := by
  simp [haltList, cfg, machine, FlexibleQuery.scanCfg, FlexibleQuery.cfg,
    FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.store,
    initialState]
  congr 1
  funext k
  cases k <;> rfl

end RV.Extensions.UniformTC0.Routes.Machines.AddTransducer
