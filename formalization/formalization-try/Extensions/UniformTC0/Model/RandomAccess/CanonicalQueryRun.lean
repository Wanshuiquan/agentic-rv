module

public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryMachine

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

@[simp] theorem step_unary_true (r : Remaining) (s : State)
    (input markers output : List Bool) :
    machine.step (cfg (some (.unary r)) s (true::input) markers output) =
      some (cfg (some (.unary r)) (rememberInput s (some true))
        input (true::markers) output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_unary_false_empty (r : Remaining) (s : State)
    (input output : List Bool) :
    machine.step (cfg (some (.unary r)) s (false::input) [] output) =
      some (cfg (some (afterField r))
        (rememberMarker (rememberInput s (some false)) none) input [] output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_unary_false_nonempty (r : Remaining) (s : State)
    (input markers output : List Bool) :
    machine.step (cfg (some (.unary r)) s (false::input) (true::markers) output) =
      some (cfg (some (.payload r))
        (rememberMarker (rememberInput s (some false)) (some true))
        input (true::markers) output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_unary_nil (r : Remaining) (s : State)
    (markers output : List Bool) :
    machine.step (cfg (some (.unary r)) s [] markers output) =
      some (cfg (some .reject) (rememberInput s none) [] markers output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_more (r : Remaining) (s : State) (b : Bool)
    (input markers output : List Bool) :
    machine.step (cfg (some (.payload r)) s (b::input) (true::true::markers) output) =
      some (cfg (some (.payload r))
        (rememberMarker (rememberInput s (some b)) (some true))
        input (true::markers) output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_last_true (r : Remaining) (s : State)
    (input output : List Bool) :
    machine.step (cfg (some (.payload r)) s (true::input) [true] output) =
      some (cfg (some (afterField r))
        (rememberMarker (rememberInput s (some true)) none) input [] output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_last_false (r : Remaining) (s : State)
    (input output : List Bool) :
    machine.step (cfg (some (.payload r)) s (false::input) [true] output) =
      some (cfg (some .reject)
        (rememberMarker (rememberInput s (some false)) none) input [] output) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_payload_nil (r : Remaining) (s : State)
    (markers output : List Bool) :
    machine.step (cfg (some (.payload r)) s [] (true::markers) output) =
      some (cfg (some .reject)
        (rememberMarker (rememberInput s none)
          (markers.head?)) [] markers output) := by
  cases markers <;>
    simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
      rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
      afterHeader, afterField, bothEmpty, initialState, Function.update] <;>
    congr 2 <;> funext k <;> cases k <;> rfl

@[simp] theorem step_finish_nil (s : State) :
    machine.step (cfg (some .finish) s [] [] []) =
      some (haltList machine [true]) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_finish_cons (s : State) (b : Bool) (input : List Bool) :
    machine.step (cfg (some .finish) s (b::input) [] []) =
      some (cfg (some .reject) (rememberInput s (some b)) input [] []) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_reject_cons_cons (s : State) (b : Bool)
    (input markers : List Bool) :
    machine.step (cfg (some .reject) s (b::input) (true::markers) []) =
      some (cfg (some .reject)
        (rememberInput (rememberMarker s (some true)) (some b)) input markers []) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_reject_cons_nil (s : State) (b : Bool) (input : List Bool) :
    machine.step (cfg (some .reject) s (b::input) [] []) =
      some (cfg (some .reject)
        (rememberInput (rememberMarker s none) (some b)) input [] []) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_reject_nil_cons (s : State) (markers : List Bool) :
    machine.step (cfg (some .reject) s [] (true::markers) []) =
      some (cfg (some .reject)
        (rememberInput (rememberMarker s (some true)) none) [] markers []) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem step_reject_nil_nil (s : State) :
    machine.step (cfg (some .reject) s [] [] []) =
      some (haltList machine [false]) := by
  simp [FinTM2.step, machine, program, cfg, store, TM2.step, TM2.stepAux,
    rememberInput, rememberMarker, missing, currentTrue, markersEmpty, addTag,
    afterHeader, afterField, bothEmpty, initialState, Function.update]
  congr 2
  funext k
  cases k <;> rfl

/-- The rejecting drain is total on every reachable residual store. -/
def rejectRun (input : List Bool) (k : Nat) (s : State) :
    EvalsToInTime machine.step
      (cfg (some .reject) s input (List.replicate k true) [])
      (some (haltList machine [false])) (max input.length k + 1) := by
  induction input generalizing k s with
  | nil =>
      induction k generalizing s with
      | zero => simpa using oneStep (step_reject_nil_nil s)
      | succ k ih =>
          have hs := oneStep (step_reject_nil_cons s (List.replicate k true))
          have h := EvalsToInTime.trans machine.step 1 (max 0 k+1)
            _ _ _ hs (ih _)
          simpa [List.replicate_succ] using h
  | cons b input ih =>
      cases k with
      | zero =>
          have hs := oneStep (step_reject_cons_nil s b input)
          have h := EvalsToInTime.trans machine.step 1 (max input.length 0+1)
            _ _ _ hs (ih 0 _)
          simpa using h
      | succ k =>
          have hs := oneStep
            (step_reject_cons_cons s b input (List.replicate k true))
          have h := EvalsToInTime.trans machine.step 1
            (max input.length k+1) _ _ _ hs (ih k _)
          simpa [List.replicate_succ] using h



/-- The suffix left by a payload of the given marker count.  The last payload
bit must be one, which is exactly canonical little-endian binary. -/
def scanPayload : Nat → List Bool → Option (List Bool)
  | 0, input => some input
  | _+1, [] => none
  | 1, b::input => if b then some input else none
  | k+2, _::input => scanPayload (k+1) input

/-- Scan the unary prefix, carrying the number of markers already seen. -/
def scanUnary : List Bool → Nat → Option (List Bool)
  | [], _ => none
  | false::input, k => scanPayload k input
  | true::input, k => scanUnary input (k+1)

def scanField (word : List Bool) : Option (List Bool) := scanUnary word 0

/-- The payload phase either reaches the next field with a clean marker stack,
or drains to the canonical false halt. -/
def payloadRun (r : Remaining) (k : Nat) (input : List Bool) (s : State) :
    match scanPayload (k+1) input with
    | some tail => Σ s', EvalsToInTime machine.step
        (cfg (some (.payload r)) s input (List.replicate (k+1) true) [])
        (some (cfg (some (afterField r)) s' tail [] []))
        (3 * (input.length + k + 2))
    | none => EvalsToInTime machine.step
        (cfg (some (.payload r)) s input (List.replicate (k+1) true) [])
        (some (haltList machine [false])) (3 * (input.length + k + 2)) := by
  induction k generalizing input s with
  | zero =>
      cases input with
      | nil =>
          have hs := oneStep (step_payload_nil r s [] [])
          have hd := rejectRun [] 0 (rememberMarker (rememberInput s none) none)
          have h := EvalsToInTime.trans machine.step 1 1 _ _ _ hs hd
          exact { h with steps_le_m := le_trans h.steps_le_m (by simp) }
      | cons b input =>
          cases b
          · have hs := oneStep (step_payload_last_false r s input [])
            have hd := rejectRun input 0 (rememberMarker (rememberInput s (some false)) none)
            have hd' : EvalsToInTime machine.step
                (cfg (some .reject) (rememberMarker (rememberInput s (some false)) none)
                  input [] []) (some (haltList machine [false])) (input.length+1) := by
              simpa using hd
            have h := EvalsToInTime.trans machine.step 1 (input.length+1)
              _ _ (some (haltList machine [false])) hs hd' 
            exact { h with steps_le_m := le_trans h.steps_le_m (by simp [scanPayload]; omega) }
          · refine ⟨rememberMarker (rememberInput s (some true)) none, ?_⟩
            have hs := oneStep (step_payload_last_true r s input [])
            exact { hs with steps_le_m := le_trans hs.steps_le_m (by simp [scanPayload]; omega) }
  | succ k ih =>
      cases input with
      | nil =>
          have hs := oneStep
            (step_payload_nil r s (List.replicate (k+1) true) [])
          have hd := rejectRun [] (k+1)
            (rememberMarker (rememberInput s none) ((List.replicate (k+1) true).head?))
          have h := EvalsToInTime.trans machine.step 1 (k+2) _ _ _ hs hd
          exact { h with steps_le_m := le_trans h.steps_le_m (by simp [scanPayload]) }
      | cons b input =>
          have hs := oneStep
            (step_payload_more r s b input (List.replicate k true) [])
          have ht := ih input
            (rememberMarker (rememberInput s (some b)) (some true))
          simp only [scanPayload] at ht ⊢
          cases hp : scanPayload (k+1) input with
          | none =>
              rw [hp] at ht
              have ht' : EvalsToInTime machine.step
                  (cfg (some (.payload r))
                    (rememberMarker (rememberInput s (some b)) (some true))
                    input (true :: List.replicate k true) [])
                  (some (haltList machine [false])) (3*(input.length+k+2)) := by
                simpa [List.replicate_succ] using ht
              have h := EvalsToInTime.trans machine.step 1
                (3*(input.length+k+2)) _ _ (some (haltList machine [false])) hs ht'
              exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }
          | some tail =>
              rw [hp] at ht
              rcases ht with ⟨s', ht⟩
              refine ⟨s', ?_⟩
              have ht' : EvalsToInTime machine.step
                  (cfg (some (.payload r))
                    (rememberMarker (rememberInput s (some b)) (some true))
                    input (true :: List.replicate k true) [])
                  (some (cfg (some (afterField r)) s' tail [] []))
                  (3*(input.length+k+2)) := by
                simpa [List.replicate_succ] using ht
              have h := EvalsToInTime.trans machine.step 1
                (3*(input.length+k+2)) _ _ _ hs ht'
              exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }

/-- The unary and payload phases give a total field recognizer. -/
def unaryRun (r : Remaining) (word : List Bool) (k : Nat) (s : State) :
    match scanUnary word k with
    | some tail => Σ s', EvalsToInTime machine.step
        (cfg (some (.unary r)) s word (List.replicate k true) [])
        (some (cfg (some (afterField r)) s' tail [] []))
        (4 * (2*word.length + k + 1))
    | none => EvalsToInTime machine.step
        (cfg (some (.unary r)) s word (List.replicate k true) [])
        (some (haltList machine [false])) (4 * (2*word.length + k + 1)) := by
  induction word generalizing k s with
  | nil =>
      simp only [scanUnary]
      have hs := oneStep (step_unary_nil r s (List.replicate k true) [])
      have hd := rejectRun [] k (rememberInput s none)
      have h := EvalsToInTime.trans machine.step 1 (k+1) _ _ _ hs hd
      exact { h with steps_le_m := le_trans h.steps_le_m (by simp) }
  | cons b word ih =>
      cases b with
      | false =>
          simp only [scanUnary]
          cases k with
          | zero =>
              refine ⟨rememberMarker (rememberInput s (some false)) none, ?_⟩
              have hs := oneStep (step_unary_false_empty r s word [])
              exact { hs with steps_le_m := le_trans hs.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }
          | succ k =>
              have hs := oneStep
                (step_unary_false_nonempty r s word (List.replicate k true) [])
              have ht := payloadRun r k word
                (rememberMarker (rememberInput s (some false)) (some true))
              cases hp : scanPayload (k+1) word with
              | none =>
                  rw [hp] at ht
                  have ht' : EvalsToInTime machine.step
                      (cfg (some (.payload r))
                        (rememberMarker (rememberInput s (some false)) (some true))
                        word (true :: List.replicate k true) [])
                      (some (haltList machine [false])) (3*(word.length+k+2)) := by
                    simpa [List.replicate_succ] using ht
                  have h := EvalsToInTime.trans machine.step 1
                    (3*(word.length+k+2)) _ _ (some (haltList machine [false])) hs ht'
                  exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }
              | some tail =>
                  rw [hp] at ht
                  rcases ht with ⟨s', ht⟩
                  refine ⟨s', ?_⟩
                  have ht' : EvalsToInTime machine.step
                      (cfg (some (.payload r))
                        (rememberMarker (rememberInput s (some false)) (some true))
                        word (true :: List.replicate k true) [])
                      (some (cfg (some (afterField r)) s' tail [] []))
                      (3*(word.length+k+2)) := by
                    simpa [List.replicate_succ] using ht
                  have h := EvalsToInTime.trans machine.step 1
                    (3*(word.length+k+2)) _ _ _ hs ht'
                  exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }
      | true =>
          simp only [scanUnary]
          have hs := oneStep
            (step_unary_true r s word (List.replicate k true) [])
          have ht := ih (k+1) (rememberInput s (some true))
          cases hu : scanUnary word (k+1) with
          | none =>
              rw [hu] at ht
              have ht' : EvalsToInTime machine.step
                  (cfg (some (.unary r)) (rememberInput s (some true)) word
                    (true :: List.replicate k true) [])
                  (some (haltList machine [false])) (4*(2*word.length+(k+1)+1)) := by
                simpa [List.replicate_succ] using ht
              have h := EvalsToInTime.trans machine.step 1
                (4*(2*word.length+(k+1)+1)) _ _ (some (haltList machine [false])) hs ht'
              exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }
          | some tail =>
              rw [hu] at ht
              rcases ht with ⟨s', ht⟩
              refine ⟨s', ?_⟩
              have ht' : EvalsToInTime machine.step
                  (cfg (some (.unary r)) (rememberInput s (some true)) word
                    (true :: List.replicate k true) [])
                  (some (cfg (some (afterField r)) s' tail [] []))
                  (4*(2*word.length+(k+1)+1)) := by
                simpa [List.replicate_succ] using ht
              have h := EvalsToInTime.trans machine.step 1
                (4*(2*word.length+(k+1)+1)) _ _ _ hs ht'
              exact { h with steps_le_m := le_trans h.steps_le_m (by simp only [List.length_cons, Nat.succ_eq_add_one]; omega) }



 theorem scanPayload_suffix {k : Nat} {word tail : List Bool}
    (h : scanPayload k word = some tail) : tail.length ≤ word.length := by
  induction k generalizing word with
  | zero =>
      change some word = some tail at h
      cases Option.some.inj h
      exact le_rfl
  | succ k ih =>
      cases word with
      | nil => simp [scanPayload] at h
      | cons b word =>
          cases k with
          | zero => cases b <;> simp_all [scanPayload]
          | succ k =>
              have ht := ih h
              simp only [List.length_cons]
              omega

theorem scanUnary_suffix {word tail : List Bool} {k : Nat}
    (h : scanUnary word k = some tail) : tail.length ≤ word.length := by
  induction word generalizing k with
  | nil => simp [scanUnary] at h
  | cons b word ih =>
      cases b
      · have ht := scanPayload_suffix h
        simp only [List.length_cons]
        omega
      · have ht := ih h
        simp only [List.length_cons]
        omega

def finishAccept (word : List Bool) : Bool := word.isEmpty

def finishRun (word : List Bool) (s : State) :
    EvalsToInTime machine.step (cfg (some .finish) s word [] [])
      (some (haltList machine [finishAccept word])) (2*(word.length+1)) := by
  cases word with
  | nil =>
      have h := oneStep (step_finish_nil s)
      exact { h with steps_le_m := le_trans h.steps_le_m (by simp) }
  | cons b word =>
      have hs := oneStep (step_finish_cons s b word)
      have hd := rejectRun word 0 (rememberInput s (some b))
      have hd' : EvalsToInTime machine.step
          (cfg (some .reject) (rememberInput s (some b)) word [] [])
          (some (haltList machine [false])) (word.length+1) := by simpa using hd
      have h := EvalsToInTime.trans machine.step 1 (word.length+1)
        _ _ _ hs hd'
      exact { h with steps_le_m := le_trans h.steps_le_m (by simp [finishAccept]) }

def fieldsOneAccept (word : List Bool) : Bool :=
  match scanField word with | some tail => finishAccept tail | none => false

def fieldsTwoAccept (word : List Bool) : Bool :=
  match scanField word with | some tail => fieldsOneAccept tail | none => false

def fieldsThreeAccept (word : List Bool) : Bool :=
  match scanField word with | some tail => fieldsTwoAccept tail | none => false

def fieldsOneRun (word : List Bool) (s : State) :
    EvalsToInTime machine.step (cfg (some (.unary .one)) s word [] [])
      (some (haltList machine [fieldsOneAccept word])) (12*(word.length+1)) := by
  have hu := unaryRun .one word 0 s
  simp only [fieldsOneAccept, scanField]
  cases hf : scanUnary word 0 with
  | none =>
      have hu' : EvalsToInTime machine.step (cfg (some (.unary .one)) s word [] [])
          (some (haltList machine [false])) (4*(2*word.length+1)) := by
        simpa [hf] using hu
      exact { hu' with steps_le_m := le_trans hu'.steps_le_m (by omega) }
  | some tail =>
      rw [hf] at hu
      rcases hu with ⟨s',hu⟩
      have hfRun := finishRun tail s'
      have h := EvalsToInTime.trans machine.step (4*(2*word.length+1))
        (2*(tail.length+1)) _ _ _ hu hfRun
      have htail := scanUnary_suffix hf
      exact { h with steps_le_m := le_trans h.steps_le_m (by omega) }

def fieldsTwoRun (word : List Bool) (s : State) :
    EvalsToInTime machine.step (cfg (some (.unary .two)) s word [] [])
      (some (haltList machine [fieldsTwoAccept word])) (24*(word.length+1)) := by
  have hu := unaryRun .two word 0 s
  simp only [fieldsTwoAccept, scanField]
  cases hf : scanUnary word 0 with
  | none =>
      have hu' : EvalsToInTime machine.step (cfg (some (.unary .two)) s word [] [])
          (some (haltList machine [false])) (4*(2*word.length+1)) := by
        simpa [hf] using hu
      exact { hu' with steps_le_m := le_trans hu'.steps_le_m (by omega) }
  | some tail =>
      rw [hf] at hu
      rcases hu with ⟨s',hu⟩
      have ht := fieldsOneRun tail s'
      have h := EvalsToInTime.trans machine.step (4*(2*word.length+1))
        (12*(tail.length+1)) _ _ _ hu ht
      have htail := scanUnary_suffix hf
      exact { h with steps_le_m := le_trans h.steps_le_m (by omega) }

def fieldsThreeRun (word : List Bool) (s : State) :
    EvalsToInTime machine.step (cfg (some (.unary .three)) s word [] [])
      (some (haltList machine [fieldsThreeAccept word])) (36*(word.length+1)) := by
  have hu := unaryRun .three word 0 s
  simp only [fieldsThreeAccept, scanField]
  cases hf : scanUnary word 0 with
  | none =>
      have hu' : EvalsToInTime machine.step (cfg (some (.unary .three)) s word [] [])
          (some (haltList machine [false])) (4*(2*word.length+1)) := by
        simpa [hf] using hu
      exact { hu' with steps_le_m := le_trans hu'.steps_le_m (by omega) }
  | some tail =>
      rw [hf] at hu
      rcases hu with ⟨s',hu⟩
      have ht := fieldsTwoRun tail s'
      have h := EvalsToInTime.trans machine.step (4*(2*word.length+1))
        (24*(tail.length+1)) _ _ _ hu ht
      have htail := scanUnary_suffix hf
      exact { h with steps_le_m := le_trans h.steps_le_m (by omega) }

end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
