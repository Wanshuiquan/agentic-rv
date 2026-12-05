module

public import Extensions.UniformTC0.Routes.Machines.RecordProjectionRun

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
noncomputable section
open Embedding

def fieldCosts (fields : List (List Bool)) : Nat :=
  (fields.map fun w => 2*w.length+2).sum

/-- Parse and discard a fixed prefix of complete fields. -/
def skipFields (selected : Nat) (p : Nat) (hp : p ≤ selected)
    (fields : List (List Bool)) (hend : p + fields.length = selected)
    (input buffer output : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .unary) (stateAt selected p hp)
        (encodeFields fields ++ input) [] buffer output)
      (some (cfg selected (some .unary) (stateAt selected selected le_rfl)
        input [] buffer output)) (fieldCosts fields) := by
  induction fields generalizing p with
  | nil =>
      simp only [List.length_nil, Nat.add_zero] at hend
      subst p
      simpa [encodeFields, fieldCosts] using
        (EvalsToInTime.refl (machine selected).step
          (cfg selected (some .unary) (stateAt selected selected le_rfl)
            input [] buffer output))
  | cons bits fields ih =>
      have hp' : p < selected := by simp at hend; omega
      have hs := skipField selected p hp' bits (encodeFields fields ++ input) buffer output
      have hr := ih (p := p+1) (by omega) (by simp at hend ⊢; omega)
      have h := EvalsToInTime.trans (machine selected).step (2*bits.length+2)
        (fieldCosts fields) _ _ _ hs hr
      convert h using 1
      · simp [encodeFields, List.append_assoc]
      · simp [fieldCosts]
        omega

/-- Parse the selected field, preserving its payload and clearing both parser stacks. -/
def selectField (selected : Nat) (bits suffix : List Bool) :
    EvalsToInTime (machine selected).step
      (cfg selected (some .unary) (stateAt selected selected le_rfl)
        (encodeField bits ++ suffix) [] [] [])
      (some (cfg selected (some .cleanup) (stateAt selected selected le_rfl)
        suffix [] [] bits)) (3*bits.length+3) := by
  have hu := readUnary selected selected le_rfl bits.length (bits++suffix) [] [] []
  simp only [List.append_nil] at hu
  have hk := keepPayload selected bits suffix [] []
  have hr := restorePayload selected bits.reverse suffix [] []
  simp only [List.append_nil] at hk
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at hr
  have h1 := EvalsToInTime.trans (machine selected).step (bits.length+1)
    (bits.length+1) _ _ _ hu hk
  have h2 := EvalsToInTime.trans (machine selected).step
    ((bits.length+1)+(bits.length+1)) (bits.length+1) _ _ _ h1 hr
  convert h2 using 1
  · simp [encodeField, List.append_assoc]
  · omega

@[simp] theorem init_eq (selected : Nat) (word : List Bool) :
    initList (machine selected) word =
      cfg selected (some .unary) (initialState selected) word [] [] [] := by
  unfold initList cfg
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (selected : Nat) (word : List Bool) :
    haltList (machine selected) word = cfg selected none (initialState selected) [] [] [] word := by
  unfold haltList cfg
  congr 2
  funext k
  cases k <;> rfl

@[simp] theorem initial_eq_stateAt (selected : Nat) :
    (initialState selected) = stateAt selected 0 (by omega) := by
  simp [initialState, stateAt]

/-- Full execution: skip the prefix fields, select one payload, and consume the
entire serialized suffix before halting cleanly. -/
def runFields (selected : Nat) (pre : List (List Bool))
    (target suffix : List Bool) (hlen : pre.length = selected) :
    EvalsToInTime (machine selected).step
      (initList (machine selected)
        (encodeFields pre ++ encodeField target ++ suffix))
      (some (haltList (machine selected) target))
      (fieldCosts pre + (3*target.length+3) + (suffix.length+2)) := by
  have hs := skipFields selected 0 (by omega) pre (by simpa using hlen)
    (encodeField target ++ suffix) [] []
  rw [← initial_eq_stateAt selected] at hs
  have ht := selectField selected target suffix
  have hc := cleanupWord selected suffix target
  have h1 := EvalsToInTime.trans (machine selected).step (fieldCosts pre)
    (3*target.length+3) _ _ _ hs ht
  have h2 := EvalsToInTime.trans (machine selected).step
    ((3*target.length+3)+fieldCosts pre) (suffix.length+2) _ _ _ h1 hc
  have h2' : EvalsToInTime (machine selected).step
      (cfg selected (some .unary) (initialState selected)
        (encodeFields pre ++ encodeField target ++ suffix) [] [] [])
      (some (cfg selected none (initialState selected) [] [] [] target))
      (fieldCosts pre + (3*target.length+3) + (suffix.length+2)) :=
    { steps := h2.steps
      evals_in_steps := by simpa [List.append_assoc] using h2.evals_in_steps
      steps_le_m := by have := h2.steps_le_m; omega }
  rw [init_eq, halt_eq]
  exact h2'

/-- Canonical record serialization for a fixed family of numeric fields. -/
def encodeRecord {n : Nat} (q : Fin n → Nat) : List Bool :=
  (List.ofFn fun i => Model.LocalQuery.encodeField (q i)).flatten

@[simp] theorem encodeFields_append (a b : List (List Bool)) :
    encodeFields (a ++ b) = encodeFields a ++ encodeFields b := by
  simp [encodeFields]

@[simp] theorem encodeFields_concat (a : List (List Bool)) (w : List Bool) :
    encodeFields (a.concat w) = encodeFields a ++ encodeField w := by
  simp [encodeFields, List.concat_eq_append]

theorem encodeFields_split (fields : List (List Bool)) (j : Nat)
    (hj : j < fields.length) :
    encodeFields fields = encodeFields (fields.take j) ++ encodeField fields[j] ++
      encodeFields (fields.drop (j+1)) := by
  have ht := List.take_concat_get (l := fields) (i := j) hj
  have ha := List.take_append_drop (j+1) fields
  calc
    encodeFields fields = encodeFields (fields.take (j+1) ++ fields.drop (j+1)) :=
      congrArg encodeFields ha.symm
    _ = encodeFields ((fields.take j).concat fields[j] ++ fields.drop (j+1)) := by rw [ht]
    _ = _ := by
      simp only [encodeFields_append, encodeFields_concat]

@[simp] theorem encodeRecord_eq_encodeFields {n : Nat} (q : Fin n → Nat) :
    encodeRecord q = encodeFields (List.ofFn fun i => Computability.encodeNat (q i)) := by
  unfold encodeRecord encodeFields
  rw [List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp [Model.LocalQuery.encodeField, encodeField, Function.comp_def]

@[simp] theorem encodedField_length (bits : List Bool) :
    (encodeField bits).length = 2*bits.length+1 := by
  simp [encodeField]
  omega

theorem fieldCosts_eq (fields : List (List Bool)) :
    fieldCosts fields = (encodeFields fields).length + fields.length := by
  induction fields with
  | nil => rfl
  | cons w fields ih =>
      change 2*w.length+2 + fieldCosts fields =
        (encodeField w ++ encodeFields fields).length + (fields.length+1)
      rw [ih]
      simp
      omega

theorem fields_length_le_encodeFields (fields : List (List Bool)) :
    fields.length ≤ (encodeFields fields).length := by
  induction fields with
  | nil => simp
  | cons w fields ih =>
      change fields.length+1 ≤ (encodeField w ++ encodeFields fields).length
      simp
      omega

/-- Actual linear transducer for any fixed finite family of numeric fields. -/
def witness {n : Nat} (j : Fin n) :
    WordLinearWitness encodeRecord Computability.encodeNat (fun q : Fin n → Nat => q j) := by
  let selected : Nat := j.val
  refine
    { program := program selected
      coefficient := 8
      coefficient_pos := by decide
      outputCoefficient := 1
      output_length := ?_
      run := ?_ }
  · intro q
    let words := List.ofFn fun i : Fin n => Computability.encodeNat (q i)
    have hj : j.val < words.length := by simp [words]
    have hs := encodeFields_split words j.val hj
    have ht : words[j.val] = Computability.encodeNat (q j) := by simp [words]
    have hl := congrArg List.length hs
    rw [encodeRecord_eq_encodeFields]
    change (Computability.encodeNat (q j)).length ≤ 1 * ((encodeFields words).length + 1)
    rw [ht] at hl
    simp [encodeField] at hl
    omega
  · intro q
    let words := List.ofFn fun i : Fin n => Computability.encodeNat (q i)
    let pre := words.take j.val
    let suffix := encodeFields (words.drop (j.val+1))
    have hj : j.val < words.length := by simp [words]
    let target := words[j.val]'hj
    have hprefix : pre.length = selected := by simp [pre, words, selected, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
    have htarget : target = Computability.encodeNat (q j) := by
      simp [target, words]
    have hsplit := encodeFields_split words j.val hj
    have hr := runFields selected pre target suffix hprefix
    rw [← hsplit] at hr
    rw [← encodeRecord_eq_encodeFields q] at hr
    rw [htarget] at hr
    have hinput : encodeRecord q =
        encodeFields pre ++ encodeField (Computability.encodeNat (q j)) ++ suffix := by
      rw [encodeRecord_eq_encodeFields]
      change encodeFields words = _
      rw [hsplit]
      have hw : words[j.val] = Computability.encodeNat (q j) := by simpa [target] using htarget
      rw [hw]
    have hcost := fieldCosts_eq pre
    have hpre := fields_length_le_encodeFields pre
    have hcostle : fieldCosts pre ≤ 2*(encodeFields pre).length := by omega
    have hlen := congrArg List.length hinput
    have hrecord := congrArg List.length (encodeRecord_eq_encodeFields q)
    change (encodeRecord q).length = (encodeFields words).length at hrecord
    have hwords : (encodeFields words).length =
        (encodeFields (List.ofFn fun i : Fin n => Computability.encodeNat (q i))).length := by
      rfl
    refine { hr with steps_le_m := ?_ }
    have hs := hr.steps_le_m
    simp [encodeField] at hlen
    omega

/-- The multiplication source-address format uses exactly fourteen fields. -/
def witness14 (j : Fin 14) :
    WordLinearWitness encodeRecord Computability.encodeNat (fun q : Fin 14 → Nat => q j) :=
  witness j

end
end RV.Extensions.UniformTC0.Routes.Machines.RecordProjection
