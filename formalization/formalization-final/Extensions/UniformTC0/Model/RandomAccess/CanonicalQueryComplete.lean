module
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryRun
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryHeaderRun
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryFieldSemantics
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryScanSemantics

@[expose] public section
open Computability StateTransition Turing
namespace RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines

/-- Executable shape predicate mirrored by the finite parser. -/
def rawAccept : List Bool → Bool
  | false::false::false::rest => fieldsTwoAccept rest
  | false::false::true::rest => fieldsTwoAccept rest
  | false::true::false::rest => fieldsThreeAccept rest
  | false::true::true::_::rest => fieldsTwoAccept rest
  | true::false::false::rest => fieldsTwoAccept rest
  | true::false::true::rest => fieldsThreeAccept rest
  | true::true::false::rest => fieldsThreeAccept rest
  | _ => false

def widen {a : machine.Cfg} {answer : Bool} {m n : Nat}
    (h : EvalsToInTime machine.step a (some (haltList machine [answer])) m)
    (hmn : m ≤ n) : EvalsToInTime machine.step a
      (some (haltList machine [answer])) n :=
  { h with steps_le_m := le_trans h.steps_le_m hmn }

/-- The actual parser is total on every raw word, including malformed ones. -/
def run (word : List Bool) :
    EvalsToInTime machine.step (initList machine word)
      (some (haltList machine [rawAccept word])) (50*(word.length+1)) := by
  rw [init_eq]
  rcases word with _ | ⟨a,word⟩
  · simpa [rawAccept] using widen (headerMissingRun 0 initialState) (by omega)
  rcases word with _ | ⟨b,word⟩
  · simpa [rawAccept] using widen (headerOneShortRun a) (by omega)
  rcases word with _ | ⟨c,rest⟩
  · simpa [rawAccept] using widen (headerTwoShortRun a b) (by omega)
  have hh := headerRun a b c rest
  cases a <;> cases b <;> cases c
  · have ht := fieldsTwoRun rest (headerState false false false)
    have h := EvalsToInTime.trans machine.step 3 (24*(rest.length+1)) _ _ _ hh ht
    exact widen h (by simp only [List.length_cons]; omega)
  · have ht := fieldsTwoRun rest (headerState false false true)
    have h := EvalsToInTime.trans machine.step 3 (24*(rest.length+1)) _ _ _ hh ht
    exact widen h (by simp only [List.length_cons]; omega)
  · have ht := fieldsThreeRun rest (headerState false true false)
    have h := EvalsToInTime.trans machine.step 3 (36*(rest.length+1)) _ _ _ hh ht
    exact widen h (by simp only [List.length_cons]; omega)
  · cases rest with
    | nil =>
        have ht := constMissingRun (headerState false true true)
        have h := EvalsToInTime.trans machine.step 3 2 _ _ _ hh ht
        exact widen h (by simp [rawAccept])
    | cons value rest =>
        have hb := constBitRun (headerState false true true) value rest
        have ht := fieldsTwoRun rest
          (rememberInput (headerState false true true) (some value))
        have h1 := EvalsToInTime.trans machine.step 3 1 _ _ _ hh hb
        have h := EvalsToInTime.trans machine.step 4 (24*(rest.length+1)) _ _ _ h1 ht
        exact widen h (by simp only [List.length_cons]; omega)
  · have ht := fieldsTwoRun rest (headerState true false false)
    have h := EvalsToInTime.trans machine.step 3 (24*(rest.length+1)) _ _ _ hh ht
    exact widen h (by simp only [List.length_cons]; omega)
  · have ht := fieldsThreeRun rest (headerState true false true)
    have h := EvalsToInTime.trans machine.step 3 (36*(rest.length+1)) _ _ _ hh ht
    exact widen h (by simp only [List.length_cons]; omega)
  · have ht := fieldsThreeRun rest (headerState true true false)
    have h := EvalsToInTime.trans machine.step 3 (36*(rest.length+1)) _ _ _ hh ht
    exact widen h (by simp only [List.length_cons]; omega)
  · have ht := rejectRun rest 0 (headerState true true true)
    have ht' : EvalsToInTime machine.step
        (cfg (some .reject) (headerState true true true) rest [] [])
        (some (haltList machine [false])) (rest.length+1) := by simpa using ht
    have h := EvalsToInTime.trans machine.step 3 (rest.length+1) _ _ _ hh ht'
    exact widen h (by simp only [List.length_cons]; omega)


theorem rawAccept_true_iff (word : List Bool) :
    rawAccept word = true ↔ ∃ q : LocalQuery, q.encode = word := by
  constructor
  · intro h
    rcases word with _ | ⟨a, word⟩
    · simp [rawAccept] at h
    rcases word with _ | ⟨b, word⟩
    · simp [rawAccept] at h
    rcases word with _ | ⟨c, rest⟩
    · simp [rawAccept] at h
    cases a <;> cases b <;> cases c
    · obtain ⟨n, g, rfl⟩ := (fieldsTwoAccept_iff rest).mp h
      exact ⟨.gateExists n g, rfl⟩
    · obtain ⟨n, g, rfl⟩ := (fieldsTwoAccept_iff rest).mp h
      exact ⟨.isOutput n g, rfl⟩
    · obtain ⟨n, g, i, rfl⟩ := (fieldsThreeAccept_iff rest).mp h
      exact ⟨.isInput n g i, by simp [LocalQuery.encode, List.append_assoc]⟩
    · rcases rest with _ | ⟨value, rest⟩
      · simp [rawAccept] at h
      · obtain ⟨n, g, rfl⟩ := (fieldsTwoAccept_iff rest).mp h
        exact ⟨.isConst n g value, rfl⟩
    · obtain ⟨n, g, rfl⟩ := (fieldsTwoAccept_iff rest).mp h
      exact ⟨.isNeg n g, rfl⟩
    · obtain ⟨n, g, cutoff, rfl⟩ := (fieldsThreeAccept_iff rest).mp h
      exact ⟨.isThreshold n g cutoff, by simp [LocalQuery.encode, List.append_assoc]⟩
    · obtain ⟨n, parent, child, rfl⟩ := (fieldsThreeAccept_iff rest).mp h
      exact ⟨.edge n parent child, by simp [LocalQuery.encode, List.append_assoc]⟩
    · simp [rawAccept] at h
  · rintro ⟨q, rfl⟩
    cases q with
    | gateExists n g =>
        exact (fieldsTwoAccept_iff _).mpr ⟨n, g, rfl⟩
    | isOutput n g =>
        exact (fieldsTwoAccept_iff _).mpr ⟨n, g, rfl⟩
    | isInput n g i =>
        exact (fieldsThreeAccept_iff _).mpr ⟨n, g, i, rfl⟩
    | isConst n g value =>
        exact (fieldsTwoAccept_iff _).mpr ⟨n, g, rfl⟩
    | isNeg n g =>
        exact (fieldsTwoAccept_iff _).mpr ⟨n, g, rfl⟩
    | isThreshold n g cutoff =>
        exact (fieldsThreeAccept_iff _).mpr ⟨n, g, cutoff, rfl⟩
    | edge n parent child =>
        exact (fieldsThreeAccept_iff _).mpr ⟨n, parent, child, rfl⟩

local instance queryImageDecidable (word : List Bool) :
    Decidable (∃ q : LocalQuery, q.encode = word) :=
  decidable_of_iff (rawAccept word = true) (rawAccept_true_iff word)

theorem rawAccept_eq (word : List Bool) :
    rawAccept word = decide (∃ q : LocalQuery, q.encode = word) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using rawAccept_true_iff word

/-- A concrete finite machine recognizes exactly the canonical encodings of
local direct-connection queries, on every raw Boolean word. -/
def validWitness : BoolLinearWitness (id : List Bool → List Bool)
    (fun word => decide (∃ q : LocalQuery, q.encode = word)) where
  program := program
  coefficient := 50
  coefficient_pos := by omega
  run word := by
    rw [← rawAccept_eq word]
    simpa using run word


end RV.Extensions.UniformTC0.Model.RandomAccess.CanonicalQuery
