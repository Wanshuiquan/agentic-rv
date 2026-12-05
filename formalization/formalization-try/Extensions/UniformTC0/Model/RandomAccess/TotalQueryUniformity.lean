module
public import Extensions.UniformTC0.Model.RandomAccess.Bridge
public import Extensions.UniformTC0.Routes.Machines.RestrictedWitness

@[expose] public section
namespace RV.Extensions.UniformTC0.Model.RandomAccess
open Classical
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines
noncomputable section

/-- Membership in the canonical query encoding. The computational witness for
this predicate must inspect the actual raw word. -/
def CanonicalQueryWord (word : List Bool) : Prop := ∃ q : LocalQuery, q.encode = word

/-- Total direct-connection semantics on raw words. Choice is used only to name
the query represented by an already canonical word; it is not a machine step. -/
def totalQueryAnswer (function : LocalQuery → Bool) (word : List Bool) : Bool :=
  if h : CanonicalQueryWord word then function (Classical.choose h) else false

theorem totalQueryAnswer_invalid (function : LocalQuery → Bool) (word : List Bool)
    (h : ¬ CanonicalQueryWord word) : totalQueryAnswer function word = false := by
  simp [totalQueryAnswer,h]

theorem totalQueryAnswer_encode (hinj : Function.Injective LocalQuery.encode)
    (function : LocalQuery → Bool) (q : LocalQuery) :
    totalQueryAnswer function q.encode = function q := by
  have h : CanonicalQueryWord q.encode := ⟨q,rfl⟩
  rw [totalQueryAnswer,dif_pos h]
  exact congrArg function (hinj (Classical.choose_spec h))

/-- Parse and validate the original word, then run the existing query program
on that same word. Invalid words drain and reject. No decoded tuple is supplied
to the machine and no preprocessing is omitted from its clock. -/
def totalQueryWitness
    (valid : BoolLinearWitness (id : List Bool → List Bool)
      (fun word => decide (CanonicalQueryWord word)))
    {function : LocalQuery → Bool} (W : BoolLinearWitness LocalQuery.encode function) :
    BoolLinearWitness (id : List Bool → List Bool) (totalQueryAnswer function) := by
  let selected : {word : List Bool // CanonicalQueryWord word} → LocalQuery :=
    fun word => Classical.choose word.property
  let R : BoolLinearWitness
      (fun word : {word : List Bool // CanonicalQueryWord word} => word.val)
      (fun word => function (selected word)) := {
    program := W.program
    coefficient := W.coefficient
    coefficient_pos := W.coefficient_pos
    run := fun word => by
      have he : (selected word).encode = word.val := Classical.choose_spec word.property
      simpa only [he] using W.run (selected word) }

  exact (BoolLinearWitness.under CanonicalQueryWord valid R).congr (by intro word; rfl)

/-- A single standard finite-control machine decides the complete raw-word
local relation, rejecting malformed query encodings, in linear word length. -/
def TotalLinearDirectConnection (function : LocalQuery → Bool) : Prop :=
  ∃ machine : Standard.Machine, ∃ coefficient : Nat, 0 < coefficient ∧
    ∀ word : List Bool,
      DecidesInTime machine word (totalQueryAnswer function word)
        (coefficient * (word.length+1))

theorem totalQueryWitness_standard
    (valid : BoolLinearWitness (id : List Bool → List Bool)
      (fun word => decide (CanonicalQueryWord word)))
    {function : LocalQuery → Bool} (W : BoolLinearWitness LocalQuery.encode function) :
    TotalLinearDirectConnection function := by
  let T := totalQueryWitness valid W
  let c := (ofBoolMachine T.program).macroCost+4
  refine ⟨(ofBoolMachine T.program).compile,c*(T.coefficient+1),?_,?_⟩
  · dsimp [c]; positivity
  · intro word
    have h := ofBoolMachine.runCompiled T.program word (totalQueryAnswer function word)
      (T.coefficient*(word.length+1)) (T.run word)
    apply h.mono
    change c*(T.coefficient*(word.length+1)+word.length+1) ≤
      c*(T.coefficient+1)*(word.length+1)
    nlinarith

/-- The total answer is precisely the direct-connection language of canonical
query encodings, with no additional accepted malformed words. -/
theorem totalQueryAnswer_iff (hinj : Function.Injective LocalQuery.encode)
    (function : LocalQuery → Bool) (word : List Bool) :
    totalQueryAnswer function word = true ↔
      ∃ q : LocalQuery, q.encode = word ∧ function q = true := by
  constructor
  · intro h
    by_cases hw : CanonicalQueryWord word
    · exact ⟨Classical.choose hw,Classical.choose_spec hw,by
        simpa only [totalQueryAnswer,dif_pos hw] using h⟩
    · simp [totalQueryAnswer,hw] at h
  · rintro ⟨q,rfl,hq⟩
    rwa [totalQueryAnswer_encode hinj]

/-- The very same total raw-word machine satisfies the standard logarithmic
clock on the polynomial gate-label domain. -/
theorem TotalLinearDirectConnection.standardDLogTime
    {function : LocalQuery → Bool} (h : TotalLinearDirectConnection function)
    (hinj : Function.Injective LocalQuery.encode) (c k : Nat) :
    DLogTimeDirectConnection function c k := by
  rcases h with ⟨M,a,ha,hrun⟩
  let B := 7+6*((c+1).size+k)
  refine ⟨M,a*(B+1),Nat.mul_pos ha (Nat.succ_pos B),?_⟩
  intro q hq
  have h := hrun q.encode
  rw [totalQueryAnswer_encode hinj] at h
  apply h.mono
  have hlen := LocalQuery.encode_length_le_logarithmic q c k hq
  change q.encode.length ≤ B*((q.inputLength+1).size+1) at hlen
  have hb : q.encode.length+1 ≤ (B+1)*((q.inputLength+1).size+1) := by nlinarith
  calc
    a*(q.encode.length+1) ≤ a*((B+1)*((q.inputLength+1).size+1)) := Nat.mul_le_mul_left a hb
    _ = a*(B+1)*((q.inputLength+1).size+1) := by ring

end
end RV.Extensions.UniformTC0.Model.RandomAccess
