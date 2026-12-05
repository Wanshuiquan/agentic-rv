module

public import Extensions.UniformTC0.Routes.Machines.NumericQueries
public import Extensions.UniformTC0.Model.Timed.DyadicWidth

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSlice

open TripleScanner

/-- Whether the unique `1` delimiting the power of two has been seen. -/
inductive Mode where
  | before
  | after
  | bad
deriving DecidableEq

instance : Fintype Mode :=
  Fintype.ofList [.before, .after, .bad] (by intro q; cases q <;> simp)

def bit (b : Option Bool) : Bool := b.getD false

/-- Synchronous low-bit scanner.  Before the unique `1` of the first word it
compares the other two words.  From that bit onward it requires the proposed
remainder to be zero.  Extra bits in the first word are rejected. -/
abbrev lowAutomaton : Automaton where
  Q := Mode
  initial := .before
  transition q n x y :=
    match q with
    | .bad => .bad
    | .before =>
        match n with
        | none => .bad
        | some false => if bit x = bit y then .before else .bad
        | some true => if bit y then .bad else .after
    | .after =>
        match n with
        | none => if bit y then .bad else .after
        | some _ => .bad
  accept q := decide (q = .after)

@[simp] theorem low_accept (q : Mode) :
    lowAutomaton.accept q = decide (q = .after) := rfl

@[simp] theorem low_transition_bad (n x y) :
    lowAutomaton.transition .bad n x y = .bad := rfl

@[simp] theorem low_transition_before_false (x y) :
    lowAutomaton.transition .before (some false) x y =
      if bit x = bit y then .before else .bad := rfl

@[simp] theorem low_transition_before_true (x y) :
    lowAutomaton.transition .before (some true) x y =
      if bit y then .bad else .after := rfl

@[simp] theorem low_transition_after_none (x y) :
    lowAutomaton.transition .after none x y =
      if bit y then .bad else .after := rfl

/-- The word-level low-slice relation, including the requirement that all
bits of the proposed remainder at positions `k` and above are zero. -/
def LowWords : Nat → List Bool → List Bool → Prop
  | 0, _, y => AdditionScanner.value y = 0
  | k + 1, x, y =>
      x.head?.getD false = y.head?.getD false ∧ LowWords k x.tail y.tail

private theorem value_eq_zero_iff (bits : List Bool) :
    AdditionScanner.value bits = 0 ↔ ∀ b ∈ bits, b = false := by
  induction bits with
  | nil => simp [AdditionScanner.value]
  | cons b bits ih => cases b <;> simp [AdditionScanner.value, ih]

private theorem bad_result_state (n x y : List Bool) :
    result lowAutomaton Mode.bad n x y = Mode.bad := by
  by_cases h : n = [] ∧ x = [] ∧ y = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [result_empty]
  · rw [TripleScanner.result.eq_def]
    simp only [h, ↓reduceDIte, low_transition_bad]
    exact bad_result_state n.tail x.tail y.tail
termination_by n.length + x.length + y.length
decreasing_by cases n <;> cases x <;> cases y <;> simp_all <;> omega

private theorem bad_result (n x y : List Bool) :
    lowAutomaton.accept (result lowAutomaton Mode.bad n x y) = false := by
  rw [bad_result_state]; simp

private theorem after_result_state (x y : List Bool) :
    result lowAutomaton Mode.after [] x y =
      if AdditionScanner.value y = 0 then Mode.after else Mode.bad := by
  by_cases h : x = [] ∧ y = []
  · rcases h with ⟨rfl, rfl⟩
    simp [result_empty, AdditionScanner.value]
  · rw [TripleScanner.result.eq_def]
    simp only [List.nil_eq, true_and, h, ↓reduceDIte, List.head?_nil,
      List.tail_nil, low_transition_after_none]
    cases hy : bit y.head?
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      rw [after_result_state]
      have heq : AdditionScanner.value y = 0 ↔
          AdditionScanner.value y.tail = 0 := by
        rw [AdditionScanner.value_head_tail]
        cases y with
        | nil => simp
        | cons b ys => cases b <;> simp [bit] at hy ⊢
      by_cases ht : AdditionScanner.value y.tail = 0
      · have hf := heq.mpr ht
        simp [ht, hf]
      · have hf : AdditionScanner.value y ≠ 0 := by simpa [heq] using ht
        simp [ht, hf]
    · simp only [hy, ↓reduceIte]
      rw [bad_result_state]
      have hz : AdditionScanner.value y ≠ 0 := by
        cases y with
        | nil => simp [bit] at hy
        | cons b ys => cases b <;> simp [AdditionScanner.value, bit] at hy ⊢
      simp [hz]
termination_by x.length + y.length
decreasing_by cases x <;> cases y <;> simp_all <;> omega

private theorem after_result_correct (x y : List Bool) :
    lowAutomaton.accept
        (result lowAutomaton Mode.after [] x y) = true ↔
      AdditionScanner.value y = 0 := by
  rw [after_result_state]
  by_cases h : AdditionScanner.value y = 0 <;> simp [h, low_accept]

/-- Exact total behavior on an arbitrary pair of payload words when the first
payload is the canonical one-hot word for `2^k`. -/
theorem low_result_correct (k : Nat) (x y : List Bool) :
    lowAutomaton.accept
        (result lowAutomaton lowAutomaton.initial
          (List.replicate k false ++ [true]) x y) = true ↔
      LowWords k x y := by
  induction k generalizing x y with
  | zero =>
      rw [show List.replicate 0 false ++ [true] = [true] by rfl]
      rw [TripleScanner.result.eq_def]
      simp only [List.cons_ne_nil, false_and, ↓reduceDIte,
        List.head?_cons, List.tail_cons]
      change lowAutomaton.accept
        (result lowAutomaton
          (lowAutomaton.transition Mode.before (some true) x.head? y.head?)
          [] x.tail y.tail) = true ↔ _
      rw [low_transition_before_true]
      cases hy : bit y.head?
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]
        rw [after_result_correct]
        rw [LowWords, AdditionScanner.value_head_tail y]
        cases y with
        | nil => simp [AdditionScanner.value]
        | cons b ys => cases b <;> simp [bit] at hy ⊢
      · simp only [hy, ↓reduceIte]
        rw [bad_result_state]; simp
        have hz : AdditionScanner.value y ≠ 0 := by
          cases y with
          | nil => simp [bit] at hy
          | cons b ys => cases b <;> simp [AdditionScanner.value, bit] at hy ⊢
        simp [LowWords, hz]
  | succ k ih =>
      rw [show List.replicate (Nat.succ k) false =
        false :: List.replicate k false by exact List.replicate_succ]
      rw [TripleScanner.result.eq_def]
      simp only [List.cons_ne_nil, false_and, ↓reduceDIte,
        List.head?_cons, List.tail_cons]
      change lowAutomaton.accept
        (result lowAutomaton
          (lowAutomaton.transition Mode.before (some false) x.head? y.head?)
          (List.replicate k false ++ [true]) x.tail y.tail) = true ↔ _
      rw [low_transition_before_false]
      by_cases hxy : bit x.head? = bit y.head?
      · simp only [hxy, ↓reduceIte]
        rw [ih]
        change x.head?.getD false = y.head?.getD false at hxy
        simp [LowWords, hxy]
      · simp only [hxy, ↓reduceIte]
        rw [bad_result_state]; simp
        change ¬x.head?.getD false = y.head?.getD false at hxy
        simp [LowWords, hxy]

private theorem bit_double_mod (b : Bool) (a m : Nat) (hm : 0 < m) :
    (b.toNat + 2 * a) % (2 * m) = b.toNat + 2 * (a % m) := by
  cases b with
  | false => simpa [Nat.mul_mod_mul_left] using Nat.mul_mod_mul_left 2 a m
  | true =>
      simp only [Bool.toNat_true]
      rw [Nat.add_mod, Nat.mul_mod_mul_left]
      have hrem : a % m < m := Nat.mod_lt a hm
      have hone : 1 < 2 * m := by omega
      rw [Nat.mod_eq_of_lt hone]
      rw [Nat.mod_eq_of_lt (by omega)]

private theorem lowWords_value (k : Nat) (x y : List Bool) :
    LowWords k x y ↔
      AdditionScanner.value y = AdditionScanner.value x % (2 ^ k) := by
  induction k generalizing x y with
  | zero => simp [LowWords, Nat.mod_one]
  | succ k ih =>
      rw [LowWords, ih]
      rw [AdditionScanner.value_head_tail x, AdditionScanner.value_head_tail y]
      rw [pow_succ, show 2 ^ k * 2 = 2 * 2 ^ k by omega]
      rw [bit_double_mod _ _ _ (pow_pos (by decide) _)]
      have hrem := Nat.mod_lt (AdditionScanner.value x.tail)
        (Nat.two_pow_pos k)
      have double_inj (a b : Nat) : (2 * a = 2 * b) ↔ a = b := by omega
      cases hx : x.head?.getD false <;> cases hy : y.head?.getD false
      · simp only [true_and, Bool.toNat_false]
        constructor
        · intro h; omega
        · intro h; omega
      · simp only [Bool.false_eq_true, false_and, Bool.toNat_false, Bool.toNat_true]
        constructor
        · intro h; contradiction
        · intro h
          have hm := congrArg (fun z : Nat => z % 2) h
          norm_num [Nat.add_mod, Nat.mul_mod] at hm
      · simp only [Bool.true_eq_false, false_and, Bool.toNat_false, Bool.toNat_true]
        constructor
        · intro h; contradiction
        · intro h
          have hm := congrArg (fun z : Nat => z % 2) h
          norm_num [Nat.add_mod, Nat.mul_mod] at hm
      · simp only [true_and, Bool.toNat_true]
        constructor
        · intro h; omega
        · intro h; omega


/-- On canonical numeric fields the scanner decides remainder by a variable
power of two. -/
theorem low_numeric_correct (k x y : Nat) :
    lowAutomaton.accept
        (result lowAutomaton lowAutomaton.initial
          (Computability.encodeNat (2 ^ k))
          (Computability.encodeNat x) (Computability.encodeNat y)) = true ↔
      y = x % (2 ^ k) := by
  rw [Model.Timed.encodeNat_pow_two, low_result_correct,
    lowWords_value, NumericQueries.value_encodeNat, NumericQueries.value_encodeNat]

/-- Numeric three-field encoding shared with the other arithmetic witnesses. -/
def encoding (q : Nat × Nat × Nat) : List Bool := NumericQueries.encoding q

/-- Actual finite-machine witness for low slicing.  Its answer is total: away
from powers of two it is the answer of the explicit finite scanner above. -/
def lowWitness : BoolLinearWitness encoding (fun q =>
    lowAutomaton.accept
      (result lowAutomaton lowAutomaton.initial
        (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
        (Computability.encodeNat q.2.2))) where
  program := TripleQuery.program lowAutomaton
  coefficient := 3
  coefficient_pos := by decide
  run q := by
    have h := TripleQuery.run lowAutomaton
      (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
      (Computability.encodeNat q.2.2)
    rw [encoding, NumericQueries.encoding_eq]
    exact { h with
      steps_le_m := by
        apply le_trans h.steps_le_m
        rw [TripleQuery.encode_length]
        simp only [Prod.fst, Prod.snd]
        omega }

/-- The witness agrees with numeric remainder on every power-of-two slice. -/
theorem lowWitness_correct (k x y : Nat) :
    lowAutomaton.accept
      (result lowAutomaton lowAutomaton.initial
        (Computability.encodeNat (2 ^ k))
        (Computability.encodeNat x) (Computability.encodeNat y)) =
      decide (y = x % (2 ^ k)) := by
  apply Bool.eq_iff_iff.mpr
  simpa using low_numeric_correct k x y

theorem low_computableInLinearQueryTime :
    Model.ComputableInLinearQueryTime encoding (fun q =>
      lowAutomaton.accept
        (result lowAutomaton lowAutomaton.initial
          (Computability.encodeNat q.1) (Computability.encodeNat q.2.1)
          (Computability.encodeNat q.2.2))) :=
  lowWitness.computableInLinearQueryTime

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSlice
