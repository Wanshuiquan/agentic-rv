module

public import Extensions.UniformTC0.Model.Timed.DFA
public import Extensions.UniformTC0.Layout.Basic

@[expose] public section

/-!
# Timed recognition of normalized dyadic widths

For a fixed vocabulary and number of free variables, normalized tuple widths
are powers of two whose exponents form one residue class modulo three.  The
scanner below recognizes their canonical little-endian `encodeNat` words.  It
is not a recognizer for arbitrarily zero-extended binary words.
-/

open Computability

namespace RV.Extensions.UniformTC0.Model.Timed

open RV.Extensions.UniformTC0

/-- Fixed exponent contributed by tags, schema padding, and free variables. -/
def widthOffset (σ : Vocabulary) (n : Nat) : Nat :=
  5 + Fintype.card σ.Rel + Layout.argumentExponent σ + n

/-- The fixed width coefficient is exactly a power of two. -/
theorem widthCoefficient_eq_pow (σ : Vocabulary) (n : Nat) :
    Layout.widthCoefficient σ n = 2 ^ widthOffset σ n := by
  simp [Layout.widthCoefficient, widthOffset, Layout.relationSlots,
    Layout.argumentSlots, Layout.variableSlots]
  ring

/-- Exact power-of-two normal form for every rectangular width. -/
theorem width_eq_pow (σ : Vocabulary) (n k : Nat) :
    Layout.width σ n k = 2 ^ (widthOffset σ n + k * 3) := by
  rw [Layout.width_eq_coefficient_mul_cube, widthCoefficient_eq_pow]
  simp only [Layout.capacity]
  rw [← pow_mul, ← pow_add]

/-- Finite scanner state: while scanning zeros it stores whether the fixed
prefix has been reached and the zero count modulo three. -/
inductive DyadicWidthState (offset : Nat) where
  | scan (capped : Fin (offset + 1)) (residue : Fin 3)
  | accept
  | dead
deriving DecidableEq, Fintype

namespace DyadicWidthState

/-- Saturated prefix counter after `zeros` zero bits. -/
def capped (offset zeros : Nat) : Fin (offset + 1) :=
  ⟨min zeros offset, by omega⟩

/-- Zero count modulo three. -/
def residue (zeros : Nat) : Fin 3 := ⟨zeros % 3, Nat.mod_lt _ (by omega)⟩

/-- A zero advances both finite counters; a one accepts exactly at the desired
prefix/residue state. Any symbol after a one makes the word invalid. -/
def transition (offset : Nat) : DyadicWidthState offset → Bool → DyadicWidthState offset
  | .scan capped residue, false =>
      .scan ⟨min (capped.val + 1) offset, by omega⟩
        ⟨(residue.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  | .scan capped residue, true =>
      if capped.val = offset ∧ residue.val = offset % 3 then .accept else .dead
  | .accept, _ => .dead
  | .dead, _ => .dead

@[simp] theorem transition_scan_false (offset zeros : Nat) :
    transition offset (.scan (capped offset zeros) (residue zeros)) false =
      .scan (capped offset (zeros + 1)) (residue (zeros + 1)) := by
  simp only [transition]
  congr 1
  · apply Fin.ext
    simp [capped]
    omega
  · apply Fin.ext
    simp [residue]

end DyadicWidthState

/-- DFA for words `false^(offset+3*k) ++ [true]`. -/
def dyadicWidthDFA (offset : Nat) : BoolDFA where
  State := DyadicWidthState offset
  start := .scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0)
  transition := DyadicWidthState.transition offset
  accept
    | .accept => true
    | _ => false

def runState (offset : Nat) (state : DyadicWidthState offset)
    (word : List Bool) : DyadicWidthState offset :=
  word.foldl (DyadicWidthState.transition offset) state

@[simp] theorem runState_nil (offset : Nat) (state : DyadicWidthState offset) :
    runState offset state [] = state := rfl

@[simp] theorem runState_cons (offset : Nat) (state : DyadicWidthState offset)
    (bit : Bool) (word : List Bool) :
    runState offset state (bit :: word) =
      runState offset (DyadicWidthState.transition offset state bit) word := rfl

@[simp] theorem runState_dead (offset : Nat) (word : List Bool) :
    runState offset .dead word = .dead := by
  induction word with
  | nil => rfl
  | cons bit tail ih => simpa [runState_cons, DyadicWidthState.transition] using ih

@[simp] theorem runState_accept (offset : Nat) (word : List Bool) :
    runState offset .accept word = if word = [] then .accept else .dead := by
  cases word with
  | nil => rfl
  | cons bit tail => simp [runState_cons, DyadicWidthState.transition]

/-- A scan state can reach `accept` only on a block of zeros followed by one
final `true`; this lemma is independent of the particular counters. -/
theorem runState_scan_eq_accept_iff (offset : Nat)
    (capped : Fin (offset + 1)) (residue : Fin 3) (word : List Bool) :
    runState offset (.scan capped residue) word = .accept ↔
      ∃ zeros, word = List.replicate zeros false ++ [true] ∧
        DyadicWidthState.transition offset
          (runState offset (.scan capped residue) (List.replicate zeros false))
          true = .accept := by
  induction word generalizing capped residue with
  | nil =>
      constructor
      · intro h
        simp [runState] at h
      · rintro ⟨zeros, hword, hfinal⟩
        cases zeros <;> simp at hword
  | cons bit tail ih =>
    cases bit with
    | false =>
      simp only [runState_cons, DyadicWidthState.transition]
      rw [ih]
      constructor
      · rintro ⟨zeros, htail, hfinal⟩
        refine ⟨zeros + 1, ?_, ?_⟩
        · rw [List.replicate_succ]
          simp only [List.cons_append, List.cons.injEq, true_and]
          exact htail
        · rw [List.replicate_succ, runState_cons]
          exact hfinal
      · rintro ⟨zeros, hword, hfinal⟩
        cases zeros with
        | zero => simp at hword
        | succ zeros =>
          rw [List.replicate_succ] at hword hfinal
          simp only [List.cons_append, List.cons.injEq, true_and] at hword
          exact ⟨zeros, hword, hfinal⟩
    | true =>
      by_cases hgood : capped.val = offset ∧ residue.val = offset % 3
      · rw [runState_cons]
        rw [show DyadicWidthState.transition offset (.scan capped residue) true = .accept by
          simp [DyadicWidthState.transition, hgood]]
        have hleft : runState offset (.accept : DyadicWidthState offset) tail = .accept ↔
            tail = [] := by
          rw [runState_accept]
          by_cases htail : tail = [] <;> simp [htail]
        rw [hleft]
        constructor
        · intro htail
          subst tail
          refine ⟨0, rfl, ?_⟩
          simp [runState, DyadicWidthState.transition, hgood]
        · rintro ⟨zeros, hword, hfinal⟩
          cases zeros with
          | zero => simpa using hword
          | succ zeros => simp [List.replicate_succ] at hword
      · rw [runState_cons]
        rw [show DyadicWidthState.transition offset (.scan capped residue) true = .dead by
          simp [DyadicWidthState.transition, hgood]]
        rw [runState_dead]
        constructor
        · intro h
          contradiction
        · rintro ⟨zeros, hword, hfinal⟩
          cases zeros with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.cons.injEq,
              true_and] at hword
            simp [runState, DyadicWidthState.transition, hgood] at hfinal
          | succ zeros => simp [List.replicate_succ] at hword

@[simp] theorem runState_zeros (offset zeros : Nat) :
    runState offset
      (.scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0))
      (List.replicate zeros false) =
      .scan (DyadicWidthState.capped offset zeros)
        (DyadicWidthState.residue zeros) := by
  induction zeros with
  | zero => rfl
  | succ zeros ih =>
    rw [show List.replicate (zeros + 1) false =
      List.replicate zeros false ++ [false] by
        simpa using List.replicate_add zeros 1 false]
    simp only [runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change DyadicWidthState.transition offset
      (runState offset
        (.scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0))
        (List.replicate zeros false)) false = _
    rw [ih, DyadicWidthState.transition_scan_false]

@[simp] theorem dfa_runFrom_eq_runState (offset : Nat)
    (state : DyadicWidthState offset) (word : List Bool) :
    (dyadicWidthDFA offset).runFrom state word = runState offset state word := rfl

@[simp] theorem dfa_accept_eq_true_iff (offset : Nat)
    (state : DyadicWidthState offset) :
    (dyadicWidthDFA offset).accept state = true ↔ state = .accept := by
  cases state <;> simp [dyadicWidthDFA]

/-- Complete raw-language characterization. -/
theorem dyadicWidthDFA_recognizes_iff (offset : Nat) (word : List Bool) :
    (dyadicWidthDFA offset).recognizes word = true ↔
      ∃ k, word = List.replicate (offset + k * 3) false ++ [true] := by
  unfold BoolDFA.recognizes
  change (match runState offset
    (.scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0)) word with
      | .accept => true | _ => false) = true ↔ _
  rw [show (match runState offset
    (.scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0)) word with
      | .accept => true | _ => false) = true ↔
      runState offset
        (.scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0)) word =
          .accept by
    generalize runState offset
      (.scan (DyadicWidthState.capped offset 0) (DyadicWidthState.residue 0)) word = state
    cases state <;> simp]
  rw [runState_scan_eq_accept_iff]
  constructor
  · rintro ⟨zeros, hword, hfinal⟩
    rw [runState_zeros] at hfinal
    have hcond :
        (DyadicWidthState.capped offset zeros).val = offset ∧
        (DyadicWidthState.residue zeros).val = offset % 3 := by
      by_contra hn
      simp [DyadicWidthState.transition, hn] at hfinal
    have hoff : offset ≤ zeros := by
      simpa [DyadicWidthState.capped] using hcond.1
    have hmod : zeros % 3 = offset % 3 := by
      simpa [DyadicWidthState.residue] using hcond.2
    have hzd : zeros % 3 + 3 * (zeros / 3) = zeros := Nat.mod_add_div zeros 3
    have hod : offset % 3 + 3 * (offset / 3) = offset := Nat.mod_add_div offset 3
    have hq : offset / 3 ≤ zeros / 3 := Nat.div_le_div_right hoff
    refine ⟨zeros / 3 - offset / 3, ?_⟩
    have hk : zeros = offset + (zeros / 3 - offset / 3) * 3 := by omega
    exact hk ▸ hword
  · rintro ⟨k, rfl⟩
    refine ⟨offset + k * 3, rfl, ?_⟩
    rw [runState_zeros]
    simp [DyadicWidthState.transition, DyadicWidthState.capped,
      DyadicWidthState.residue, Nat.add_mod]

/-- Canonical little-endian encoding of a power of two. -/
theorem encodeNat_pow_two (exponent : Nat) :
    Computability.encodeNat (2 ^ exponent) =
      List.replicate exponent false ++ [true] := by
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    rw [pow_succ]
    change Computability.encodeNum (((2 ^ exponent * 2 : Nat) : Num)) = _
    have hnum : ((2 ^ exponent * 2 : Nat) : Num) =
        (((2 ^ exponent : Nat) : Num).bit0) := by
      apply Num.toNat_injective
      rw [Num.to_of_nat, Num.cast_bit0, Num.to_of_nat]
      ring
    rw [hnum]
    cases h : ((2 ^ exponent : Nat) : Num) with
    | zero =>
      have hz : 2 ^ exponent = 0 := by
        apply Num.of_nat_inj.mp
        exact h
      exact (pow_ne_zero exponent (by omega) hz).elim
    | pos p =>
      simp only [Num.bit0, Computability.encodeNum, Computability.encodePosNum]
      have hp : Computability.encodePosNum p = Computability.encodeNat (2^exponent) := by
        change Computability.encodeNum (.pos p) = _
        rw [← h]
        rfl
      rw [hp, ih, List.replicate_succ]
      simp

/-- On canonical natural-number encodings, the DFA recognizes exactly the
normalized width image. -/
def dyadicWidthAnswer (σ : Vocabulary) (n N : Nat) : Bool :=
  (dyadicWidthDFA (widthOffset σ n)).recognizes (Computability.encodeNat N)

theorem dyadicWidthAnswer_eq_true_iff (σ : Vocabulary) (n N : Nat) :
    dyadicWidthAnswer σ n N = true ↔ ∃ k, N = Layout.width σ n k := by
  rw [dyadicWidthAnswer, dyadicWidthDFA_recognizes_iff]
  constructor
  · rintro ⟨k, hencode⟩
    refine ⟨k, ?_⟩
    rw [width_eq_pow]
    have hdecode := congrArg Computability.decodeNat hencode
    rw [Computability.decode_encodeNat,
      ← encodeNat_pow_two (widthOffset σ n + k * 3),
      Computability.decode_encodeNat] at hdecode
    exact hdecode
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [width_eq_pow, encodeNat_pow_two]

/-- An actual finite TM2 computes the width test on canonical natural-number
encodings in time linear in their binary length. Its Boolean answer is
identified with width-image membership by `dyadicWidthAnswer_eq_true_iff`. -/
theorem dyadicWidth_computableInLinearQueryTime (σ : Vocabulary) (n : Nat) :
    ComputableInLinearQueryTime Computability.encodeNat
      (dyadicWidthAnswer σ n) := by
  exact (dyadicWidthDFA (widthOffset σ n)).computableInLinearQueryTimeOfCorrect
    Computability.encodeNat _ (fun _ => rfl)

end RV.Extensions.UniformTC0.Model.Timed
