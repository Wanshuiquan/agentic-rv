module

public import Extensions.TC0Investigation.BoundaryVerification.Construction.CounterCompleteness

@[expose] public section

/-!
# Exact run-fold semantics for the sequential boundary decoder

This module compresses a Boolean string given by its runs of ones ending in
zero and its final run of ones.  It identifies the signed counter scan with
the ordered recurrence `u <- |u - 2 * (r + 1)|`, including the sticky
canonical-payload rejection condition.  The recurrence remains an ordered
linear-length fold; no constant-depth implementation is asserted here.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Construction

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification
open RV.Extensions.TC0Investigation.BoundaryVerification.Sequential

/-- Encode runs `1^r 0`, followed by a final run `1^tail`. -/
def runEncoding (runs : List Nat) (tail : Nat) : List Bool :=
  runs.flatMap (fun r => List.replicate r true ++ [false]) ++
    List.replicate tail true

/-- Debt after processing all zero-terminated runs, in their given order. -/
def debtFold (t : Int) (runs : List Nat) : Int :=
  runs.foldl (fun debt r => nextDebt debt r) t

/-- None of the terminating zeros is read at debt `r + 1`. -/
def DebtNoBad : Int → List Nat → Prop
  | _, [] => True
  | t, r :: runs =>
      t ≠ (r : Int) + 1 ∧ DebtNoBad (nextDebt t r) runs

/-- Positive even weight associated with a zero-terminated run. -/
def runWeight (r : Nat) : Int :=
  2 * ((r : Int) + 1)

/-- One step of the ordered odd absolute-value recurrence. -/
def oddAbsStep (u : Int) (r : Nat) : Int :=
  |u - runWeight r|

/-- Ordered iteration of the odd absolute-value recurrence. -/
def oddAbsFold (u : Int) (runs : List Nat) : Int :=
  runs.foldl oddAbsStep u

/-- The run-fold version of the sticky bad-zero condition. -/
def OddNoBad : Int → List Nat → Prop
  | _, [] => True
  | u, r :: runs =>
      u ≠ runWeight r + 1 ∧ OddNoBad (oddAbsStep u r) runs

/-- Every Boolean string has a run encoding.  This is a semantic
decomposition; it does not supply a constant-depth run-extraction circuit. -/
theorem exists_runEncoding (bits : List Bool) :
    ∃ runs tail, bits = runEncoding runs tail := by
  induction bits with
  | nil =>
      exact ⟨[], 0, by simp [runEncoding]⟩
  | cons bit bits ih =>
      obtain ⟨runs, tail, rfl⟩ := ih
      cases bit with
      | false =>
          exact ⟨0 :: runs, tail, by simp [runEncoding]⟩
      | true =>
          cases runs with
          | nil =>
              exact ⟨[], tail + 1, by simp [runEncoding, List.replicate_succ]⟩
          | cons r runs =>
              exact ⟨(r + 1) :: runs, tail,
                by simp [runEncoding, List.replicate_succ]⟩


private theorem runEncoding_cons (r : Nat) (rs : List Nat) (tail : Nat) :
    runEncoding (r :: rs) tail =
      (List.replicate r true ++ [false]) ++ runEncoding rs tail := by
  simp [runEncoding, List.flatMap_cons, List.append_assoc]

private theorem replicate_true_noBad_construction (s : Int) (k : Nat) :
    CounterNoBad s (List.replicate k true) := by
  induction k generalizing s with
  | zero => simp [CounterNoBad]
  | succ k ih =>
      simp [List.replicate_succ, CounterNoBad, badCounterStep,
        counterStep, ih]

private theorem counterNoBad_runBlock_iff (t : Int) (r : Nat) :
    CounterNoBad (-t) (List.replicate r true ++ [false]) ↔
      t ≠ (r : Int) + 1 := by
  have hrep : CounterNoBad (-t) (List.replicate r true) ↔ True :=
    ⟨fun _ => trivial, fun _ => replicate_true_noBad_construction (-t) r⟩
  rw [counterNoBad_append, hrep]
  simp only [CounterNoBad, true_and, and_true]
  rw [badCounterStep_run_iff]

private theorem runEncoding_foldl (t : Int) (runs : List Nat) (tail : Nat) :
    (runEncoding runs tail).foldl counterStep (-t) =
      -(debtFold t runs) + tail := by
  induction runs generalizing t with
  | nil =>
      simp [runEncoding, debtFold, counterStep_ones]
  | cons r rs ih =>
      rw [runEncoding_cons, List.foldl_append, counterStep_run, ih]
      rfl

private theorem counterNoBad_runEncoding_iff (t : Int) (runs : List Nat)
    (tail : Nat) :
    CounterNoBad (-t) (runEncoding runs tail) ↔ DebtNoBad t runs := by
  induction runs generalizing t with
  | nil =>
      constructor
      · intro _
        simp [DebtNoBad]
      · intro _
        simpa [runEncoding] using
          (replicate_true_noBad_construction (-t) tail)
  | cons r rs ih =>
      rw [runEncoding_cons, counterNoBad_append, counterNoBad_runBlock_iff,
        counterStep_run, ih]
      rfl

theorem runEncoding_counter (t : Int) (runs : List Nat) (tail : Nat) :
    (runEncoding runs tail).foldl counterStep (-t) =
      -(debtFold t runs) + tail :=
  runEncoding_foldl t runs tail

theorem runEncoding_noBad_iff (t : Int) (runs : List Nat) (tail : Nat) :
    CounterNoBad (-t) (runEncoding runs tail) ↔ DebtNoBad t runs :=
  counterNoBad_runEncoding_iff t runs tail

theorem oddAbsFold_eq_debtFold (t : Int) (runs : List Nat) :
    oddAbsFold (2 * t + 1) runs = 2 * debtFold t runs + 1 := by
  have hstep (t : Int) (r : Nat) :
      oddAbsStep (2 * t + 1) r = 2 * nextDebt t r + 1 := by
    rw [oddAbsStep, runWeight]
    exact (nextDebt_absolute t (r : Int)).symm
  induction runs generalizing t with
  | nil => simp [oddAbsFold, debtFold]
  | cons r rs ih =>
      change oddAbsFold (oddAbsStep (2 * t + 1) r) rs =
        2 * debtFold (nextDebt t r) rs + 1
      rw [hstep t r]
      exact ih (nextDebt t r)

theorem debtNoBad_iff_oddNoBad (t : Int) (runs : List Nat) :
    DebtNoBad t runs ↔ OddNoBad (2 * t + 1) runs := by
  have hstep (t : Int) (r : Nat) :
      oddAbsStep (2 * t + 1) r = 2 * nextDebt t r + 1 := by
    rw [oddAbsStep, runWeight]
    exact (nextDebt_absolute t (r : Int)).symm
  have hiff (t : Int) (r : Nat) :
      (t ≠ (r : Int) + 1) ↔ (2 * t + 1 ≠ runWeight r + 1) := by
    rw [runWeight]
    constructor
    · intro h hc
      apply h
      omega
    · intro h hc
      apply h
      omega
  induction runs generalizing t with
  | nil => simp [DebtNoBad, OddNoBad]
  | cons r rs ih =>
      change (t ≠ (r : Int) + 1 ∧ DebtNoBad (nextDebt t r) rs) ↔
        (2 * t + 1 ≠ runWeight r + 1 ∧
          OddNoBad (oddAbsStep (2 * t + 1) r) rs)
      rw [hiff t r]
      rw [hstep t r]
      exact and_congr Iff.rfl (ih (nextDebt t r))

theorem runEncoding_length (runs : List Nat) (tail : Nat) :
    (runEncoding runs tail).length = runs.sum + runs.length + tail := by
  have hflat : ∀ runs : List Nat,
      (runs.flatMap (fun r => List.replicate r true ++ [false])).length =
        runs.sum + runs.length := by
    intro runs
    induction runs with
    | nil => simp
    | cons r rs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil, List.sum_cons] at ⊢
        rw [ih]
        omega
  unfold runEncoding
  rw [List.length_append, hflat runs, List.length_replicate]

theorem runWeight_sum (runs : List Nat) :
    (runs.map runWeight).sum = 2 * ((runs.sum : Int) + runs.length) := by
  induction runs with
  | nil => simp
  | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, runWeight] at ⊢
      rw [ih]
      push_cast
      ring

theorem runWeight_budget (runs : List Nat) (tail : Nat) :
    (runs.map runWeight).sum ≤ 2 * ((runEncoding runs tail).length : Int) := by
  rw [runWeight_sum runs, runEncoding_length runs tail]
  push_cast
  have htail : (0 : Int) ≤ (tail : Int) := by
    exact_mod_cast Nat.zero_le tail
  omega

/-- Exact whole-string semantics of the run fold. -/
theorem runEncoding_accepts_iff_runFold (runs : List Nat) (tail : Nat) :
    ((runEncoding runs tail).foldl counterStep 0 = 0 ∧
      CounterNoBad 0 (runEncoding runs tail)) ↔
    (oddAbsFold 1 runs = 2 * (tail : Int) + 1 ∧ OddNoBad 1 runs) := by
  have hscan :
      (runEncoding runs tail).foldl counterStep 0 =
        -(debtFold 0 runs) + tail := by
    simpa using runEncoding_counter 0 runs tail
  have hgood :
      CounterNoBad 0 (runEncoding runs tail) ↔ DebtNoBad 0 runs := by
    simpa using runEncoding_noBad_iff 0 runs tail
  have hfold :
      oddAbsFold 1 runs = 2 * debtFold 0 runs + 1 := by
    simpa using oddAbsFold_eq_debtFold 0 runs
  have hbad : DebtNoBad 0 runs ↔ OddNoBad 1 runs := by
    simpa using debtNoBad_iff_oddNoBad 0 runs
  rw [hscan, hgood, hfold, hbad]
  constructor
  · rintro ⟨hstate, hnoBad⟩
    exact ⟨by omega, hnoBad⟩
  · rintro ⟨hstate, hnoBad⟩
    exact ⟨by omega, hnoBad⟩

/-- The ordered run fold recognizes exactly concatenations of canonical
natural encodings. -/
theorem runEncoding_fields_iff_runFold (runs : List Nat) (tail : Nat) :
    (∃ xs : List Nat, runEncoding runs tail = xs.flatMap encodeNat) ↔
      (oddAbsFold 1 runs = 2 * (tail : Int) + 1 ∧ OddNoBad 1 runs) := by
  rw [← counter_accepts_iff]
  exact runEncoding_accepts_iff_runFold runs tail

/-- Run-fold semantics for an arbitrary Boolean string, with a constructive
semantic run decomposition. -/
theorem counter_accepts_iff_exists_runFold (bits : List Bool) :
    (bits.foldl counterStep 0 = 0 ∧ CounterNoBad 0 bits) ↔
      ∃ runs tail, bits = runEncoding runs tail ∧
        oddAbsFold 1 runs = 2 * (tail : Int) + 1 ∧ OddNoBad 1 runs := by
  constructor
  · intro haccept
    obtain ⟨runs, tail, hbits⟩ := exists_runEncoding bits
    refine ⟨runs, tail, hbits, ?_⟩
    rw [hbits] at haccept
    exact (runEncoding_accepts_iff_runFold runs tail).mp haccept
  · rintro ⟨runs, tail, rfl, hfold⟩
    exact (runEncoding_accepts_iff_runFold runs tail).mpr hfold

/-- Exact global run-fold characterization of every candidate boundary.
Run extraction and evaluation of the ordered fold remain separate circuit
obligations. -/
theorem natStreamBoundary_iff_exists_runFold (bits : List Bool) (q : Nat) :
    NatStreamBoundary bits q ↔
      q ≤ bits.length ∧
        ∃ runs tail, bits.take q = runEncoding runs tail ∧
          oddAbsFold 1 runs = 2 * (tail : Int) + 1 ∧ OddNoBad 1 runs := by
  rw [natStreamBoundary_iff_counter]
  exact and_congr Iff.rfl
    (counter_accepts_iff_exists_runFold (bits.take q))

end RV.Extensions.TC0Investigation.BoundaryVerification.Construction
