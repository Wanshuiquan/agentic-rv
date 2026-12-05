module

public import Extensions.TC0Investigation.DirectParsing.LocalEdgeCircuit

@[expose] public section

/-!
# Parallel shape checking for one typed rational field

This module handles the finite-field base case of the original typed grammar.
For every pair of candidate payload widths, it checks both canonical natural
fields, positivity of the denominator, the exact endpoint, and canonical sign
of zero.  All width pairs are tried in parallel.

The predicate is deliberately pointwise.  Identifying `CanonicalNatShape`
with an actual `encodeNat` slice is a separate bridge; the complete input also
has unbounded timestamp and row counts and therefore cannot be obtained by
iterating this circuit sequentially.
-/
namespace RV.Extensions.TC0Investigation.TypedResearch20261126.Upper

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.TC0Investigation.DirectParsing

/-- The exact pointwise shape conditions for a rational beginning at `p` and
ending at `q`, for statically selected numerator and denominator payload
widths. -/
def CanonicalBinaryRatCandidate {N : Nat} (x : Fin N → Bool)
    (p q k l : Nat) : Prop :=
  0 < l ∧
    q = p + 2 * k + 2 * l + 3 ∧
    (k = 0 → bitAt x p = false) ∧
    CanonicalNatShape x (p + 1) k ∧
    CanonicalNatShape x (p + 2 * k + 2) l

/-- A typed rational edge tries every feasible pair of payload widths. -/
def CanonicalBinaryRatEdge {N : Nat} (x : Fin N → Bool)
    (p q : Nat) : Prop :=
  ∃ k : Fin (N + 1), ∃ l : Fin (N + 1),
    CanonicalBinaryRatCandidate x p q k l

/-- Constant-depth checker for one statically selected pair of payload widths. -/
def binaryRatCandidateCircuit (N p q k l : Nat) : ThresholdCircuit N :=
  and2 (.const (decide (0 < l ∧ q = p + 2 * k + 2 * l + 3))) <|
    and2 (if k = 0 then .neg (inputAt N p) else .const true) <|
      and2 (natFieldCircuit N (p + 1) k)
        (natFieldCircuit N (p + 2 * k + 2) l)

@[simp] theorem eval_binaryRatCandidateCircuit {N p q k l : Nat}
    (x : Fin N → Bool) :
    (binaryRatCandidateCircuit N p q k l).eval x = true ↔
      CanonicalBinaryRatCandidate x p q k l := by
  simp only [binaryRatCandidateCircuit, eval_and2, ThresholdCircuit.eval,
    decide_eq_true_eq, eval_natFieldCircuit]
  by_cases hk : k = 0
  · simp [hk, CanonicalBinaryRatCandidate, eval_inputAt, ThresholdCircuit.eval]; tauto
  · simp [hk, CanonicalBinaryRatCandidate, ThresholdCircuit.eval]; tauto

/-- All payload-width pairs are considered by two unbounded OR gates. -/
def binaryRatEdgeCircuit (N p q : Nat) : ThresholdCircuit N :=
  orMany fun k : Fin (N + 1) =>
    orMany fun l : Fin (N + 1) =>
      binaryRatCandidateCircuit N p q k l

@[simp] theorem eval_binaryRatEdgeCircuit {N p q : Nat} (x : Fin N → Bool) :
    (binaryRatEdgeCircuit N p q).eval x = true ↔
      CanonicalBinaryRatEdge x p q := by
  simp [binaryRatEdgeCircuit, CanonicalBinaryRatEdge]

theorem depth_binaryRatCandidateCircuit_le (N p q k l : Nat) :
    (binaryRatCandidateCircuit N p q k l).depth ≤ 7 := by
  have hm := depth_natFieldCircuit_le N (p + 1) k
  have hd := depth_natFieldCircuit_le N (p + 2 * k + 2) l
  have hfields := depth_and2_le (natFieldCircuit N (p + 1) k)
    (natFieldCircuit N (p + 2 * k + 2) l)
  have hfields' :
      (and2 (natFieldCircuit N (p + 1) k)
        (natFieldCircuit N (p + 2 * k + 2) l)).depth ≤ 5 := by
    exact hfields.trans (by omega)
  let signCircuit : ThresholdCircuit N :=
    if k = 0 then .neg (inputAt N p) else .const true
  have hsign : signCircuit.depth ≤ 1 := by
    unfold signCircuit
    split
    · simp [ThresholdCircuit.depth]
    · simp [ThresholdCircuit.depth]
  have hsignFields := depth_and2_le signCircuit
    (and2 (natFieldCircuit N (p + 1) k)
      (natFieldCircuit N (p + 2 * k + 2) l))
  have hsignFields' :
      (and2 signCircuit
        (and2 (natFieldCircuit N (p + 1) k)
          (natFieldCircuit N (p + 2 * k + 2) l))).depth ≤ 6 := by
    exact hsignFields.trans (by omega)
  have houter := depth_and2_le
    (ThresholdCircuit.const (decide (0 < l ∧ q = p + 2 * k + 2 * l + 3)))
    (and2 signCircuit
      (and2 (natFieldCircuit N (p + 1) k)
        (natFieldCircuit N (p + 2 * k + 2) l)))
  have hconst :
      ((ThresholdCircuit.const
        (decide (0 < l ∧ q = p + 2 * k + 2 * l + 3)) :
          ThresholdCircuit N)).depth = 0 := rfl
  rw [hconst] at houter
  change
    (and2
      (ThresholdCircuit.const (decide (0 < l ∧ q = p + 2 * k + 2 * l + 3)))
      (and2 signCircuit
        (and2 (natFieldCircuit N (p + 1) k)
          (natFieldCircuit N (p + 2 * k + 2) l)))).depth ≤ 7
  exact houter.trans (by omega)

/-- The full one-rational shape checker has a uniform constant depth. -/
theorem depth_binaryRatEdgeCircuit_le (N p q : Nat) :
    (binaryRatEdgeCircuit N p q).depth ≤ 9 := by
  unfold binaryRatEdgeCircuit
  simp only [depth_orMany]
  change 1 + Finset.univ.sup (fun k : Fin (N + 1) =>
    1 + Finset.univ.sup (fun l : Fin (N + 1) =>
      (binaryRatCandidateCircuit N p q k l).depth)) ≤ 1 + 8
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro k hk
  change 1 + Finset.univ.sup (fun l : Fin (N + 1) =>
    (binaryRatCandidateCircuit N p q k l).depth) ≤ 1 + 7
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro l hl
  exact depth_binaryRatCandidateCircuit_le N p q k l

/-- Each fixed-width candidate has linear size. -/
theorem size_binaryRatCandidateCircuit_le (N p q k l : Nat)
    (hk : k ≤ N) (hl : l ≤ N) :
    (binaryRatCandidateCircuit N p q k l).size ≤ 2 * N + 22 := by
  have hm := size_natFieldCircuit_le_input N (p + 1) k hk
  have hd := size_natFieldCircuit_le_input N (p + 2 * k + 2) l hl
  unfold binaryRatCandidateCircuit
  rw [size_and2, size_and2, size_and2]
  simp only [ThresholdCircuit.size]
  split
  · simp only [ThresholdCircuit.size, size_inputAt]
    omega
  · simp only [ThresholdCircuit.size]
    omega

/-- Trying all width pairs still gives polynomial formula size. -/
theorem size_binaryRatEdgeCircuit_le (N p q : Nat) :
    (binaryRatEdgeCircuit N p q).size ≤
      1 + (N + 1) * (1 + (N + 1) * (2 * N + 22)) := by
  unfold binaryRatEdgeCircuit
  simp only [size_orMany]
  apply Nat.add_le_add_left
  calc
    (∑ k : Fin (N + 1),
        (1 + ∑ l : Fin (N + 1),
          (binaryRatCandidateCircuit N p q k l).size)) ≤
        ∑ _k : Fin (N + 1),
          (1 + ∑ _l : Fin (N + 1), (2 * N + 22)) := by
      apply Finset.sum_le_sum
      intro k _hk
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro l _hl
      exact size_binaryRatCandidateCircuit_le N p q k l (by omega) (by omega)
    _ = (N + 1) * (1 + (N + 1) * (2 * N + 22)) := by simp

end RV.Extensions.TC0Investigation.TypedResearch20261126.Upper
