module
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0

@[expose] public section
namespace RV.Extensions.UniformTC0.Model.RandomAccess.QueryEncodingTotalization
open RV.Extensions.UniformTC0.Model
open Computability

/-- The label range used by the standard clock dominates the data length,
the gate range, input indices and every well-formed threshold cutoff. -/
def labelBound (coefficient exponent n : Nat) : Nat :=
  (coefficient+1)*(n+1)^(exponent+1)

private theorem input_le_labelBound (coefficient exponent n : Nat) :
    n ≤ labelBound coefficient exponent n := by
  unfold labelBound
  have hp : n+1 ≤ (n+1)^(exponent+1) := by
    rw [pow_succ]
    have hpow : 1 ≤ (n+1)^exponent := Nat.one_le_pow exponent (n+1) (by omega)
    nlinarith
  nlinarith

private theorem gateCount_succ_le_labelBound
    (coefficient exponent n gates : Nat) (hc : 0 < coefficient)
    (h : gates ≤ coefficient*(n+1)^exponent) :
    gates+1 ≤ labelBound coefficient exponent n := by
  unfold labelBound
  have hpow : 1 ≤ (n+1)^exponent := Nat.one_le_pow exponent (n+1) (by omega)
  rw [pow_succ]
  nlinarith


private theorem gate_lt_labelBound
    (coefficient exponent n gates gate : Nat) (hc : 0 < coefficient)
    (hs : gates ≤ coefficient*(n+1)^exponent) (hg : gate < gates) :
    gate ≤ labelBound coefficient exponent n :=
  (Nat.le_of_lt hg).trans ((Nat.le_succ gates).trans
    (gateCount_succ_le_labelBound coefficient exponent n gates hc hs))

/-- Every true direct-connection query is inside the polynomial label range
used by `InStandardDLogTimeUniformTC0`. Thus the bounded-label clock omits only
queries whose correct answer is already false. -/
theorem polynomiallyBounded_of_localAnswer_true
    (family : (n : Nat) → IndexedCircuit n)
    (exponent coefficient : Nat) (hc : 0 < coefficient)
    (hw : ∀ n, (family n).WellFormed)
    (hs : ∀ n, (family n).gateCount ≤ coefficient*(n+1)^exponent)
    (q : LocalQuery) (hq : localAnswer family q = true) :
    q.PolynomiallyBounded (coefficient+1) (exponent+1) := by
  cases q with
  | gateExists n gate =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField,le_max_iff]
      have hn := input_le_labelBound coefficient exponent n
      have hg := gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hq
      exact max_le hn hg
  | isOutput n gate =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      rcases hq with ⟨hg,_⟩
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField]
      apply max_le (input_le_labelBound coefficient exponent n)
      exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hg
  | isInput n gate input =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      rcases hq with ⟨hg,hi,_⟩
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField]
      apply max_le (input_le_labelBound coefficient exponent n)
      apply max_le
      · exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hg
      · exact hi.le.trans (input_le_labelBound coefficient exponent n)
  | isConst n gate value =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      rcases hq with ⟨hg,_⟩
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField]
      apply max_le (input_le_labelBound coefficient exponent n)
      exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hg
  | isNeg n gate =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      rcases hq with ⟨hg,_⟩
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField]
      apply max_le (input_le_labelBound coefficient exponent n)
      exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hg
  | isThreshold n gate cutoff =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      rcases hq with ⟨hg,hkind⟩
      have hcut := (hw n).2.2.2 ⟨gate,hg⟩ cutoff hkind
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField]
      apply max_le (input_le_labelBound coefficient exponent n)
      apply max_le
      · exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hg
      · exact hcut.trans (gateCount_succ_le_labelBound coefficient exponent n
          (family n).gateCount hc (hs n))
  | edge n parent child =>
      simp only [localAnswer,decide_eq_true_eq] at hq
      rcases hq with ⟨hp,hc',_⟩
      simp only [LocalQuery.PolynomiallyBounded,LocalQuery.maxField]
      apply max_le (input_le_labelBound coefficient exponent n)
      apply max_le
      · exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hp
      · exact gate_lt_labelBound coefficient exponent n (family n).gateCount _ hc (hs n) hc'

/-- Outside the standard polynomial tuple domain the total direct-connection
relation is identically false. -/
theorem localAnswer_false_of_not_polynomiallyBounded
    (family : (n : Nat) → IndexedCircuit n)
    (exponent coefficient : Nat) (hc : 0 < coefficient)
    (hw : ∀ n, (family n).WellFormed)
    (hs : ∀ n, (family n).gateCount ≤ coefficient*(n+1)^exponent)
    (q : LocalQuery)
    (hq : ¬q.PolynomiallyBounded (coefficient+1) (exponent+1)) :
    localAnswer family q = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  exact hq (polynomiallyBounded_of_localAnswer_true family exponent coefficient hc hw hs q ht)

/-- Total word semantics: malformed words are rejected, while canonical query
words retain the typed direct-connection answer. A sequential parser can use
this as its exact specification; the standard DCL convention itself quantifies
over typed tuples and therefore needs only the canonical equation below. -/
def totalWordAnswer (decode : List Bool → Option LocalQuery)
    (family : (n : Nat) → IndexedCircuit n) (word : List Bool) : Bool :=
  ((decode word).map (localAnswer family)).getD false

theorem totalWordAnswer_encode
    (decode : List Bool → Option LocalQuery)
    (hdecode : ∀ q, decode q.encode = some q)
    (family : (n : Nat) → IndexedCircuit n) (q : LocalQuery) :
    totalWordAnswer decode family q.encode = localAnswer family q := by
  simp [totalWordAnswer,hdecode]

end RV.Extensions.UniformTC0.Model.RandomAccess.QueryEncodingTotalization
