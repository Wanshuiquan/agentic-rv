module

public import Extensions.UniformTC0.Model.BinaryDirectConnection
public import Mathlib.Data.Num.Lemmas

@[expose] public section

namespace RV.Extensions.UniformTC0.Model

open Computability

@[simp] theorem encodePosNum_length (p : PosNum) :
    (encodePosNum p).length = p.natSize := by
  induction p <;> simp_all [encodePosNum, PosNum.natSize]

@[simp] theorem encodeNum_length (p : Num) :
    (encodeNum p).length = p.natSize := by
  cases p <;> simp [encodeNum, Num.natSize]

@[simp] theorem encodeNat_length (n : Nat) :
    (Computability.encodeNat n).length = n.size := by
  unfold Computability.encodeNat
  rw [encodeNum_length, Num.natSize_to_nat]
  congr 1
  exact Num.to_of_nat n

/-- Polynomially bounded integers have logarithmically bounded binary width. -/
theorem size_le_of_polynomial_bound (m n c k : Nat)
    (h : m ≤ c * (n+1)^k) :
    m.size ≤ (c+1).size + k * (n+1).size := by
  apply Nat.size_le.mpr
  have hc : c < 2^(c+1).size := lt_trans (Nat.lt_succ_self c) (Nat.lt_size_self (c+1))
  have hn : n+1 ≤ 2^(n+1).size := (Nat.lt_size_self (n+1)).le
  have hp : 0 < (n+1)^k := by positivity
  calc
    m ≤ c * (n+1)^k := h
    _ < (2^(c+1).size) * (n+1)^k := Nat.mul_lt_mul_of_pos_right hc hp
    _ ≤ (2^(c+1).size) * (2^(n+1).size)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn k)
    _ = 2^((c+1).size + k*(n+1).size) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm (n+1).size k]

namespace LocalQuery

/-- Data length mentioned by a local query. -/
def inputLength : LocalQuery → Nat
  | .gateExists n _ | .isOutput n _ | .isInput n _ _ | .isConst n _ _
    | .isNeg n _ | .isThreshold n _ _ | .edge n _ _ => n

/-- The largest numeric field, including the data length itself. -/
def maxField : LocalQuery → Nat
  | .gateExists n g | .isOutput n g | .isConst n g _ | .isNeg n g => max n g
  | .isInput n g p | .isThreshold n g p | .edge n g p => max n (max g p)

/-- Uniformity only needs logarithmic-size labels for polynomial-size circuits.
This predicate specifies that range explicitly without changing local answers
on queries outside it. -/
def PolynomiallyBounded (q : LocalQuery) (c k : Nat) : Prop :=
  q.maxField ≤ c * (q.inputLength + 1)^k

theorem maxFieldWidth_le_size (q : LocalQuery) :
    q.maxFieldWidth ≤ q.maxField.size := by
  cases q <;> simp only [maxFieldWidth, maxField, encodeNat_length]
  all_goals apply max_le
  all_goals first
    | exact Nat.size_le_size (le_max_left _ _)
    | exact Nat.size_le_size (le_max_right _ _)
    | (apply max_le
       · exact Nat.size_le_size (le_trans (le_max_left _ _) (le_max_right _ _))
       · exact Nat.size_le_size (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- The explicit binary query encoding has logarithmic length whenever all
its numeric fields are bounded by a fixed polynomial in data length. -/
theorem encode_length_le_logarithmic (q : LocalQuery) (c k : Nat)
    (h : q.PolynomiallyBounded c k) :
    q.encode.length ≤ (7 + 6*((c+1).size+k)) * ((q.inputLength+1).size+1) := by
  have hw := (maxFieldWidth_le_size q).trans
    (size_le_of_polynomial_bound q.maxField q.inputLength c k h)
  have he := encode_length_le q
  nlinarith

end LocalQuery

/-- A real linear-query-time machine already has a logarithmic data-length
time bound on the polynomial-size labels used to describe a circuit family.
This proves the quantitative part, not a machine-model simulation theorem. -/
theorem linear_query_time_logarithmic
    (f : LocalQuery → Bool)
    (machine : Turing.TM2ComputableInTime LocalQuery.encode Computability.encodeBool f)
    (a : Nat) (ha : 0 < a)
    (htime : ∀ length, machine.time length ≤ a*(length+1))
    (c k : Nat) :
    ∃ K : Nat, 0 < K ∧ ∀ q : LocalQuery, q.PolynomiallyBounded c k →
      machine.time q.encode.length ≤ K*((q.inputLength+1).size+1) := by
  let B := 7 + 6*((c+1).size+k)
  refine ⟨a*(B+1), by positivity, ?_⟩
  intro q hq
  have hb := LocalQuery.encode_length_le_logarithmic q c k hq
  have ht := htime q.encode.length
  change q.encode.length ≤ B*((q.inputLength+1).size+1) at hb
  calc
    machine.time q.encode.length ≤ a*(q.encode.length+1) := ht
    _ ≤ a*((B+1)*((q.inputLength+1).size+1)) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ = a*(B+1)*((q.inputLength+1).size+1) := by ring

end RV.Extensions.UniformTC0.Model
