module

public import Extensions.UniformTC0.Model.RandomAccess.StandardModel

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess

open RV.Extensions.UniformTC0.Model

/-- A concrete low-level random-access machine reaches a control state carrying
`answer` within the stated transition bound. -/
def DecidesInTime (M : Standard.Machine) (word : List Bool)
    (answer : Bool) (bound : Nat) : Prop :=
  ∃ target : Standard.Config M,
    Nonempty (EvalsToInTime (M.step word) (M.init word) (some target) bound) ∧
      M.result target = some answer

theorem DecidesInTime.mono {M : Standard.Machine} {word : List Bool}
    {answer : Bool} {a b : Nat} (h : DecidesInTime M word answer a) (hab : a ≤ b) :
    DecidesInTime M word answer b := by
  rcases h with ⟨target, ⟨run⟩, result⟩
  exact ⟨target, ⟨{ run with steps_le_m := run.steps_le_m.trans hab }⟩, result⟩

/-- Random-access DLOGTIME for the typed canonical direct-connection
presentation used in this development.  The machine obligation is on words of
the form `LocalQuery.encode q`, with `q` in the polynomial label range induced
by a polynomial-size family.  This definition makes no claim about arbitrary
malformed bit strings or alternative tuple encodings.  Its clock is linear in
the binary width of the data length, hence logarithmic in that length. -/
def DLogTimeDirectConnection (function : LocalQuery → Bool) (c k : Nat) : Prop :=
  ∃ M : Standard.Machine, ∃ coefficient : Nat, 0 < coefficient ∧
    ∀ q : LocalQuery, q.PolynomiallyBounded c k →
      DecidesInTime M q.encode (function q)
        (coefficient * ((q.inputLength + 1).size + 1))

/-- A low-level realization contract against the standard machine above.
`Bridge.lean` constructs this contract for the concrete finite Boolean-alphabet
witnesses used by the local-query generators. -/
structure StandardRealization (function : LocalQuery → Bool)
    (W : TM2ComputableInTime LocalQuery.encode Computability.encodeBool function) where
  machine : Standard.Machine
  slowdown : Nat
  slowdown_pos : 0 < slowdown
  run : ∀ q : LocalQuery,
    DecidesInTime machine q.encode (function q)
      (slowdown * (W.time q.encode.length + q.encode.length + 1))

/-- A standard realization and the binary query-width estimate give the
standard DLOGTIME clock on polynomially bounded direct-connection labels. -/
theorem standardRealization_to_dlogtime
    (function : LocalQuery → Bool)
    (W : TM2ComputableInTime LocalQuery.encode Computability.encodeBool function)
    (a : Nat) (ha : 0 < a)
    (htime : ∀ length, W.time length ≤ a * (length + 1))
    (c k : Nat) (R : StandardRealization function W) :
    DLogTimeDirectConnection function c k := by
  let B := 7 + 6 * ((c + 1).size + k)
  let K := R.slowdown * (a + 1) * (B + 1)
  refine ⟨R.machine, K, ?_, ?_⟩
  · dsimp [K]
    exact Nat.mul_pos (Nat.mul_pos R.slowdown_pos (Nat.succ_pos a))
      (Nat.succ_pos B)
  intro q hq
  apply (R.run q).mono
  have hlen := LocalQuery.encode_length_le_logarithmic q c k hq
  have ht := htime q.encode.length
  change q.encode.length ≤ B * ((q.inputLength + 1).size + 1) at hlen
  dsimp [K]
  calc
    R.slowdown * (W.time q.encode.length + q.encode.length + 1)
        ≤ R.slowdown * ((a + 1) * (q.encode.length + 1)) := by
          apply Nat.mul_le_mul_left
          calc
            W.time q.encode.length + q.encode.length + 1
                = W.time q.encode.length + (q.encode.length + 1) := by omega
            _ ≤ a * (q.encode.length + 1) + (q.encode.length + 1) :=
              Nat.add_le_add_right ht _
            _ = (a + 1) * (q.encode.length + 1) := by ring
    _ ≤ R.slowdown * ((a + 1) * ((B + 1) *
          ((q.inputLength + 1).size + 1))) := by
          have hw : q.encode.length + 1 ≤ (B + 1) *
              ((q.inputLength + 1).size + 1) := by nlinarith
          exact Nat.mul_le_mul_left R.slowdown
            (Nat.mul_le_mul_left (a + 1) hw)
    _ = R.slowdown * (a + 1) * (B + 1) *
          ((q.inputLength + 1).size + 1) := by ring

/-- Standard random-access version of binary direct-connection uniformity. -/
def IsStandardDLogTimeUniform (family : (n : Nat) → IndexedCircuit n)
    (c k : Nat) : Prop :=
  DLogTimeDirectConnection (localAnswer family) c k

end RV.Extensions.UniformTC0.Model.RandomAccess
