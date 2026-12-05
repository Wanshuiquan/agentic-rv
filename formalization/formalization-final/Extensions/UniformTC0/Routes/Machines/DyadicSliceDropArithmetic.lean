module

public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropSpec

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
open AdditionScanner

/-- The decoder accepts exactly one-hot power-of-two words. -/
theorem exponent?_eq_some_iff (word : List Bool) (k : Nat) :
    exponent? word = some k ↔ word = List.replicate k false ++ [true] := by
  induction word generalizing k with
  | nil => cases k <;> simp [exponent?]
  | cons b bits ih =>
    cases b with
    | true =>
      cases k <;> simp [exponent?, List.replicate_succ]
    | false =>
      cases k with
      | zero => simp [exponent?]
      | succ k =>
        simp only [exponent?, Option.map_eq_some_iff]
        constructor
        · rintro ⟨j, hj, he⟩
          have : j = k := Nat.succ.inj he
          subst j
          have hb := (ih k).mp hj
          simp [List.replicate_succ, hb]
        · intro h
          have hb : bits = List.replicate k false ++ [true] := by
            simpa [List.replicate_succ] using h
          exact ⟨k, (ih k).mpr hb, rfl⟩

@[simp] theorem exponent?_onehot (k : Nat) :
    exponent? (List.replicate k false ++ [true]) = some k :=
  (exponent?_eq_some_iff _ k).mpr rfl

@[simp] theorem value_tail (word : List Bool) : value word.tail = value word / 2 := by
  rw [value_head_tail word]
  cases h : word.head?.getD false <;> simp <;> omega

/-- Removing low bits is division, with no canonical-padding hypothesis. -/
theorem value_drop (k : Nat) (word : List Bool) :
    value (word.drop k) = value word / (2 ^ k) := by
  induction k generalizing word with
  | zero => simp
  | succ k ih =>
    rw [show word.drop (k+1) = word.tail.drop k by
      cases word <;> simp [List.drop_succ_cons]]
    rw [ih, value_tail, Nat.div_div_eq_div_mul, pow_succ]
    rw [Nat.mul_comm]

@[simp] theorem answer_onehot (k : Nat) (x y : List Bool) :
    answer (List.replicate k false ++ [true], x, y) =
      decide (value (x.drop k) = value y) := by
  simp only [answer, exponent?_onehot, value_drop]

@[simp] theorem answer_numeric (k x y : Nat) :
    answer (Computability.encodeNat (2 ^ k), Computability.encodeNat x,
      Computability.encodeNat y) = decide (x / (2 ^ k) = y) := by
  simp only [Model.Timed.encodeNat_pow_two, answer, exponent?_onehot,
    NumericQueries.value_encodeNat]

end RV.Extensions.UniformTC0.Routes.Machines.DyadicSliceDrop
