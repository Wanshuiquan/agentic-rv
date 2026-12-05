module

public import Extensions.Structured.Arithmetic.NaturalExpression
public import Extensions.Route2.ConcreteInput

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

noncomputable section

structure NatRat where
  pos : Nat
  neg : Nat
  den : Nat
  den_pos : 0 < den

namespace NatRat

def value (x : NatRat) : ℝ :=
  ((x.pos : ℝ) - (x.neg : ℝ)) / (x.den : ℝ)

def add (a b : NatRat) : NatRat :=
  ⟨a.pos * b.den + b.pos * a.den,
   a.neg * b.den + b.neg * a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : NatRat) : NatRat :=
  ⟨a.pos * b.pos + a.neg * b.neg,
   a.pos * b.neg + a.neg * b.pos,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def negate (a : NatRat) : NatRat :=
  ⟨a.neg, a.pos, a.den, a.den_pos⟩

private lemma value_mul_den (x : NatRat) :
    value x * (x.den : ℝ) = (x.pos : ℝ) - (x.neg : ℝ) := by
  have hx : (x.den : ℝ) ≠ 0 := by
    have hxpos : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast x.den_pos
    exact ne_of_gt hxpos
  simp only [value]
  field_simp [hx] <;> ring

private lemma value_mul_common_den (x y : NatRat) :
    value x * ((x.den : ℝ) * (y.den : ℝ)) =
      ((x.pos : ℝ) - (x.neg : ℝ)) * (y.den : ℝ) := by
  rw [← mul_assoc, value_mul_den]

private lemma value_mul_common_den_swap (x y : NatRat) :
    value x * ((y.den : ℝ) * (x.den : ℝ)) =
      ((x.pos : ℝ) - (x.neg : ℝ)) * (y.den : ℝ) := by
  rw [mul_comm (y.den : ℝ) (x.den : ℝ)]
  exact value_mul_common_den x y

theorem value_add (a b : NatRat) :
    value (add a b) = value a + value b := by
  have hda : (a.den : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
    exact ne_of_gt hpos
  have hdb : (b.den : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
    exact ne_of_gt hpos
  have hdab : (a.den : ℝ) * (b.den : ℝ) ≠ 0 := mul_ne_zero hda hdb
  simp only [value, add, Nat.cast_add, Nat.cast_mul]
  field_simp [hda, hdb, hdab] <;> ring

theorem value_mul (a b : NatRat) :
    value (mul a b) = value a * value b := by
  have hda : (a.den : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
    exact ne_of_gt hpos
  have hdb : (b.den : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
    exact ne_of_gt hpos
  have hdab : (a.den : ℝ) * (b.den : ℝ) ≠ 0 := mul_ne_zero hda hdb
  simp only [value, mul, Nat.cast_add, Nat.cast_mul]
  field_simp [hda, hdb, hdab] <;> ring

theorem value_negate (a : NatRat) :
    value (negate a) = -(value a) := by
  have hda : (a.den : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
    exact ne_of_gt hpos
  simp only [value, negate, Nat.cast_add, Nat.cast_mul]
  field_simp [hda] <;> ring

theorem value_eq_iff (a b : NatRat) :
    value a = value b ↔
      a.pos * b.den + b.neg * a.den =
        b.pos * a.den + a.neg * b.den := by
  have hda_pos : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hdb_pos : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  constructor
  · intro h
    have hmul :
        value a * ((a.den : ℝ) * (b.den : ℝ)) =
          value b * ((a.den : ℝ) * (b.den : ℝ)) :=
      congrArg (fun t : ℝ => t * ((a.den : ℝ) * (b.den : ℝ))) h
    have hcross :
        ((a.pos : ℝ) - (a.neg : ℝ)) * (b.den : ℝ) =
          ((b.pos : ℝ) - (b.neg : ℝ)) * (a.den : ℝ) := by
      rw [value_mul_common_den a b, value_mul_common_den_swap b a] at hmul
      exact hmul
    have hnat_real :
        ((a.pos * b.den + b.neg * a.den : Nat) : ℝ) =
          ((b.pos * a.den + a.neg * b.den : Nat) : ℝ) := by
      push_cast
      nlinarith [hcross]
    exact Nat.cast_injective hnat_real
  · intro h
    have hnat_real :
        ((a.pos * b.den + b.neg * a.den : Nat) : ℝ) =
          ((b.pos * a.den + a.neg * b.den : Nat) : ℝ) := by
      exact_mod_cast h
    have hcross :
        ((a.pos : ℝ) - (a.neg : ℝ)) * (b.den : ℝ) =
          ((b.pos : ℝ) - (b.neg : ℝ)) * (a.den : ℝ) := by
      push_cast at hnat_real
      nlinarith [hnat_real]
    have hDpos : (0 : ℝ) < (a.den : ℝ) * (b.den : ℝ) :=
      mul_pos hda_pos hdb_pos
    have hmul :
        value a * ((a.den : ℝ) * (b.den : ℝ)) =
          value b * ((a.den : ℝ) * (b.den : ℝ)) := by
      rw [value_mul_common_den a b, value_mul_common_den_swap b a]
      exact hcross
    nlinarith [hmul]

theorem value_lt_iff (a b : NatRat) :
    value a < value b ↔
      a.pos * b.den + b.neg * a.den <
        b.pos * a.den + a.neg * b.den := by
  have hda_pos : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hdb_pos : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  constructor
  · intro h
    have hDpos : (0 : ℝ) < (a.den : ℝ) * (b.den : ℝ) :=
      mul_pos hda_pos hdb_pos
    have hmul :
        value a * ((a.den : ℝ) * (b.den : ℝ)) <
          value b * ((a.den : ℝ) * (b.den : ℝ)) :=
      mul_lt_mul_of_pos_right h hDpos
    have hcross :
        ((a.pos : ℝ) - (a.neg : ℝ)) * (b.den : ℝ) <
          ((b.pos : ℝ) - (b.neg : ℝ)) * (a.den : ℝ) := by
      rw [value_mul_common_den a b, value_mul_common_den_swap b a] at hmul
      exact hmul
    have hnat_real :
        ((a.pos * b.den + b.neg * a.den : Nat) : ℝ) <
          ((b.pos * a.den + a.neg * b.den : Nat) : ℝ) := by
      push_cast
      nlinarith [hcross]
    exact Nat.cast_lt.mp hnat_real
  · intro h
    have hnat_real :
        ((a.pos * b.den + b.neg * a.den : Nat) : ℝ) <
          ((b.pos * a.den + a.neg * b.den : Nat) : ℝ) := by
      exact_mod_cast h
    have hcross :
        ((a.pos : ℝ) - (a.neg : ℝ)) * (b.den : ℝ) <
          ((b.pos : ℝ) - (b.neg : ℝ)) * (a.den : ℝ) := by
      push_cast at hnat_real
      nlinarith [hnat_real]
    have hDpos : (0 : ℝ) < (a.den : ℝ) * (b.den : ℝ) :=
      mul_pos hda_pos hdb_pos
    have hmul :
        value a * ((a.den : ℝ) * (b.den : ℝ)) <
          value b * ((a.den : ℝ) * (b.den : ℝ)) := by
      rw [value_mul_common_den a b, value_mul_common_den_swap b a]
      exact hcross
    nlinarith [hmul]

end NatRat

end

end RV.Extensions.Structured.Arithmetic
