module

public import Extensions.Targets

@[expose] public section

/-!
# Concrete threshold-circuit algebra

Ordinary Boolean gates and structural input substitution for the threshold
formula model used by the complexity target.
-/

namespace RV.Extensions.ThresholdCircuit

variable {n m k : Nat}

/-- An unbounded fan-in OR gate.  At arity zero it evaluates to false. -/
def orMany (child : Fin m → ThresholdCircuit n) : ThresholdCircuit n :=
  .threshold m 1 child

/-- An unbounded fan-in AND gate.  At arity zero it evaluates to true. -/
def andMany (child : Fin m → ThresholdCircuit n) : ThresholdCircuit n :=
  .threshold m m child

private lemma sum_bool_indicator_eq_zero_iff (p : Fin m → Bool) :
    (∑ i, if p i then (1 : Nat) else 0) = 0 ↔ ∀ i, p i = false := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by omega)]
  simp

private lemma one_le_sum_bool_indicator_iff (p : Fin m → Bool) :
    1 ≤ (∑ i, if p i then (1 : Nat) else 0) ↔ ∃ i, p i = true := by
  rw [Nat.one_le_iff_ne_zero]
  constructor
  · intro hne
    by_contra h
    apply hne
    rw [sum_bool_indicator_eq_zero_iff]
    intro i
    cases hi : p i <;> simp_all
  · rintro ⟨i, hi⟩ hzero
    have hfalse := (sum_bool_indicator_eq_zero_iff p).mp hzero i
    rw [hi] at hfalse
    simp at hfalse

@[simp] theorem eval_orMany (x : Fin n → Bool)
    (child : Fin m → ThresholdCircuit n) :
    (orMany child).eval x = true ↔ ∃ i, (child i).eval x = true := by
  change decide (1 ≤ ∑ i, if (child i).eval x then (1 : Nat) else 0) = true ↔ _
  rw [decide_eq_true_eq]
  exact one_le_sum_bool_indicator_iff (fun i => (child i).eval x)

@[simp] theorem eval_andMany (x : Fin n → Bool)
    (child : Fin m → ThresholdCircuit n) :
    (andMany child).eval x = true ↔ ∀ i, (child i).eval x = true := by
  simp only [andMany, eval, decide_eq_true_eq, Finset.sum_boole]
  let s : Finset (Fin m) := Finset.univ
  change (m ≤ (s.filter fun i => (child i).eval x = true).card) ↔ _
  constructor
  · intro h i
    have hs : s.card = m := by simp [s]
    have heq : (s.filter fun i => (child i).eval x = true).card = s.card := by
      apply Nat.le_antisymm (Finset.card_filter_le _ _)
      simpa [hs] using h
    exact (Finset.card_filter_eq_iff (s := s)).mp heq i (by simp [s])
  · intro h
    simp [s, Finset.filter_eq_self.mpr (fun i _ => h i)]

@[simp] theorem size_orMany (child : Fin m → ThresholdCircuit n) :
    (orMany child).size = 1 + ∑ i, (child i).size := rfl

@[simp] theorem depth_orMany (child : Fin m → ThresholdCircuit n) :
    (orMany child).depth = 1 + Finset.univ.sup (fun i => (child i).depth) := rfl

@[simp] theorem size_andMany (child : Fin m → ThresholdCircuit n) :
    (andMany child).size = 1 + ∑ i, (child i).size := rfl

@[simp] theorem depth_andMany (child : Fin m → ThresholdCircuit n) :
    (andMany child).depth = 1 + Finset.univ.sup (fun i => (child i).depth) := rfl

/-- Binary OR as an ordinary two-input threshold gate. -/
def or2 (left right : ThresholdCircuit n) : ThresholdCircuit n :=
  orMany ![left, right]

/-- Binary AND as an ordinary two-input threshold gate. -/
def and2 (left right : ThresholdCircuit n) : ThresholdCircuit n :=
  andMany ![left, right]

@[simp] theorem eval_or2 (x : Fin n → Bool) (left right : ThresholdCircuit n) :
    (or2 left right).eval x = true ↔
      left.eval x = true ∨ right.eval x = true := by
  simp [or2]

@[simp] theorem eval_and2 (x : Fin n → Bool) (left right : ThresholdCircuit n) :
    (and2 left right).eval x = true ↔
      left.eval x = true ∧ right.eval x = true := by
  simp [and2]

@[simp] theorem size_or2 (left right : ThresholdCircuit n) :
    (or2 left right).size = 1 + left.size + right.size := by
  simp [or2, Fin.sum_univ_two, Nat.add_assoc]

@[simp] theorem size_and2 (left right : ThresholdCircuit n) :
    (and2 left right).size = 1 + left.size + right.size := by
  simp [and2, Fin.sum_univ_two, Nat.add_assoc]

theorem depth_or2_le (left right : ThresholdCircuit n) :
    (or2 left right).depth ≤ 1 + max left.depth right.depth := by
  simp [or2, Finset.sup_le_iff]

theorem depth_and2_le (left right : ThresholdCircuit n) :
    (and2 left right).depth ≤ 1 + max left.depth right.depth := by
  simp [and2, Finset.sup_le_iff]

/-- Rename every input wire. -/
def rename (f : Fin n → Fin k) : ThresholdCircuit n → ThresholdCircuit k
  | .input i => .input (f i)
  | .const b => .const b
  | .neg C => .neg (rename f C)
  | .threshold arity cutoff child =>
      .threshold arity cutoff (fun i => rename f (child i))

@[simp] theorem eval_rename (f : Fin n → Fin k) (C : ThresholdCircuit n)
    (x : Fin k → Bool) :
    (rename f C).eval x = C.eval (fun i => x (f i)) := by
  induction C with
  | input i => rfl
  | const b => rfl
  | neg C ih => simp [rename, eval, ih]
  | threshold arity cutoff child ih =>
      simp [rename, eval, ih]

@[simp] theorem size_rename (f : Fin n → Fin k) (C : ThresholdCircuit n) :
    (rename f C).size = C.size := by
  induction C with
  | input i => rfl
  | const b => rfl
  | neg C ih => simp [rename, size, ih]
  | threshold arity cutoff child ih => simp [rename, size, ih]

@[simp] theorem depth_rename (f : Fin n → Fin k) (C : ThresholdCircuit n) :
    (rename f C).depth = C.depth := by
  induction C with
  | input i => rfl
  | const b => rfl
  | neg C ih => simp [rename, depth, ih]
  | threshold arity cutoff child ih => simp [rename, depth, ih]

/-- Replace every input wire with a circuit over a new input space. -/
def subst (ρ : Fin m → ThresholdCircuit n) : ThresholdCircuit m → ThresholdCircuit n
  | .input i => ρ i
  | .const b => .const b
  | .neg C => .neg (subst ρ C)
  | .threshold arity cutoff child =>
      .threshold arity cutoff (fun i => subst ρ (child i))

@[simp] theorem eval_subst (ρ : Fin m → ThresholdCircuit n) (C : ThresholdCircuit m)
    (x : Fin n → Bool) :
    (subst ρ C).eval x = C.eval (fun i => (ρ i).eval x) := by
  induction C with
  | input i => rfl
  | const b => rfl
  | neg C ih => simp [subst, eval, ih]
  | threshold arity cutoff child ih => simp [subst, eval, ih]

/-- Substitution adds at most the common depth bound of the replacement
circuits. -/
theorem depth_subst_le (ρ : Fin m → ThresholdCircuit n) (C : ThresholdCircuit m)
    (d : Nat) (hρ : ∀ i, (ρ i).depth ≤ d) :
    (subst ρ C).depth ≤ C.depth + d := by
  induction C with
  | input i => simpa [subst, depth] using hρ i
  | const b => simp [subst, depth]
  | neg C ih =>
      simpa [subst, depth, Nat.add_assoc] using Nat.add_le_add_left ih 1
  | threshold arity cutoff child ih =>
      simp only [subst, depth]
      have hsup :
          Finset.univ.sup (fun i => (subst ρ (child i)).depth) ≤
            Finset.univ.sup (fun i => (child i).depth) + d := by
        refine Finset.sup_le ?_
        intro i hi
        exact (ih i).trans <|
          Nat.add_le_add_right (Finset.le_sup (f := fun j => (child j).depth) hi) d
      simpa [Nat.add_assoc] using Nat.add_le_add_left hsup 1

/-- If every replacement has size at most B at least one, substitution
multiplies the outer formula size by at most B. -/
theorem size_subst_le (ρ : Fin m → ThresholdCircuit n) (C : ThresholdCircuit m)
    (B : Nat) (hB : 1 ≤ B) (hρ : ∀ i, (ρ i).size ≤ B) :
    (subst ρ C).size ≤ C.size * B := by
  induction C with
  | input i => simpa [subst, size] using hρ i
  | const b => simpa [subst, size] using hB
  | neg C ih =>
      simp only [subst, size]
      calc
        1 + (subst ρ C).size ≤ B + C.size * B := Nat.add_le_add hB ih
        _ = (1 + C.size) * B := by simp [Nat.add_mul]
  | threshold arity cutoff child ih =>
      simp only [subst, size]
      have hsum :
          (∑ i, (subst ρ (child i)).size) ≤
            ∑ i, (child i).size * B :=
        Finset.sum_le_sum fun i _ => ih i
      calc
        1 + ∑ i, (subst ρ (child i)).size ≤
            B + ∑ i, (child i).size * B := Nat.add_le_add hB hsum
        _ = (1 + ∑ i, (child i).size) * B := by
          simp [Nat.add_mul, Finset.sum_mul]

end RV.Extensions.ThresholdCircuit
