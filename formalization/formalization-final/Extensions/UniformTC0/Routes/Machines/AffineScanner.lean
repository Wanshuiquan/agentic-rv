module

public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.AffineScanner

open TripleScanner

noncomputable section

/-- A strict bound for every carry reached by a fixed affine scan. -/
def bound (a b c t : Int) : Nat :=
  a.natAbs + b.natAbs + c.natAbs + t.natAbs + 1

@[simp] theorem bound_pos (a b c t : Int) : 0 < bound a b c t := by
  simp [bound]

abbrev Carry (a b c t : Int) := Fin (2 * bound a b c t + 1)
abbrev State (a b c t : Int) := Carry a b c t × Bool

/-- Decode the explicit finite interval coordinate as an integer in `[-B,B]`. -/
def carryValue {a b c t : Int} (q : Carry a b c t) : Int :=
  (q.val : Int) - bound a b c t

lemma carryValue_lower {a b c t : Int} (q : Carry a b c t) :
    -(bound a b c t : Int) ≤ carryValue q := by
  simp [carryValue]

lemma carryValue_upper {a b c t : Int} (q : Carry a b c t) :
    carryValue q ≤ bound a b c t := by
  have hq := q.isLt
  simp only [carryValue]
  omega

/-- Encode a proved-bounded carry into the finite control coordinate. -/
def carryOf {a b c t : Int} (z : Int)
    (hlo : -(bound a b c t : Int) ≤ z)
    (hhi : z ≤ bound a b c t) : Carry a b c t :=
  ⟨Int.toNat (z + bound a b c t), by
    have hn : 0 ≤ z + (bound a b c t : Int) := by omega
    have hu : z + (bound a b c t : Int) <
        ((2 * bound a b c t + 1 : Nat) : Int) := by omega
    have heq := Int.toNat_of_nonneg hn
    omega⟩

@[simp] theorem carryValue_carryOf {a b c t : Int} (z : Int)
    (hlo : -(bound a b c t : Int) ≤ z)
    (hhi : z ≤ bound a b c t) :
    carryValue (carryOf z hlo hhi) = z := by
  have hn : 0 ≤ z + (bound a b c t : Int) := by omega
  simp [carryValue, carryOf, Int.toNat_of_nonneg hn]

lemma neg_t_bounded (a b c t : Int) :
    -(bound a b c t : Int) ≤ -t ∧ -t ≤ bound a b c t := by
  have ht : t ≤ (t.natAbs : Int) := Int.le_natAbs
  have hnt : -t ≤ ((-t).natAbs : Int) := Int.le_natAbs
  simp only [Int.natAbs_neg] at hnt
  simp only [bound]
  omega

/-- Initial carry is the affine constant `-t`. -/
def initialCarry (a b c t : Int) : Carry a b c t :=
  carryOf (-t) (neg_t_bounded a b c t).1 (neg_t_bounded a b c t).2

@[simp] theorem carryValue_initialCarry (a b c t : Int) :
    carryValue (initialCarry a b c t) = -t := by
  simp [initialCarry]

/-- The signed digit accumulated from the current three LSBs and carry. -/
def digit (a b c : Int) (q : Int)
    (x y z : Option Bool) : Int :=
  a * (x.getD false).toNat + b * (y.getD false).toNat +
    c * (z.getD false).toNat + q

lemma next_bounded (a b c t : Int) (q : Carry a b c t)
    (x y z : Option Bool) :
    -(bound a b c t : Int) ≤ digit a b c (carryValue q) x y z / 2 ∧
      digit a b c (carryValue q) x y z / 2 ≤ bound a b c t := by
  have hq0 := carryValue_lower q
  have hq1 := carryValue_upper q
  have ha : a ≤ (a.natAbs : Int) := Int.le_natAbs
  have hna : -(a.natAbs : Int) ≤ a := by
    have h := (Int.le_natAbs : -a ≤ ((-a).natAbs : Int))
    simp only [Int.natAbs_neg] at h
    omega
  have hb : b ≤ (b.natAbs : Int) := Int.le_natAbs
  have hnb : -(b.natAbs : Int) ≤ b := by
    have h := (Int.le_natAbs : -b ≤ ((-b).natAbs : Int))
    simp only [Int.natAbs_neg] at h
    omega
  have hc : c ≤ (c.natAbs : Int) := Int.le_natAbs
  have hnc : -(c.natAbs : Int) ≤ c := by
    have h := (Int.le_natAbs : -c ≤ ((-c).natAbs : Int))
    simp only [Int.natAbs_neg] at h
    omega
  have hax : -(a.natAbs : Int) ≤ a * (x.getD false).toNat ∧
      a * (x.getD false).toNat ≤ (a.natAbs : Int) := by
    rcases x with _ | x
    · simp
    · cases x
      · simp
      · simpa only [Option.getD_some, Bool.toNat_true, Int.ofNat_one, mul_one] using And.intro hna ha
  have hby : -(b.natAbs : Int) ≤ b * (y.getD false).toNat ∧
      b * (y.getD false).toNat ≤ (b.natAbs : Int) := by
    rcases y with _ | y
    · simp
    · cases y
      · simp
      · simpa only [Option.getD_some, Bool.toNat_true, Int.ofNat_one, mul_one] using And.intro hnb hb
  have hcz : -(c.natAbs : Int) ≤ c * (z.getD false).toNat ∧
      c * (z.getD false).toNat ≤ (c.natAbs : Int) := by
    rcases z with _ | z
    · simp
    · cases z
      · simp
      · simpa only [Option.getD_some, Bool.toNat_true, Int.ofNat_one, mul_one] using And.intro hnc hc
  constructor
  · rw [Int.le_ediv_iff_mul_le (by omega : (0 : Int) < 2)]
    simp only [digit, bound, Nat.cast_add, Nat.cast_one] at *
    omega
  · rw [Int.ediv_le_iff_le_mul (by omega : (0 : Int) < 2)]
    simp only [digit, bound, Nat.cast_add, Nat.cast_one] at *
    omega

/-- Bounded carry update, using Euclidean (floor) division by two. -/
def nextCarry (a b c t : Int) (q : Carry a b c t)
    (x y z : Option Bool) : Carry a b c t :=
  carryOf (digit a b c (carryValue q) x y z / 2)
    (next_bounded a b c t q x y z).1 (next_bounded a b c t q x y z).2

@[simp] theorem carryValue_nextCarry (a b c t : Int) (q : Carry a b c t)
    (x y z : Option Bool) :
    carryValue (nextCarry a b c t q x y z) =
      digit a b c (carryValue q) x y z / 2 := by
  simp [nextCarry]

/-- One exact affine digit step. -/
lemma affine_eq_step (a b c carry : Int) (xb yb zb : Bool)
    (x y z : Nat) (valid : Bool) :
    let d := a * (xb.toNat : Int) + b * (yb.toNat : Int) +
      c * (zb.toNat : Int) + carry
    ((valid && decide (d % 2 = 0)) = true ∧
      a * (x : Int) + b * (y : Int) + c * (z : Int) + d / 2 = 0) ↔
    (valid = true ∧
      a * ((xb.toNat + 2*x : Nat) : Int) +
      b * ((yb.toNat + 2*y : Nat) : Int) +
      c * ((zb.toNat + 2*z : Nat) : Int) + carry = 0) := by
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  let d := a * (xb.toNat : Int) + b * (yb.toNat : Int) +
    c * (zb.toNat : Int) + carry
  have hdiv := Int.emod_add_mul_ediv d 2
  have hr0 := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
  have hr2 := Int.emod_lt_of_pos d (by omega : (0 : Int) < 2)
  push_cast
  constructor
  · rintro ⟨⟨hv, hmod⟩, hq⟩
    change d % 2 = 0 at hmod
    change a * (x : Int) + b * (y : Int) + c * (z : Int) + d / 2 = 0 at hq
    refine ⟨hv, ?_⟩
    dsimp only [d] at hdiv hmod ⊢
    ring_nf at hdiv hmod hq ⊢
    omega
  · rintro ⟨hv, hfull⟩
    refine ⟨⟨hv, ?_⟩, ?_⟩
    · change d % 2 = 0
      dsimp only [d] at hdiv hr0 hr2 hfull ⊢
      ring_nf at hdiv hr0 hr2 hfull ⊢
      omega
    · change a * (x : Int) + b * (y : Int) + c * (z : Int) + d / 2 = 0
      dsimp only [d] at hdiv hr0 hr2 hfull ⊢
      ring_nf at hdiv hr0 hr2 hfull ⊢
      omega

/-- Euclidean division by two preserves the strict sign of an affine suffix. -/
lemma affine_lt_step (a b c carry : Int) (xb yb zb : Bool)
    (x y z : Nat) :
    let d := a * (xb.toNat : Int) + b * (yb.toNat : Int) +
      c * (zb.toNat : Int) + carry
    (a * (x : Int) + b * (y : Int) + c * (z : Int) + d / 2 < 0) ↔
    (a * ((xb.toNat + 2*x : Nat) : Int) +
      b * ((yb.toNat + 2*y : Nat) : Int) +
      c * ((zb.toNat + 2*z : Nat) : Int) + carry < 0) := by
  dsimp only
  let d := a * (xb.toNat : Int) + b * (yb.toNat : Int) +
    c * (zb.toNat : Int) + carry
  have hdiv := Int.emod_add_mul_ediv d 2
  have hr0 := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
  have hr2 := Int.emod_lt_of_pos d (by omega : (0 : Int) < 2)
  push_cast
  change (a * (x : Int) + b * (y : Int) + c * (z : Int) + d / 2 < 0) ↔ _
  dsimp only [d] at hdiv hr0 hr2 ⊢
  ring_nf at hdiv hr0 hr2 ⊢
  omega

/-- Equality scanner: every division must be exact and the final carry zero. -/
abbrev eqAutomaton (a b c t : Int) : Automaton where
  Q := State a b c t
  initial := (initialCarry a b c t, true)
  transition q x y z :=
    (nextCarry a b c t q.1 x y z,
      q.2 && decide (digit a b c (carryValue q.1) x y z % 2 = 0))
  accept q := q.2 && decide (carryValue q.1 = 0)

/-- Strict-negative scanner: floor division preserves the sign test, so no
exact-divisibility flag is needed. -/
abbrev ltAutomaton (a b c t : Int) : Automaton where
  Q := State a b c t
  initial := (initialCarry a b c t, true)
  transition q x y z := (nextCarry a b c t q.1 x y z, true)
  accept q := decide (carryValue q.1 < 0)

/-- The equality automaton recognizes the exact affine equation from any
bounded carry/valid state. -/
theorem eq_result_correct (a b c t : Int) (q : State a b c t)
    (left middle right : List Bool) :
    (eqAutomaton a b c t).accept
        (result (eqAutomaton a b c t) q left middle right) = true ↔
      q.2 = true ∧
        a * (AdditionScanner.value left : Int) +
        b * (AdditionScanner.value middle : Int) +
        c * (AdditionScanner.value right : Int) + carryValue q.1 = 0 := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [result_empty]
    simp [eqAutomaton, AdditionScanner.value]
  · rw [result]
    simp only [h, ↓reduceDIte]
    rw [eq_result_correct]
    simp only [eqAutomaton, carryValue_nextCarry]
    change (((q.2 && decide
        (digit a b c (carryValue q.1) left.head? middle.head? right.head? % 2 = 0)) = true ∧
      a * (AdditionScanner.value left.tail : Int) +
      b * (AdditionScanner.value middle.tail : Int) +
      c * (AdditionScanner.value right.tail : Int) +
        digit a b c (carryValue q.1) left.head? middle.head? right.head? / 2 = 0) ↔ _)
    simp only [Bool.and_eq_true]
    rw [decide_eq_true_eq]
    rw [AdditionScanner.value_head_tail left,
      AdditionScanner.value_head_tail middle,
      AdditionScanner.value_head_tail right]
    simpa only [digit, Bool.and_eq_true, decide_eq_true_eq] using
      (affine_eq_step a b c (carryValue q.1)
        (left.head?.getD false) (middle.head?.getD false) (right.head?.getD false)
        (AdditionScanner.value left.tail) (AdditionScanner.value middle.tail)
        (AdditionScanner.value right.tail) q.2)
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

/-- The strict-negative automaton recognizes the sign of the affine value from
any bounded carry state. -/
theorem lt_result_correct (a b c t : Int) (q : State a b c t)
    (left middle right : List Bool) :
    (ltAutomaton a b c t).accept
        (result (ltAutomaton a b c t) q left middle right) = true ↔
      a * (AdditionScanner.value left : Int) +
        b * (AdditionScanner.value middle : Int) +
        c * (AdditionScanner.value right : Int) + carryValue q.1 < 0 := by
  by_cases h : left = [] ∧ middle = [] ∧ right = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [result_empty]
    simp [ltAutomaton, AdditionScanner.value]
  · rw [result]
    simp only [h, ↓reduceDIte]
    rw [lt_result_correct]
    simp only [ltAutomaton, carryValue_nextCarry]
    change ((a * (AdditionScanner.value left.tail : Int) +
      b * (AdditionScanner.value middle.tail : Int) +
      c * (AdditionScanner.value right.tail : Int) +
        digit a b c (carryValue q.1) left.head? middle.head? right.head? / 2 < 0) ↔ _)
    rw [AdditionScanner.value_head_tail left,
      AdditionScanner.value_head_tail middle,
      AdditionScanner.value_head_tail right]
    simpa only [digit] using
      (affine_lt_step a b c (carryValue q.1)
        (left.head?.getD false) (middle.head?.getD false) (right.head?.getD false)
        (AdditionScanner.value left.tail) (AdditionScanner.value middle.tail)
        (AdditionScanner.value right.tail))
termination_by left.length + middle.length + right.length
decreasing_by cases left <;> cases middle <;> cases right <;> simp_all <;> omega

@[simp] theorem eq_initial_correct (a b c t : Int)
    (left middle right : List Bool) :
    (eqAutomaton a b c t).accept
        (result (eqAutomaton a b c t) (eqAutomaton a b c t).initial
          left middle right) = true ↔
      a * (AdditionScanner.value left : Int) +
        b * (AdditionScanner.value middle : Int) +
        c * (AdditionScanner.value right : Int) = t := by
  rw [eq_result_correct]
  simp only [carryValue_initialCarry]
  constructor
  · rintro ⟨_, h⟩
    omega
  · intro h
    exact ⟨True.intro, by omega⟩

@[simp] theorem lt_initial_correct (a b c t : Int)
    (left middle right : List Bool) :
    (ltAutomaton a b c t).accept
        (result (ltAutomaton a b c t) (ltAutomaton a b c t).initial
          left middle right) = true ↔
      a * (AdditionScanner.value left : Int) +
        b * (AdditionScanner.value middle : Int) +
        c * (AdditionScanner.value right : Int) < t := by
  rw [lt_result_correct]
  simp only [ltAutomaton, carryValue_initialCarry]
  omega

/-- Little-endian affine value of three words. -/
def affineValue (a b c t : Int) (left middle right : List Bool) : Int :=
  a * (AdditionScanner.value left : Int) +
    b * (AdditionScanner.value middle : Int) +
    c * (AdditionScanner.value right : Int) - t

end

end RV.Extensions.UniformTC0.Routes.Machines.AffineScanner
