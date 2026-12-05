module

public import Extensions.Route3.Circuits

@[expose] public section

/-!
# Bounded finite-domain formula compilation

This module isolates the honest composition step in the TC0 argument.  Atomic
predicates are supplied as ordinary threshold circuits over the original input
bits.  Every bounded existential and universal node is then unrolled into a
real unbounded fan-in OR or AND gate.
-/

namespace RV.Extensions

/-- Boolean formulas whose quantifier domains have already been enumerated.
The functions indexed by Fin m are the m concrete instantiations of a bounded
quantifier body. -/
inductive FiniteDomainFormula (Atom : Type u) where
  | atom : Atom → FiniteDomainFormula Atom
  | const : Bool → FiniteDomainFormula Atom
  | neg : FiniteDomainFormula Atom → FiniteDomainFormula Atom
  | any (arity : Nat) (body : Fin arity → FiniteDomainFormula Atom) :
      FiniteDomainFormula Atom
  | all (arity : Nat) (body : Fin arity → FiniteDomainFormula Atom) :
      FiniteDomainFormula Atom

namespace FiniteDomainFormula

open ThresholdCircuit

variable {Atom : Type u} {n : Nat}

/-- Classical semantics of the already-enumerated bounded formula. -/
def Holds (truth : Atom → Prop) : FiniteDomainFormula Atom → Prop
  | .atom a => truth a
  | .const b => b = true
  | .neg φ => ¬ Holds truth φ
  | .any arity body => ∃ i : Fin arity, Holds truth (body i)
  | .all arity body => ∀ i : Fin arity, Holds truth (body i)

/-- Compile the Boolean structure and finite quantifiers around supplied leaf
circuits.  This does not assume a parser or arithmetic circuit for the leaves. -/
def compile (leaf : Atom → ThresholdCircuit n) :
    FiniteDomainFormula Atom → ThresholdCircuit n
  | .atom a => leaf a
  | .const b => .const b
  | .neg φ => .neg (compile leaf φ)
  | .any _arity body => orMany (fun i => compile leaf (body i))
  | .all _arity body => andMany (fun i => compile leaf (body i))

/-- Correctness of finite-domain unrolling, conditional only on the supplied
atomic circuit semantics. -/
theorem eval_compile_iff (truth : Atom → Prop) (leaf : Atom → ThresholdCircuit n)
    (φ : FiniteDomainFormula Atom) (x : Fin n → Bool)
    (hleaf : ∀ a, (leaf a).eval x = true ↔ truth a) :
    (compile leaf φ).eval x = true ↔ Holds truth φ := by
  induction φ with
  | atom a => exact hleaf a
  | const b => cases b <;> simp [compile, Holds, ThresholdCircuit.eval]
  | neg φ ih =>
      simp only [compile, Holds, ThresholdCircuit.eval,
        Bool.not_eq_true_eq_eq_false]
      rw [← Bool.not_eq_true, ih]
  | any _arity body ih => simp [compile, Holds, ih]
  | all _arity body ih => simp [compile, Holds, ih]

/-- Formula size when every atomic leaf has unit cost. -/
def sizeBudget : FiniteDomainFormula Atom → Nat
  | .atom _ => 1
  | .const _ => 1
  | .neg φ => 1 + sizeBudget φ
  | .any _ body => 1 + ∑ i, sizeBudget (body i)
  | .all _ body => 1 + ∑ i, sizeBudget (body i)

/-- Boolean/quantifier depth above the supplied atomic leaves. -/
def logicalDepth : FiniteDomainFormula Atom → Nat
  | .atom _ => 0
  | .const _ => 0
  | .neg φ => 1 + logicalDepth φ
  | .any _ body => 1 + Finset.univ.sup (fun i => logicalDepth (body i))
  | .all _ body => 1 + Finset.univ.sup (fun i => logicalDepth (body i))

/-- Compilation adds at most the formula's Boolean/quantifier depth to the
common atomic depth bound. -/
theorem depth_compile_le (leaf : Atom → ThresholdCircuit n)
    (φ : FiniteDomainFormula Atom) (d : Nat)
    (hleaf : ∀ a, (leaf a).depth ≤ d) :
    (compile leaf φ).depth ≤ logicalDepth φ + d := by
  induction φ with
  | atom a => simpa [compile, logicalDepth] using hleaf a
  | const b => simp [compile, logicalDepth, ThresholdCircuit.depth]
  | neg φ ih =>
      simpa [compile, logicalDepth, ThresholdCircuit.depth, Nat.add_assoc] using
        Nat.add_le_add_left ih 1
  | any arity body ih =>
      simp only [compile, logicalDepth, depth_orMany]
      have hsup :
          Finset.univ.sup (fun i => (compile leaf (body i)).depth) ≤
            Finset.univ.sup (fun i => logicalDepth (body i)) + d := by
        refine Finset.sup_le ?_
        intro i hi
        exact (ih i).trans <|
          Nat.add_le_add_right
            (Finset.le_sup (f := fun j => logicalDepth (body j)) hi) d
      simpa [Nat.add_assoc] using Nat.add_le_add_left hsup 1
  | all arity body ih =>
      simp only [compile, logicalDepth, depth_andMany]
      have hsup :
          Finset.univ.sup (fun i => (compile leaf (body i)).depth) ≤
            Finset.univ.sup (fun i => logicalDepth (body i)) + d := by
        refine Finset.sup_le ?_
        intro i hi
        exact (ih i).trans <|
          Nat.add_le_add_right
            (Finset.le_sup (f := fun j => logicalDepth (body j)) hi) d
      simpa [Nat.add_assoc] using Nat.add_le_add_left hsup 1

/-- With atomic size bounded by B at least one, compiled size is at most the
unit-leaf formula budget times B. -/
theorem size_compile_le (leaf : Atom → ThresholdCircuit n)
    (φ : FiniteDomainFormula Atom) (B : Nat) (hB : 1 ≤ B)
    (hleaf : ∀ a, (leaf a).size ≤ B) :
    (compile leaf φ).size ≤ sizeBudget φ * B := by
  induction φ with
  | atom a => simpa [compile, sizeBudget] using hleaf a
  | const b => simpa [compile, sizeBudget, ThresholdCircuit.size] using hB
  | neg φ ih =>
      simp only [compile, sizeBudget, ThresholdCircuit.size]
      calc
        1 + (compile leaf φ).size ≤ B + sizeBudget φ * B :=
          Nat.add_le_add hB ih
        _ = (1 + sizeBudget φ) * B := by simp [Nat.add_mul]
  | any arity body ih =>
      simp only [compile, sizeBudget, size_orMany]
      have hsum :
          (∑ i, (compile leaf (body i)).size) ≤
            ∑ i, sizeBudget (body i) * B :=
        Finset.sum_le_sum fun i _ => ih i
      calc
        1 + ∑ i, (compile leaf (body i)).size ≤
            B + ∑ i, sizeBudget (body i) * B := Nat.add_le_add hB hsum
        _ = (1 + ∑ i, sizeBudget (body i)) * B := by
          simp [Nat.add_mul, Finset.sum_mul]
  | all arity body ih =>
      simp only [compile, sizeBudget, size_andMany]
      have hsum :
          (∑ i, (compile leaf (body i)).size) ≤
            ∑ i, sizeBudget (body i) * B :=
        Finset.sum_le_sum fun i _ => ih i
      calc
        1 + ∑ i, (compile leaf (body i)).size ≤
            B + ∑ i, sizeBudget (body i) * B := Nat.add_le_add hB hsum
        _ = (1 + ∑ i, sizeBudget (body i)) * B := by
          simp [Nat.add_mul, Finset.sum_mul]

theorem sizeBudget_pos (φ : FiniteDomainFormula Atom) : 0 < sizeBudget φ := by
  cases φ <;> simp [sizeBudget]

/-- Every finite quantifier node has at most N concrete instantiations. -/
def ArityBound (N : Nat) : FiniteDomainFormula Atom → Prop
  | .atom _ => True
  | .const _ => True
  | .neg φ => ArityBound N φ
  | .any arity body =>
      arity ≤ N ∧ ∀ i, ArityBound N (body i)
  | .all arity body =>
      arity ≤ N ∧ ∀ i, ArityBound N (body i)

/-- Bounded fan-in at each node and bounded logical depth force a polynomial
number of nodes.  The base N+2 also covers constants and unary negations. -/
theorem sizeBudget_le_pow_of_arityBound (N : Nat)
    (φ : FiniteDomainFormula Atom) (h : ArityBound N φ) :
    sizeBudget φ ≤ (N + 2) ^ (logicalDepth φ + 1) := by
  induction φ with
  | atom a => simp [sizeBudget, logicalDepth]
  | const b => simp [sizeBudget, logicalDepth]
  | neg φ ih =>
      let q := N + 2
      let p := q ^ (logicalDepth φ + 1)
      have hq : 2 ≤ q := by simp [q]
      have hp : 1 ≤ p := pow_le_pow_right' (by omega) (Nat.zero_le _)
      calc
        sizeBudget (.neg φ) = 1 + sizeBudget φ := rfl
        _ ≤ 1 + p := Nat.add_le_add_left (ih h) 1
        _ ≤ 2 * p := by omega
        _ ≤ q * p := Nat.mul_le_mul_right p hq
        _ = q ^ (logicalDepth (.neg φ) + 1) := by
          change q * q ^ (logicalDepth φ + 1) =
            q ^ (1 + logicalDepth φ + 1)
          rw [show 1 + logicalDepth φ + 1 =
            (logicalDepth φ + 1) + 1 by omega, pow_succ]
          exact Nat.mul_comm _ _
  | any arity body ih =>
      rcases h with ⟨harity, hbody⟩
      let q := N + 2
      let s := Finset.univ.sup (fun i => logicalDepth (body i))
      let p := q ^ (s + 1)
      have hq : 2 ≤ q := by simp [q]
      have hp : 1 ≤ p := pow_le_pow_right' (by omega) (Nat.zero_le _)
      have hchild : ∀ i, sizeBudget (body i) ≤ p := by
        intro i
        have hiDepth : logicalDepth (body i) ≤ s :=
          Finset.le_sup (f := fun j => logicalDepth (body j)) (Finset.mem_univ i)
        exact (ih i (hbody i)).trans <|
          pow_le_pow_right' (by omega)
            (Nat.add_le_add_right hiDepth 1)
      have hsum : (∑ i, sizeBudget (body i)) ≤ arity * p := by
        calc
          (∑ i, sizeBudget (body i)) ≤ ∑ _i : Fin arity, p :=
            Finset.sum_le_sum fun i _ => hchild i
          _ = arity * p := by simp
      calc
        sizeBudget (.any arity body) = 1 + ∑ i, sizeBudget (body i) := rfl
        _ ≤ 1 + arity * p := Nat.add_le_add_left hsum 1
        _ ≤ 1 + N * p :=
          Nat.add_le_add_left (Nat.mul_le_mul_right p harity) 1
        _ ≤ N * p + 2 * p := by omega
        _ = q * p := by simp [q, Nat.add_mul]
        _ = q ^ (logicalDepth (.any arity body) + 1) := by
          change q * q ^ (s + 1) = q ^ (1 + s + 1)
          rw [show 1 + s + 1 = (s + 1) + 1 by omega, pow_succ]
          exact Nat.mul_comm _ _
  | all arity body ih =>
      rcases h with ⟨harity, hbody⟩
      let q := N + 2
      let s := Finset.univ.sup (fun i => logicalDepth (body i))
      let p := q ^ (s + 1)
      have hq : 2 ≤ q := by simp [q]
      have hp : 1 ≤ p := pow_le_pow_right' (by omega) (Nat.zero_le _)
      have hchild : ∀ i, sizeBudget (body i) ≤ p := by
        intro i
        have hiDepth : logicalDepth (body i) ≤ s :=
          Finset.le_sup (f := fun j => logicalDepth (body j)) (Finset.mem_univ i)
        exact (ih i (hbody i)).trans <|
          pow_le_pow_right' (by omega)
            (Nat.add_le_add_right hiDepth 1)
      have hsum : (∑ i, sizeBudget (body i)) ≤ arity * p := by
        calc
          (∑ i, sizeBudget (body i)) ≤ ∑ _i : Fin arity, p :=
            Finset.sum_le_sum fun i _ => hchild i
          _ = arity * p := by simp
      calc
        sizeBudget (.all arity body) = 1 + ∑ i, sizeBudget (body i) := rfl
        _ ≤ 1 + arity * p := Nat.add_le_add_left hsum 1
        _ ≤ 1 + N * p :=
          Nat.add_le_add_left (Nat.mul_le_mul_right p harity) 1
        _ ≤ N * p + 2 * p := by omega
        _ = q * p := by simp [q, Nat.add_mul]
        _ = q ^ (logicalDepth (.all arity body) + 1) := by
          change q * q ^ (s + 1) = q ^ (1 + s + 1)
          rw [show 1 + s + 1 = (s + 1) + 1 by omega, pow_succ]
          exact Nat.mul_comm _ _

/-- Fixed-template conditional composition.  The already-enumerated formula
here is independent of input length, so this theorem alone does not model a
growing active domain.  Supplying original-bit parser/arithmetic circuits for
the atomic leaves remains an explicit premise. -/
theorem inNonuniformTC0_of_leafFamilies
    (truth : Atom → List Bool → Prop)
    (leaf : (inputLength : Nat) → Atom → ThresholdCircuit inputLength)
    (φ : FiniteDomainFormula Atom)
    (d k c : Nat) (hc : 0 < c)
    (hleafDepth : ∀ inputLength a, (leaf inputLength a).depth ≤ d)
    (hleafSize : ∀ inputLength a,
      (leaf inputLength a).size ≤ c * (inputLength + 1) ^ k)
    (hleafCorrect : ∀ inputLength a (x : Fin inputLength → Bool),
      (leaf inputLength a).eval x = true ↔ truth a (List.ofFn x)) :
    InNonuniformTC0 (fun bits => Holds (fun a => truth a bits) φ) := by
  refine ⟨logicalDepth φ + d, k, sizeBudget φ * c,
    Nat.mul_pos (sizeBudget_pos φ) hc, ?_⟩
  intro inputLength
  let B := c * (inputLength + 1) ^ k
  have hB : 1 ≤ B := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact (Nat.mul_pos hc (pow_pos (Nat.succ_pos inputLength) k)).ne'
  refine ⟨compile (leaf inputLength) φ,
    depth_compile_le _ _ d (hleafDepth inputLength), ?_, ?_⟩
  · calc
      (compile (leaf inputLength) φ).size ≤ sizeBudget φ * B :=
        size_compile_le _ _ B hB (hleafSize inputLength)
      _ = (sizeBudget φ * c) * (inputLength + 1) ^ k := by
        simp [B, Nat.mul_assoc]
  · intro x
    exact eval_compile_iff (fun a => truth a (List.ofFn x))
      (leaf inputLength) φ x (fun a => hleafCorrect inputLength a x)

/-- Input-length-indexed conditional composition.  This is the form needed
when finite quantifier fan-in grows with the encoded input.  The formula
family must have uniformly bounded logical depth and polynomial size budget,
and the atomic predicates must themselves have a common TC0 bound. -/
theorem inNonuniformTC0_of_formulaFamily
    {Atom : Nat → Type u}
    (truth : (inputLength : Nat) → Atom inputLength → List Bool → Prop)
    (leaf : (inputLength : Nat) → Atom inputLength →
      ThresholdCircuit inputLength)
    (φ : (inputLength : Nat) → FiniteDomainFormula (Atom inputLength))
    (formulaDepth formulaExponent formulaCoefficient : Nat)
    (hformulaCoefficient : 0 < formulaCoefficient)
    (hformulaDepth : ∀ inputLength,
      logicalDepth (φ inputLength) ≤ formulaDepth)
    (hformulaSize : ∀ inputLength,
      sizeBudget (φ inputLength) ≤
        formulaCoefficient * (inputLength + 1) ^ formulaExponent)
    (leafDepth leafExponent leafCoefficient : Nat)
    (hleafCoefficient : 0 < leafCoefficient)
    (hleafDepth : ∀ inputLength a, (leaf inputLength a).depth ≤ leafDepth)
    (hleafSize : ∀ inputLength a,
      (leaf inputLength a).size ≤
        leafCoefficient * (inputLength + 1) ^ leafExponent)
    (hleafCorrect : ∀ inputLength a (x : Fin inputLength → Bool),
      (leaf inputLength a).eval x = true ↔
        truth inputLength a (List.ofFn x)) :
    InNonuniformTC0 (fun bits =>
      Holds (fun a => truth bits.length a bits) (φ bits.length)) := by
  refine ⟨formulaDepth + leafDepth, formulaExponent + leafExponent,
    formulaCoefficient * leafCoefficient,
    Nat.mul_pos hformulaCoefficient hleafCoefficient, ?_⟩
  intro inputLength
  let B := leafCoefficient * (inputLength + 1) ^ leafExponent
  have hB : 1 ≤ B := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact (Nat.mul_pos hleafCoefficient
      (pow_pos (Nat.succ_pos inputLength) leafExponent)).ne'
  refine ⟨compile (leaf inputLength) (φ inputLength), ?_, ?_, ?_⟩
  · exact (depth_compile_le _ _ leafDepth (hleafDepth inputLength)).trans <|
      Nat.add_le_add_right (hformulaDepth inputLength) leafDepth
  · calc
      (compile (leaf inputLength) (φ inputLength)).size ≤
          sizeBudget (φ inputLength) * B :=
        size_compile_le _ _ B hB (hleafSize inputLength)
      _ ≤ (formulaCoefficient * (inputLength + 1) ^ formulaExponent) *
          B := Nat.mul_le_mul_right B (hformulaSize inputLength)
      _ = (formulaCoefficient * leafCoefficient) *
          (inputLength + 1) ^ (formulaExponent + leafExponent) := by
        simp [B, pow_add, Nat.mul_assoc, Nat.mul_left_comm]
  · intro x
    change (compile (leaf inputLength) (φ inputLength)).eval x = true ↔
      Holds (fun a => truth (List.ofFn x).length a (List.ofFn x))
        (φ (List.ofFn x).length)
    rw [List.length_ofFn]
    exact eval_compile_iff
      (fun a => truth inputLength a (List.ofFn x))
      (leaf inputLength) (φ inputLength) x
      (fun a => hleafCorrect inputLength a x)

end FiniteDomainFormula
end RV.Extensions
