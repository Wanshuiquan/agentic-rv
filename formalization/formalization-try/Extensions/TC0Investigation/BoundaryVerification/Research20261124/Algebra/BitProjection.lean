module

public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.WeightedStream
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.FormulaCompiler

@[expose] public section

/-!
# Static bit projections of compiled formula streams

A symbolic output bit is either constant or selects one of two fixed Boolean
bits from a single input atom.  For a fixed formula and slot width, the
symbolic list constructed below is independent of the valuation; evaluating
it recovers the raw unary stream of the formula compiler.

This is a semantic projection statement.  It does not construct a uniform
circuit family or establish a TC0 upper bound for the ordered fold.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

universe u

/-- One output bit depending on at most one input atom. -/
inductive SymbolicBit (Atom : Type u) where
  | constBool : Bool → SymbolicBit Atom
  | select : Atom → Bool → Bool → SymbolicBit Atom

namespace SymbolicBit

variable {Atom : Type u}

/-- Evaluate a constant bit or its two-entry Boolean truth table. -/
def eval (valuation : Atom → Bool) : SymbolicBit Atom → Bool
  | .constBool bit => bit
  | .select atom falseBit trueBit =>
      if valuation atom then trueBit else falseBit

end SymbolicBit

/-- Pointwise one-atom selectors for two equal-length concrete bit lists. -/
def selectZip {Atom : Type u} (atom : Atom) (falseBits trueBits : List Bool) :
    List (SymbolicBit Atom) :=
  List.zipWith (fun falseBit trueBit =>
    SymbolicBit.select atom falseBit trueBit) falseBits trueBits


theorem map_eval_const {Atom : Type u} (valuation : Atom → Bool)
    (bits : List Bool) :
    (bits.map (fun bit => (SymbolicBit.constBool bit : SymbolicBit Atom))).map
        (SymbolicBit.eval valuation) = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp [SymbolicBit.eval, ih]

theorem selectZip_length_left {Atom : Type u} (atom : Atom)
    {falseBits trueBits : List Bool}
    (h : falseBits.length = trueBits.length) :
    (selectZip atom falseBits trueBits).length = falseBits.length := by
  induction falseBits generalizing trueBits with
  | nil =>
      cases trueBits with
      | nil => simp [selectZip]
      | cons trueBit trueBits => simp at h
  | cons falseBit falseBits ih =>
      cases trueBits with
      | nil => simp at h
      | cons trueBit trueBits =>
          have htail : falseBits.length = trueBits.length := by
            simpa using h
          have ih' := @ih trueBits htail
          change
            (SymbolicBit.select atom falseBit trueBit ::
                selectZip atom falseBits trueBits).length =
              (falseBit :: falseBits).length
          simp [ih']

theorem eval_selectZip {Atom : Type u} (valuation : Atom → Bool) (atom : Atom)
    {falseBits trueBits : List Bool}
    (h : falseBits.length = trueBits.length) :
    (selectZip atom falseBits trueBits).map (SymbolicBit.eval valuation) =
      if valuation atom then trueBits else falseBits := by
  induction falseBits generalizing trueBits with
  | nil =>
      cases trueBits with
      | nil => simp [selectZip]
      | cons trueBit trueBits => simp at h
  | cons falseBit falseBits ih =>
      cases trueBits with
      | nil => simp at h
      | cons trueBit trueBits =>
          have htail : falseBits.length = trueBits.length := by
            simpa using h
          have ih' := @ih trueBits htail
          change
            (SymbolicBit.select atom falseBit trueBit ::
                selectZip atom falseBits trueBits).map
                  (SymbolicBit.eval valuation) =
              (if valuation atom then trueBit :: trueBits
                else falseBit :: falseBits)
          cases hv : valuation atom <;>
            simp [SymbolicBit.eval, hv, ih']


private theorem literal_weightBits_same_length (w : Int)
    (hwpos : 0 < w) (hweven : w % 2 = 0) :
    (weightBits [4 * w, 4 * w]).length =
      (weightBits [3 * w, 5 * w]).length := by
  have hfalseWeights :
      ∀ a ∈ [4 * w, 4 * w], 0 < a ∧ a % 2 = 0 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    subst a
    constructor <;> omega
  have htrueWeights :
      ∀ a ∈ [3 * w, 5 * w], 0 < a ∧ a % 2 = 0 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h <;> subst a <;> constructor <;> omega
  have hfalse :=
    weightBits_length_twice [4 * w, 4 * w] hfalseWeights
  have htrue :=
    weightBits_length_twice [3 * w, 5 * w] htrueWeights
  simp only [List.sum_cons, List.sum_nil] at hfalse htrue
  omega

namespace BoolFormula

variable {Atom : Type u}

/-- A valuation-independent list of constant and one-atom output bits. -/
def bitProjection : BoolFormula Atom → Int → List (SymbolicBit Atom)
  | .lit atom, w =>
      selectZip atom (weightBits [4 * w, 4 * w])
        (weightBits [3 * w, 5 * w])
  | .and lhs rhs, w =>
      bitProjection lhs w ++ bitProjection rhs (4 * w) ++
        (weightBits [w, 4 * w, 3 * w]).map
          (fun bit => (SymbolicBit.constBool bit : SymbolicBit Atom))
  | .or lhs rhs, w =>
      bitProjection lhs w ++ bitProjection rhs (4 * w) ++
        (weightBits [3 * w, 7 * w, w, 3 * w]).map
          (fun bit => (SymbolicBit.constBool bit : SymbolicBit Atom))


/-- Evaluating the fixed symbolic template recovers the compiler's raw unary
bit stream. -/
theorem eval_bitProjection (valuation : Atom → Bool) (φ : BoolFormula Atom)
    (w : Int) (hwpos : 0 < w) (hweven : w % 2 = 0) :
    (bitProjection φ w).map (SymbolicBit.eval valuation) =
      weightBits (compile valuation φ w) := by
  induction φ generalizing w with
  | lit atom =>
      rw [bitProjection,
        eval_selectZip valuation atom
          (literal_weightBits_same_length w hwpos hweven)]
      cases h : valuation atom <;> simp [compile, h]
  | and lhs rhs ihL ihR =>
      have hw4pos : 0 < 4 * w := by omega
      have hw4even : (4 * w) % 2 = 0 := by omega
      rw [bitProjection, List.map_append, List.map_append,
        ihL w hwpos hweven, ihR (4 * w) hw4pos hw4even,
        map_eval_const, compile, weightBits_append, weightBits_append]
  | or lhs rhs ihL ihR =>
      have hw4pos : 0 < 4 * w := by omega
      have hw4even : (4 * w) % 2 = 0 := by omega
      rw [bitProjection, List.map_append, List.map_append,
        ihL w hwpos hweven, ihR (4 * w) hw4pos hw4even,
        map_eval_const, compile, weightBits_append, weightBits_append]

/-- Consequently, the raw stream length is fixed by the formula and slot width,
independently of the valuation. -/
theorem bitProjection_length_eq_weightBits (valuation : Atom → Bool)
    (φ : BoolFormula Atom) (w : Int) (hwpos : 0 < w)
    (hweven : w % 2 = 0) :
    (bitProjection φ w).length =
      (weightBits (compile valuation φ w)).length := by
  have h := congrArg List.length
    (eval_bitProjection valuation φ w hwpos hweven)
  simpa using h

/-- Existential form of the static raw-bit projection: each template entry is
constant or consults one atom through a fixed two-entry truth table. -/
theorem exists_bitProjection (φ : BoolFormula Atom) (w : Int)
    (hwpos : 0 < w) (hweven : w % 2 = 0) :
    ∃ template : List (SymbolicBit Atom), ∀ valuation : Atom → Bool,
      template.map (SymbolicBit.eval valuation) =
        weightBits (compile valuation φ w) :=
  ⟨bitProjection φ w, fun valuation =>
    eval_bitProjection valuation φ w hwpos hweven⟩

end BoolFormula

end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra
