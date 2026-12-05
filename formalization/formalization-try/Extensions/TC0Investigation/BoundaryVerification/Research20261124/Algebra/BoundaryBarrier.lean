module

public import Extensions.Route3.Circuits
public import Extensions.TC0Investigation.BoundaryVerification.Contract
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.BitProjection
public import Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra.StreamReduction

@[expose] public section

/-!
# Conditional threshold-circuit barrier from symbolic boundary streams

A fixed symbolic stream is a projection: each of its bits is a constant or an
arbitrary unary Boolean truth table of one source input. If the open boundary
circuit family existed, substituting these depth-one projections into its
full-endpoint circuit would recognize any predicate reduced to boundary by the
symbolic stream.

This file proves only that generic conditional consequence. It does not
assume the boundary family and does not claim a TC0 upper bound.
-/

namespace RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

open RV.Extensions
open RV.Extensions.TC0Investigation.BoundaryVerification
open RV.Extensions.ThresholdCircuit

namespace SymbolicBit

/-- The constant-size threshold formula for a symbolic output bit. The four
cases of select realize every unary Boolean truth table. -/
def circuit {n : Nat} : SymbolicBit (Fin n) → ThresholdCircuit n
  | .constBool bit => .const bit
  | .select _atom false false => .const false
  | .select atom false true => .input atom
  | .select atom true false => .neg (.input atom)
  | .select _atom true true => .const true

@[simp] theorem eval_circuit {n : Nat} (bit : SymbolicBit (Fin n))
    (valuation : Fin n → Bool) :
    (circuit bit).eval valuation = bit.eval valuation := by
  cases bit with
  | constBool bit => rfl
  | select atom falseBit trueBit =>
      cases falseBit <;> cases trueBit <;> cases h : valuation atom <;>
        simp [circuit, SymbolicBit.eval, ThresholdCircuit.eval, h]

theorem depth_circuit_le_one {n : Nat} (bit : SymbolicBit (Fin n)) :
    (circuit bit).depth ≤ 1 := by
  cases bit with
  | constBool bit => simp [circuit, ThresholdCircuit.depth]
  | select atom falseBit trueBit =>
      cases falseBit <;> cases trueBit <;>
        simp [circuit, ThresholdCircuit.depth]

theorem size_circuit_le_two {n : Nat} (bit : SymbolicBit (Fin n)) :
    (circuit bit).size ≤ 2 := by
  cases bit with
  | constBool bit => simp [circuit, ThresholdCircuit.size]
  | select atom falseBit trueBit =>
      cases falseBit <;> cases trueBit <;>
        simp [circuit, ThresholdCircuit.size]

end SymbolicBit

/-- Replace every input of a boundary circuit by the corresponding symbolic
constant, source input, or negated source input. -/
def substituteTemplate {n : Nat} (template : List (SymbolicBit (Fin n)))
    (C : ThresholdCircuit template.length) : ThresholdCircuit n :=
  C.subst (fun i => SymbolicBit.circuit (template.get i))

@[simp] theorem eval_substituteTemplate {n : Nat}
    (template : List (SymbolicBit (Fin n)))
    (C : ThresholdCircuit template.length) (valuation : Fin n → Bool) :
    (substituteTemplate template C).eval valuation =
      C.eval (fun i => (template.get i).eval valuation) := by
  simp [substituteTemplate]

theorem ofFn_eval_get_eq_map {n : Nat}
    (template : List (SymbolicBit (Fin n))) (valuation : Fin n → Bool) :
    List.ofFn (fun i : Fin template.length => (template.get i).eval valuation) =
      template.map (SymbolicBit.eval valuation) := by
  apply List.ext_get
  · simp
  · intro i hleft hright
    simp

/-- Quantitative core of the barrier. The parameters d,k,c are exactly the
global constants of the assumed boundary family. Substitution adds one level
and at most doubles formula size. -/
theorem circuit_of_symbolic_boundary_family
    {n d k c : Nat}
    (hfamily :
      ∀ (N q : Nat), q ≤ N → ∃ C : ThresholdCircuit N,
        C.depth ≤ d ∧
        C.size ≤ c * (N + 1) ^ k ∧
        ∀ x : Fin N → Bool,
          C.eval x = true ↔ NatStreamBoundary (List.ofFn x) q)
    (template : List (SymbolicBit (Fin n)))
    (P : (Fin n → Bool) → Prop)
    (hcorrect : ∀ valuation,
      NatStreamBoundary
          (template.map (SymbolicBit.eval valuation)) template.length ↔
        P valuation) :
    ∃ C : ThresholdCircuit n,
      C.depth ≤ d + 1 ∧
      C.size ≤ 2 * c * (template.length + 1) ^ k ∧
      ∀ valuation, C.eval valuation = true ↔ P valuation := by
  rcases hfamily template.length template.length (by rfl) with
    ⟨C, hdepth, hsize, hsem⟩
  refine ⟨substituteTemplate template C, ?_, ?_, ?_⟩
  · calc
      (substituteTemplate template C).depth ≤ C.depth + 1 := by
        apply depth_subst_le
        intro i
        exact SymbolicBit.depth_circuit_le_one (template.get i)
      _ ≤ d + 1 := Nat.add_le_add_right hdepth 1
  · calc
      (substituteTemplate template C).size ≤ C.size * 2 := by
        apply size_subst_le
        · omega
        · intro i
          exact SymbolicBit.size_circuit_le_two (template.get i)
      _ ≤ (c * (template.length + 1) ^ k) * 2 :=
        Nat.mul_le_mul_right 2 hsize
      _ = 2 * c * (template.length + 1) ^ k := by ring
  · intro valuation
    rw [eval_substituteTemplate, hsem]
    rw [ofFn_eval_get_eq_map]
    exact hcorrect valuation

/-- A self-contained form that consumes the packaged open boundary statement.
It exposes the inherited global constants so later formula-specific reductions
can retain the exact depth and size bounds. -/
theorem circuit_of_symbolic_boundary
    (hboundary : BoundaryCircuitFamilyStatement)
    {n : Nat}
    (template : List (SymbolicBit (Fin n)))
    (P : (Fin n → Bool) → Prop)
    (hcorrect : ∀ valuation,
      NatStreamBoundary
          (template.map (SymbolicBit.eval valuation)) template.length ↔
        P valuation) :
    ∃ d k c : Nat, 0 < c ∧
      ∃ C : ThresholdCircuit n,
        C.depth ≤ d + 1 ∧
        C.size ≤ 2 * c * (template.length + 1) ^ k ∧
        ∀ valuation, C.eval valuation = true ↔ P valuation := by
  rcases hboundary with ⟨d, k, c, hc, hfamily⟩
  exact ⟨d, k, c, hc,
    circuit_of_symbolic_boundary_family hfamily template P hcorrect⟩


/-- Formula-specific quantitative barrier, factored through any static symbolic
projection of the complete formula stream.  The exact stream length is
20 + 8 * weightCoefficient φ, so the resulting threshold formula retains the
boundary family's polynomial bound at that length. -/
theorem circuit_of_formula_projection
    (hboundary : BoundaryCircuitFamilyStatement)
    {n : Nat} (φ : BoolFormula (Fin n))
    (template : List (SymbolicBit (Fin n)))
    (hprojection : ∀ valuation,
      template.map (SymbolicBit.eval valuation) =
        BoolFormula.formulaBits valuation φ) :
    ∃ d k c : Nat, 0 < c ∧
      ∃ C : ThresholdCircuit n,
        C.depth ≤ d + 1 ∧
        C.size ≤
          2 * c * (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ∧
        ∀ valuation,
          C.eval valuation = true ↔ BoolFormula.eval valuation φ = true := by
  have hlength :
      template.length = 20 + 8 * BoolFormula.weightCoefficient φ := by
    have h := congrArg List.length (hprojection (fun _ => false))
    rw [List.length_map, BoolFormula.formulaBits_length] at h
    exact h
  have hcorrect : ∀ valuation,
      NatStreamBoundary
          (template.map (SymbolicBit.eval valuation)) template.length ↔
        BoolFormula.eval valuation φ = true := by
    intro valuation
    have hlengthVal := congrArg List.length (hprojection valuation)
    simp only [List.length_map] at hlengthVal
    rw [hprojection valuation, hlengthVal]
    exact BoolFormula.formulaBits_boundary_iff valuation φ
  rcases circuit_of_symbolic_boundary hboundary template
      (fun valuation => BoolFormula.eval valuation φ = true) hcorrect with
    ⟨d, k, c, hc, C, hdepth, hsize, hsem⟩
  refine ⟨d, k, c, hc, C, hdepth, ?_, hsem⟩
  simpa [hlength] using hsize


/-- Direct unsigned-formula consequence using the canonical static template. -/
theorem circuit_for_formula_of_boundary
    (hboundary : BoundaryCircuitFamilyStatement)
    {n : Nat} (φ : BoolFormula (Fin n)) :
    ∃ d k c : Nat, 0 < c ∧
      ∃ C : ThresholdCircuit n,
        C.depth ≤ d + 1 ∧
        C.size ≤
          2 * c * (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ∧
        ∀ valuation,
          C.eval valuation = true ↔ BoolFormula.eval valuation φ = true := by
  exact circuit_of_formula_projection hboundary φ
    (BoolFormula.formulaBitProjection φ)
    (fun valuation => BoolFormula.eval_formulaBitProjection valuation φ)

/-- The same unsigned consequence with the compiler's elementary
size-and-height bound substituted for its exact weight coefficient. -/
theorem circuit_for_formula_size_height_of_boundary
    (hboundary : BoundaryCircuitFamilyStatement)
    {n : Nat} (φ : BoolFormula (Fin n)) :
    ∃ d k c : Nat, 0 < c ∧
      ∃ C : ThresholdCircuit n,
        C.depth ≤ d + 1 ∧
        C.size ≤
          2 * c *
            (20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1) ^ k ∧
        ∀ valuation,
          C.eval valuation = true ↔ BoolFormula.eval valuation φ = true := by
  rcases circuit_for_formula_of_boundary hboundary φ with
    ⟨d, k, c, hc, C, hdepth, hsize, hsem⟩
  have hbase :
      20 + 8 * BoolFormula.weightCoefficient φ + 1 ≤
        20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 := by
    have hcoeff := BoolFormula.weightCoefficient_le φ
    calc
      20 + 8 * BoolFormula.weightCoefficient φ + 1 ≤
          20 + 8 * (14 * BoolFormula.size φ * 4 ^ BoolFormula.height φ) + 1 := by
            omega
      _ = 20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 := by
            ring
  refine ⟨d, k, c, hc, C, hdepth, hsize.trans ?_, hsem⟩
  exact Nat.mul_le_mul_left (2 * c) (Nat.pow_le_pow_left hbase k)

/-- Interpret a literal atom as either a Boolean constant or a possibly
negated original input wire. -/
def literalValuation {n : Nat} (valuation : Fin n → Bool) :
    Bool ⊕ (Fin n × Bool) → Bool
  | .inl constant => constant
  | .inr (i, negated) => if negated then !(valuation i) else valuation i

/-- Absorb constants and literal signs into the two-entry truth table of a
symbolic bit. No additional circuit layer is needed. -/
def SymbolicBit.eraseLiteral {n : Nat} :
    SymbolicBit (Bool ⊕ (Fin n × Bool)) → SymbolicBit (Fin n)
  | .constBool bit => .constBool bit
  | .select (.inl constant) falseBit trueBit =>
      .constBool (if constant then trueBit else falseBit)
  | .select (.inr (i, negated)) falseBit trueBit =>
      if negated then .select i trueBit falseBit
      else .select i falseBit trueBit

@[simp] theorem SymbolicBit.eval_eraseLiteral {n : Nat}
    (bit : SymbolicBit (Bool ⊕ (Fin n × Bool)))
    (valuation : Fin n → Bool) :
    bit.eraseLiteral.eval valuation =
      bit.eval (literalValuation valuation) := by
  cases bit with
  | constBool bit => rfl
  | select atom falseBit trueBit =>
      rcases atom with constant | signed
      · cases constant <;>
          simp [SymbolicBit.eraseLiteral, SymbolicBit.eval, literalValuation]
      · rcases signed with ⟨i, negated⟩
        cases negated <;> cases h : valuation i <;>
          simp [SymbolicBit.eraseLiteral, SymbolicBit.eval, literalValuation, h]

/-- Erase all constants and literal signs in a static symbolic template. -/
def eraseLiterals {n : Nat}
    (template : List (SymbolicBit (Bool ⊕ (Fin n × Bool)))) :
    List (SymbolicBit (Fin n)) :=
  template.map SymbolicBit.eraseLiteral

@[simp] theorem eraseLiterals_length {n : Nat}
    (template : List (SymbolicBit (Bool ⊕ (Fin n × Bool)))) :
    (eraseLiterals template).length = template.length := by
  simp [eraseLiterals]

theorem eval_eraseLiterals {n : Nat}
    (template : List (SymbolicBit (Bool ⊕ (Fin n × Bool))))
    (valuation : Fin n → Bool) :
    (eraseLiterals template).map (SymbolicBit.eval valuation) =
      template.map (SymbolicBit.eval (literalValuation valuation)) := by
  simp [eraseLiterals, List.map_map, Function.comp_def]

/-- Static source-input template for a formula whose leaves are constants or
possibly negated input wires. -/
def literalFormulaBitProjection {n : Nat}
    (φ : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    List (SymbolicBit (Fin n)) :=
  eraseLiterals (BoolFormula.formulaBitProjection φ)

theorem eval_literalFormulaBitProjection {n : Nat}
    (valuation : Fin n → Bool)
    (φ : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    (literalFormulaBitProjection φ).map (SymbolicBit.eval valuation) =
      BoolFormula.formulaBits (literalValuation valuation) φ := by
  rw [literalFormulaBitProjection, eval_eraseLiterals,
    BoolFormula.eval_formulaBitProjection]

@[simp] theorem literalFormulaBitProjection_length {n : Nat}
    (φ : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    (literalFormulaBitProjection φ).length =
      20 + 8 * BoolFormula.weightCoefficient φ := by
  simp [literalFormulaBitProjection, BoolFormula.formulaBitProjection_length]

/-- Every fixed formula with constant and signed leaves receives the same
quantitative conditional threshold circuit. Negated literals are absorbed by
unary truth tables before substitution. -/
theorem circuit_for_literal_formula_of_boundary
    (hboundary : BoundaryCircuitFamilyStatement)
    {n : Nat} (φ : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    ∃ d k c : Nat, 0 < c ∧
      ∃ C : ThresholdCircuit n,
        C.depth ≤ d + 1 ∧
        C.size ≤
          2 * c * (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ∧
        ∀ valuation,
          C.eval valuation = true ↔
            BoolFormula.eval (literalValuation valuation) φ = true := by
  let template := literalFormulaBitProjection φ
  have hcorrect : ∀ valuation,
      NatStreamBoundary
          (template.map (SymbolicBit.eval valuation)) template.length ↔
        BoolFormula.eval (literalValuation valuation) φ = true := by
    intro valuation
    rw [show template.map (SymbolicBit.eval valuation) =
        BoolFormula.formulaBits (literalValuation valuation) φ by
      exact eval_literalFormulaBitProjection valuation φ]
    rw [show template.length =
        (BoolFormula.formulaBits (literalValuation valuation) φ).length by
      rw [BoolFormula.formulaBits_length]
      exact literalFormulaBitProjection_length φ]
    exact BoolFormula.formulaBits_boundary_iff
      (literalValuation valuation) φ
  rcases circuit_of_symbolic_boundary hboundary template
      (fun valuation =>
        BoolFormula.eval (literalValuation valuation) φ = true) hcorrect with
    ⟨d, k, c, hc, C, hdepth, hsize, hsem⟩
  refine ⟨d, k, c, hc, C, hdepth, ?_, hsem⟩
  simpa [template] using hsize

/-- Polynomial size-height form for formulas with constants and signed leaves. -/
theorem circuit_for_literal_formula_size_height_of_boundary
    (hboundary : BoundaryCircuitFamilyStatement)
    {n : Nat} (φ : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    ∃ d k c : Nat, 0 < c ∧
      ∃ C : ThresholdCircuit n,
        C.depth ≤ d + 1 ∧
        C.size ≤
          2 * c *
            (20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1) ^ k ∧
        ∀ valuation,
          C.eval valuation = true ↔
            BoolFormula.eval (literalValuation valuation) φ = true := by
  rcases circuit_for_literal_formula_of_boundary hboundary φ with
    ⟨d, k, c, hc, C, hdepth, hsize, hsem⟩
  have hbase :
      20 + 8 * BoolFormula.weightCoefficient φ + 1 ≤
        20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 := by
    have hcoeff := BoolFormula.weightCoefficient_le φ
    calc
      20 + 8 * BoolFormula.weightCoefficient φ + 1 ≤
          20 + 8 * (14 * BoolFormula.size φ * 4 ^ BoolFormula.height φ) + 1 := by
            omega
      _ = 20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 := by
            ring
  refine ⟨d, k, c, hc, C, hdepth, hsize.trans ?_, hsem⟩
  exact Nat.mul_le_mul_left (2 * c) (Nat.pow_le_pow_left hbase k)


/-- Quantitative signed/constant-literal consequence with the boundary-family
constants exposed as parameters. -/
theorem circuit_for_literal_formula_of_boundary_family
    {d k c : Nat}
    (hfamily :
      ∀ (N q : Nat), q ≤ N → ∃ C : ThresholdCircuit N,
        C.depth ≤ d ∧
        C.size ≤ c * (N + 1) ^ k ∧
        ∀ x : Fin N → Bool,
          C.eval x = true ↔ NatStreamBoundary (List.ofFn x) q)
    {n : Nat} (φ : BoolFormula (Bool ⊕ (Fin n × Bool))) :
    ∃ C : ThresholdCircuit n,
      C.depth ≤ d + 1 ∧
      C.size ≤
        2 * c * (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ∧
      ∀ valuation,
        C.eval valuation = true ↔
          BoolFormula.eval (literalValuation valuation) φ = true := by
  let template := literalFormulaBitProjection φ
  have hcorrect : ∀ valuation,
      NatStreamBoundary
          (template.map (SymbolicBit.eval valuation)) template.length ↔
        BoolFormula.eval (literalValuation valuation) φ = true := by
    intro valuation
    rw [show template.map (SymbolicBit.eval valuation) =
        BoolFormula.formulaBits (literalValuation valuation) φ by
      exact eval_literalFormulaBitProjection valuation φ]
    rw [show template.length =
        (BoolFormula.formulaBits (literalValuation valuation) φ).length by
      rw [BoolFormula.formulaBits_length]
      exact literalFormulaBitProjection_length φ]
    exact BoolFormula.formulaBits_boundary_iff
      (literalValuation valuation) φ
  rcases circuit_of_symbolic_boundary_family hfamily template
      (fun valuation =>
        BoolFormula.eval (literalValuation valuation) φ = true) hcorrect with
    ⟨C, hdepth, hsize, hsem⟩
  refine ⟨C, hdepth, ?_, hsem⟩
  simpa [template] using hsize

/-- The constants inherited from the boundary family work simultaneously for
all source widths and all fixed formulas with constant or signed leaves. -/
theorem circuit_family_for_literal_formulas_of_boundary
    (hboundary : BoundaryCircuitFamilyStatement) :
    ∃ d k c : Nat, 0 < c ∧
      ∀ (n : Nat) (φ : BoolFormula (Bool ⊕ (Fin n × Bool))),
        ∃ C : ThresholdCircuit n,
          C.depth ≤ d + 1 ∧
          C.size ≤
            2 * c * (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ∧
          ∀ valuation,
            C.eval valuation = true ↔
              BoolFormula.eval (literalValuation valuation) φ = true := by
  rcases hboundary with ⟨d, k, c, hc, hfamily⟩
  exact ⟨d, k, c, hc, fun n φ =>
    circuit_for_literal_formula_of_boundary_family hfamily φ⟩

/-- Explicit polynomial bookkeeping for a family of formulas. If formula size
and four-to-the-height have polynomial bounds with exponents a and b, one set
of threshold-circuit constants works for every input width and every formula
satisfying those bounds. -/
theorem polynomial_circuit_family_for_literal_formulas_of_boundary
    (hboundary : BoundaryCircuitFamilyStatement) (a b : Nat) :
    ∃ d K C : Nat, 0 < C ∧
      ∀ (n : Nat) (φ : BoolFormula (Bool ⊕ (Fin n × Bool))),
        BoolFormula.size φ ≤ (n + 1) ^ a →
        4 ^ BoolFormula.height φ ≤ (n + 1) ^ b →
        ∃ circuit : ThresholdCircuit n,
          circuit.depth ≤ d + 1 ∧
          circuit.size ≤ C * (n + 1) ^ K ∧
          ∀ valuation,
            circuit.eval valuation = true ↔
              BoolFormula.eval (literalValuation valuation) φ = true := by
  rcases circuit_family_for_literal_formulas_of_boundary hboundary with
    ⟨d, k, c, hc, hall⟩
  refine ⟨d, (a + b) * k, 2 * c * 133 ^ k, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (by norm_num) hc)
      (Nat.pow_pos (by norm_num))
  · intro n φ hsizeFormula hheightFormula
    rcases hall n φ with ⟨circuit, hdepth, hsize, hsem⟩
    have hproduct :
        BoolFormula.size φ * 4 ^ BoolFormula.height φ ≤
          (n + 1) ^ (a + b) := by
      calc
        BoolFormula.size φ * 4 ^ BoolFormula.height φ ≤
            (n + 1) ^ a * (n + 1) ^ b :=
          Nat.mul_le_mul hsizeFormula hheightFormula
        _ = (n + 1) ^ (a + b) := by rw [pow_add]
    have hpositive : 1 ≤ (n + 1) ^ (a + b) := by
      have hpos : 0 < (n + 1) ^ (a + b) :=
        Nat.pow_pos (by omega)
      omega
    have hscaled :
        112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ ≤
          112 * (n + 1) ^ (a + b) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 112 hproduct
    have hbase :
        20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 ≤
          133 * (n + 1) ^ (a + b) := by
      calc
        20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 ≤
            20 + 112 * (n + 1) ^ (a + b) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left hscaled 20) 1
        _ ≤ 133 * (n + 1) ^ (a + b) := by omega
    have hcoefficient :
        20 + 8 * BoolFormula.weightCoefficient φ + 1 ≤
          20 + 112 * BoolFormula.size φ * 4 ^ BoolFormula.height φ + 1 := by
      have hcoeff := BoolFormula.weightCoefficient_le φ
      calc
        20 + 8 * BoolFormula.weightCoefficient φ + 1 ≤
            20 + 8 *
              (14 * BoolFormula.size φ * 4 ^ BoolFormula.height φ) + 1 := by
                omega
        _ = 20 + 112 * BoolFormula.size φ *
              4 ^ BoolFormula.height φ + 1 := by ring
    have hpowers :
        (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ≤
          (133 * (n + 1) ^ (a + b)) ^ k :=
      Nat.pow_le_pow_left (hcoefficient.trans hbase) k
    refine ⟨circuit, hdepth, hsize.trans ?_, hsem⟩
    calc
      2 * c * (20 + 8 * BoolFormula.weightCoefficient φ + 1) ^ k ≤
          2 * c * (133 * (n + 1) ^ (a + b)) ^ k :=
        Nat.mul_le_mul_left (2 * c) hpowers
      _ = (2 * c * 133 ^ k) * (n + 1) ^ ((a + b) * k) := by
        rw [mul_pow, ← pow_mul]
        ring


end RV.Extensions.TC0Investigation.BoundaryVerification.Research20261124.Algebra

