module

public import Extensions.UniformTC0.Routes.Formula.DyadicTreeCompilerBounds
public import Extensions.Structured.Completion

@[expose] public section

/-!
# Concrete real active-domain FO instance of the dyadic compiler

This file instantiates the power-of-two layout with the repository's actual
arithmetic, relation, time, data, and active-domain leaf constructors.  There
is no semantic input port and no choice of a circuit at each capacity.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula.DyadicStructuredFO

open Model
open RV.Extensions
open RV.Extensions.Structured

noncomputable section

/-- The explicit old tree built from `structuredLeaf` and finite expansion. -/
def sourceTree {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    ThresholdCircuit (Fintype.card (Wire σ n N)) :=
  compileFO (concreteFOLeafFamily ψ hψ) N

/-- Its fixed power-of-two indexed layout. -/
def circuit {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    IndexedCircuit (Fintype.card (Wire σ n N)) :=
  (DyadicTreeCompiler.compile (sourceTree ψ hψ N)).toCircuit

@[simp] theorem circuit_wellFormed {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    (circuit ψ hψ N).WellFormed :=
  DyadicTreeCompiler.compile_wellFormed (sourceTree ψ hψ N)

/-- Exact real semantics on every valid physical fixed input. -/
theorem circuit_accepts_iff_sat {σ : Vocabulary} {n N : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ)
    (x : FixedInput σ n N) (hx : x.Valid) :
    (circuit ψ hψ N).Accepts x.wireBits ↔
      FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) ψ := by
  rw [circuit, DyadicTreeCompiler.accepts_compile]
  exact eval_compileFO hψ (concreteFOLeafFamily ψ hψ) x hx

/-- The indexed depth is bounded by the explicit source tree depth. -/
theorem circuit_depthAtMost {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    (circuit ψ hψ N).DepthAtMost (sourceTree ψ hψ N).depth :=
  DyadicTreeCompiler.compile_depthAtMost (sourceTree ψ hψ N)

/-- Exact dyadic gate-count bound for the concrete source tree. -/
theorem circuit_gateCount_le {σ : Vocabulary} {n : Nat}
    (ψ : FOFormula σ (Option (Fin n))) (hψ : OnlyAdom ψ) (N : Nat) :
    (circuit ψ hψ N).gateCount ≤
      2 ^ ((sourceTree ψ hψ N).depth + 1) *
        ((sourceTree ψ hψ N).size + 1) ^ ((sourceTree ψ hψ N).depth + 1) :=
  DyadicTreeCompiler.compile_gateCount_le_polynomial (sourceTree ψ hψ N)

end
end RV.Extensions.UniformTC0.Routes.Formula.DyadicStructuredFO
