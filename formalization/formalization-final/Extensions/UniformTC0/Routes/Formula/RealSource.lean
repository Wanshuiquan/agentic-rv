module

public import Extensions.UniformTC0.Routes.Formula.RealCompletion
public import Extensions.Structured.Occurrences

@[expose] public section

/-!
# Fixed-input source semantics for the real indexed compiler

The occurrence enumeration is the concrete finite active domain of a valid
`FixedInput`.  The only remaining boundary is an indexed circuit for each real
arithmetic/database leaf on the chosen original input coordinates.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.Structured

noncomputable section

namespace RealEmbeddedCompiler

variable {σ : Vocabulary} {fv N inputArity g : Nat}

/-- The source formula compiled with the physical occurrence slots and the
fixed query/free-variable reference environment. -/
def compileFixed (hg : 0 < g)
    (leaf : IndexedAtom σ (ValueRef σ fv N) (occurrenceCapacity σ N) →
      GateBlock inputArity g)
    (ψ : FOFormula σ (Option (Fin fv))) :
    GateBlock inputArity (circuitSize g (occurrenceCapacity σ N) ψ) :=
  compile hg leaf (occurrenceSlot (σ := σ) (n := fv) (N := N)) ψ
    (environmentRef (σ := σ) (N := N))

/-- Exact real source semantics on every valid fixed input.  In particular,
all polynomial atoms are interpreted over `ℝ`, through `x.refValue`. -/
theorem accepts_compileFixed_iff_sat
    (hg : 0 < g)
    (leaf : IndexedAtom σ (ValueRef σ fv N) (occurrenceCapacity σ N) →
      GateBlock inputArity g)
    (ψ : FOFormula σ (Option (Fin fv))) (hψ : OnlyAdom ψ)
    (input : Fin inputArity → Bool) (x : FixedInput σ fv N) (hx : x.Valid)
    (hleaf : ∀ a, (leaf a).toCircuit.evaluation input (leaf a).output = true ↔
      IndexedAtom.Holds (x.toEvent hx) x.refValue
        (occurrenceSlotActive x) a) :
    (compileFixed hg leaf ψ).toCircuit.Accepts input ↔
      FOFormula.sat (x.toEvent hx) 0
        (extend x.realValuation x.queryTime) ψ := by
  rw [compileFixed, accepts_compile_iff_sat hg leaf
    (occurrenceSlot (σ := σ) (n := fv) (N := N)) input
    (x.toEvent hx) x.refValue (occurrenceSlotActive x)
    (x.coversActiveDomain hx) hleaf hψ
    (environmentRef (σ := σ) (N := N))]
  have henv : (fun v => x.refValue (environmentRef (σ := σ) (N := N) v)) =
      extend x.realValuation x.queryTime := by
    funext v
    exact FixedInput.refValue_environmentRef x v
  rw [henv]

/-- The fixed source compiler is well formed whenever every concrete leaf is. -/
theorem compileFixed_wellFormed
    (hg : 0 < g)
    (leaf : IndexedAtom σ (ValueRef σ fv N) (occurrenceCapacity σ N) →
      GateBlock inputArity g)
    (ψ : FOFormula σ (Option (Fin fv))) (hψ : OnlyAdom ψ)
    (hleaf : ∀ a, (leaf a).toCircuit.WellFormed) :
    (compileFixed hg leaf ψ).toCircuit.WellFormed := by
  exact compile_wellFormed hg leaf
    (occurrenceSlot (σ := σ) (n := fv) (N := N)) hleaf hψ
    (environmentRef (σ := σ) (N := N))

/-- Formula composition adds only the fixed expansion depth to leaf depth. -/
theorem compileFixed_depthAtMost
    (hg : 0 < g)
    (leaf : IndexedAtom σ (ValueRef σ fv N) (occurrenceCapacity σ N) →
      GateBlock inputArity g)
    (ψ : FOFormula σ (Option (Fin fv))) (hψ : OnlyAdom ψ)
    (d : Nat) (hleaf : ∀ a, (leaf a).toCircuit.DepthAtMost d) :
    (compileFixed hg leaf ψ).toCircuit.DepthAtMost
      (d + FiniteExpansion.expansionDepth ψ) := by
  exact compile_depthAtMost hg leaf
    (occurrenceSlot (σ := σ) (n := fv) (N := N)) d hleaf hψ
    (environmentRef (σ := σ) (N := N))

/-- Its gate count is polynomial in occurrence capacity with an exponent fixed
solely by the source formula. -/
theorem compileFixed_gateCount_le
    (hg : 0 < g)
    (leaf : IndexedAtom σ (ValueRef σ fv N) (occurrenceCapacity σ N) →
      GateBlock inputArity g)
    (ψ : FOFormula σ (Option (Fin fv))) (hψ : OnlyAdom ψ) :
    (compileFixed hg leaf ψ).toCircuit.gateCount ≤
      (occurrenceCapacity σ N + 4) ^
          (FiniteExpansion.expansionDepth ψ + 1) * g := by
  exact circuitSize_le_polynomial hg
    (occurrenceSlot (σ := σ) (n := fv) (N := N)) hψ
    (environmentRef (σ := σ) (N := N))

end RealEmbeddedCompiler

end
end RV.Extensions.UniformTC0.Routes.Formula
