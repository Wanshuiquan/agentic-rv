module

public import Extensions.UniformTC0.Routes.Formula.TreeCompilerBounds
public import Extensions.UniformTC0.Routes.Composition.Depth
public import Extensions.Structured.Completion

@[expose] public section

/-!
# Indexed real-FO families from the checked tree families

This is an unconditional indexed nonuniform endpoint.  The translation is
explicit once a tree is supplied.  Selecting one member of an existential
nonuniform tree family remains nonuniform and is not presented as a local
uniformity algorithm.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.Structured

noncomputable section

/-- Indexed-DAG counterpart of `StructuredAdomFODataTC0Statement`. -/
def IndexedStructuredAdomFODataTC0Statement (σ : Vocabulary)
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Prop :=
  ∀ (n : Nat) (ψ : FOFormula σ (Option (Fin n))), OnlyAdom ψ →
    ∃ d k c : Nat, 0 < c ∧
      ∀ N : Nat, ∃ C : IndexedCircuit (Fintype.card (Wire σ n N)),
        C.WellFormed ∧ C.DepthAtMost d ∧
        C.gateCount ≤ c * (Fintype.card (Wire σ n N) + 1) ^ k ∧
        ∀ (x : FixedInput σ n N) (h : x.Valid),
          C.Accepts (x.bits order) ↔
            FOFormula.sat (x.toEvent h) 0
              (extend x.realValuation x.queryTime) ψ

/-- A fixed-depth polynomial tree family translates to an indexed family with
an explicit fixed polynomial exponent. -/
theorem indexedStructuredAdomFO_of_tree
    {σ : Vocabulary} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (h : StructuredAdomFODataTC0Statement σ order) :
    IndexedStructuredAdomFODataTC0Statement σ order := by
  intro n ψ hψ
  obtain ⟨d, k, c, hc, hfamily⟩ := h n ψ hψ
  let q := 2 * d + 1
  refine ⟨d, k * q, (c + 1) ^ q, pow_pos (by omega) q, ?_⟩
  intro N
  obtain ⟨T, hdT, hsT, hT⟩ := hfamily N
  refine ⟨(TreeCompiler.compile T).toCircuit,
    TreeCompiler.compile_wellFormed T,
    Composition.depthAtMost_mono _ (TreeCompiler.compile_depthAtMost T) hdT,
    ?_, ?_⟩
  · let W := Fintype.card (Wire σ n N)
    have hp : 1 ≤ (W + 1) ^ k := Nat.one_le_pow k (W + 1) (by omega)
    have hbase : T.size + 1 ≤ (c + 1) * (W + 1) ^ k := by
      change T.size + 1 ≤ _
      nlinarith
    calc
      (TreeCompiler.compile T).toCircuit.gateCount ≤
          (T.size + 1) ^ q :=
        TreeCompiler.compile_gateCount_le_pow T d hdT
      _ ≤ ((c + 1) * (W + 1) ^ k) ^ q :=
        Nat.pow_le_pow_left hbase q
      _ = (c + 1) ^ q * (W + 1) ^ (k * q) := by
        rw [mul_pow, ← pow_mul]
  · intro x hx
    exact (TreeCompiler.accepts_compile T (x.bits order)).trans (hT x hx)

/-- The existing real arithmetic/database construction therefore supplies an
unconditional indexed-DAG active-domain FO family. -/
theorem indexedStructuredAdomFODataTC0
    {σ : Vocabulary} (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    IndexedStructuredAdomFODataTC0Statement σ order :=
  indexedStructuredAdomFO_of_tree order (structuredAdomFODataTC0 order)

end
end RV.Extensions.UniformTC0.Routes.Formula
