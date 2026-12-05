module

public import Extensions.UniformTC0.Routes.Formula.TreeCompilerBounds
public import Extensions.UniformTC0.Routes.Totalization.Endpoint
public import Extensions.UniformTC0.NRA.FONormalized

@[expose] public section

/-!
# Indexed circuits for normalized real first-order languages

This file translates the already checked normalized real-FO tree family to the
indexed-DAG model.  The translation of each supplied tree is constructive.
The source theorem presents its family existentially, so the assembled
length-indexed family below uses noncomputable choice and proves only indexed
**nonuniform** TC0.  No direct-connection uniformity claim is made here.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization

noncomputable section

/-- Indexed-DAG version of a polynomial, fixed-depth family on a sequence of
input widths. -/
def IndexedWidthFamilyTC0 (width : Nat → Nat)
    (P : (k : Nat) → (Fin (width k) → Bool) → Prop) : Prop :=
  ∃ d e c : Nat, 0 < c ∧ ∀ k, ∃ C : IndexedCircuit (width k),
    C.WellFormed ∧ C.DepthAtMost d ∧
      C.gateCount ≤ c * (width k + 1) ^ e ∧
      ∀ input, C.Accepts input ↔ P k input

/-- Explicit tree-to-indexed translation preserves a width family's semantics
and changes only its fixed polynomial constants. -/
theorem indexedWidthFamily_of_tree {width : Nat → Nat}
    {P : (k : Nat) → (Fin (width k) → Bool) → Prop}
    (h : WidthFamilyTC0 width P) : IndexedWidthFamilyTC0 width P := by
  obtain ⟨d, e, c, hc, hfamily⟩ := h
  let q := 2 * d + 1
  refine ⟨d, e * q, (c + 1) ^ q, pow_pos (by omega) q, ?_⟩
  intro k
  obtain ⟨T, hdT, hsT, hcorrect⟩ := hfamily k
  refine ⟨(TreeCompiler.compile T).toCircuit,
    TreeCompiler.compile_wellFormed T,
    Composition.depthAtMost_mono _ (TreeCompiler.compile_depthAtMost T) hdT,
    ?_, ?_⟩
  · have hp : 1 ≤ (width k + 1) ^ e :=
      Nat.one_le_pow e (width k + 1) (by omega)
    have hbase : T.size + 1 ≤ (c + 1) * (width k + 1) ^ e := by
      calc
        T.size + 1 ≤ c * (width k + 1) ^ e + 1 :=
          Nat.add_le_add_right hsT 1
        _ ≤ c * (width k + 1) ^ e + (width k + 1) ^ e :=
          Nat.add_le_add_left hp _
        _ = (c + 1) * (width k + 1) ^ e := by ring
    calc
      (TreeCompiler.compile T).toCircuit.gateCount ≤ (T.size + 1) ^ q :=
        TreeCompiler.compile_gateCount_le_pow T d hdT
      _ ≤ ((c + 1) * (width k + 1) ^ e) ^ q :=
        Nat.pow_le_pow_left hbase q
      _ = (c + 1) ^ q * (width k + 1) ^ (e * q) := by
        rw [mul_pow, ← pow_mul]
  · intro input
    exact (TreeCompiler.accepts_compile T input).trans (hcorrect input)

/-- Every normalized arbitrary real-FO formula has an unconditional indexed
family at the represented widths. -/
theorem normalizedFOIndexedWidthFamilyTC0 {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    IndexedWidthFamilyTC0 (Layout.width σ n) (NRA.NormalizedFOAccepts order φ) :=
  indexedWidthFamily_of_tree (NRA.normalizedFOWidthFamilyTC0 order φ)

/-- Select one circuit at each normalized width from the nonuniform existence
theorem.  This definition is intentionally named `nonuniform`: it is not a
local-description algorithm. -/
noncomputable def normalizedFONonuniformCircuits {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    (k : Nat) → IndexedCircuit (Layout.width σ n k) := fun k =>
  Classical.choose ((normalizedFOIndexedWidthFamilyTC0 order φ).choose_spec.choose_spec.choose_spec.2 k)

private theorem normalizedFONonuniformCircuits_spec {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    let C := normalizedFONonuniformCircuits order φ k
    C.WellFormed ∧
      C.DepthAtMost (normalizedFOIndexedWidthFamilyTC0 order φ).choose ∧
      C.gateCount ≤
        (normalizedFOIndexedWidthFamilyTC0 order φ).choose_spec.choose_spec.choose *
          (Layout.width σ n k + 1) ^
            (normalizedFOIndexedWidthFamilyTC0 order φ).choose_spec.choose ∧
      ∀ input, C.Accepts input ↔ NRA.NormalizedFOAccepts order φ k input := by
  exact Classical.choose_spec
    ((normalizedFOIndexedWidthFamilyTC0 order φ).choose_spec.choose_spec.choose_spec.2 k)


/-- Fixed depth extracted from the nonuniform normalized-FO existence theorem. -/
noncomputable def normalizedFONonuniformDepth {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) : Nat :=
  (normalizedFOIndexedWidthFamilyTC0 order φ).choose

/-- Fixed polynomial exponent extracted from the nonuniform normalized-FO
existence theorem. -/
noncomputable def normalizedFONonuniformExponent {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) : Nat :=
  (normalizedFOIndexedWidthFamilyTC0 order φ).choose_spec.choose

/-- Positive polynomial coefficient extracted from the same theorem. -/
noncomputable def normalizedFONonuniformCoefficient {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) : Nat :=
  (normalizedFOIndexedWidthFamilyTC0 order φ).choose_spec.choose_spec.choose

/-- The actual all-length indexed family: represented normalized widths use the
chosen compiled tree and every other length uses a false constant circuit. -/
noncomputable def normalizedFOTotalNonuniformFamily {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) : (N : Nat) → IndexedCircuit N :=
  selectFamily (Layout.width σ n) (normalizedLevel σ n)
    (normalizedFONonuniformCircuits order φ)

/-- Exact semantics of the named all-length family, including rejection of
lengths outside the normalized width image. -/
theorem normalizedFOTotalNonuniformFamily_accepts {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) (N : Nat) (input : Fin N → Bool) :
    (normalizedFOTotalNonuniformFamily order φ N).Accepts input ↔
      NRA.NormalizedFORealLanguage order φ (List.ofFn input) := by
  rw [normalizedFOTotalNonuniformFamily,
    selectFamily_correct (Layout.width σ n) (normalizedLevel σ n)
      (normalizedLevel_width σ n) (normalizedFONonuniformCircuits order φ)
      (NRA.NormalizedFOAccepts order φ)
      (fun k => (normalizedFONonuniformCircuits_spec order φ k).2.2.2) N input,
    widthLanguage_normalizedFO]

/-- The normalized real-FO language therefore has an indexed nonuniform
family on every bit length; off-layout lengths are rejected by the explicit
normalized-width selector. -/
theorem normalizedFO_inIndexedNonuniformTC0 {σ : Vocabulary} {n : Nat}
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (φ : FOFormula σ (Fin n)) :
    InIndexedNonuniformTC0 (NRA.NormalizedFORealLanguage order φ) := by
  let H := normalizedFOIndexedWidthFamilyTC0 order φ
  let d := H.choose
  let e := H.choose_spec.choose
  let c := H.choose_spec.choose_spec.choose
  have hc : 0 < c := H.choose_spec.choose_spec.choose_spec.1
  let circuits := normalizedFONonuniformCircuits order φ
  have hspec : ∀ k,
      (circuits k).WellFormed ∧ (circuits k).DepthAtMost d ∧
      (circuits k).gateCount ≤ c * (Layout.width σ n k + 1) ^ e ∧
      ∀ input, (circuits k).Accepts input ↔ NRA.NormalizedFOAccepts order φ k input := by
    intro k
    exact normalizedFONonuniformCircuits_spec order φ k
  rw [← widthLanguage_normalizedFO order φ]
  exact indexedTC0_of_widthFamily (Layout.width σ n)
    (normalizedLevel σ n) (normalizedLevel_width σ n) circuits
    (NRA.NormalizedFOAccepts order φ) d e c hc
    (fun k => (hspec k).1)
    (fun k => (hspec k).2.1)
    (fun k => (hspec k).2.2.1)
    (fun k => (hspec k).2.2.2)

end
end RV.Extensions.UniformTC0.Routes.Formula
