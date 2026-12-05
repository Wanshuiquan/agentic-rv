module
public import Extensions.UniformTC0.Routes.Formula.PolynomialFormulaEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialTemporalEndpoint
open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine PolynomialFormulaDescriptor PolynomialFamilyEndpoint
open Model Totalization PolynomialFormulaEndpoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}
variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

/-- Collapse the translated temporal formula once, retaining the distinguished
query-time variable. Quantified arithmetic variables still range over reals. -/
def collapsed (φ : MFOLTL σ (Fin n)) : FOFormula σ (Option (Fin n)) :=
  Classical.choose (RQC.foCollapse σ (Option (Fin n)) (trans φ.val))

theorem collapsed_onlyAdom (φ : MFOLTL σ (Fin n)) : OnlyAdom (collapsed φ) :=
  (Classical.choose_spec (RQC.foCollapse σ (Option (Fin n)) (trans φ.val))).1

theorem collapsed_correct (φ : MFOLTL σ (Fin n)) (M : EventSequence σ)
    (ν : Fin n → ℝ) (t : ℝ) :
    TemporalFormula.sat M t ν φ.val ↔
      FOFormula.sat M 0 (extend ν t) (collapsed φ) := by
  have ht := translate_correct M φ.val some (none : Option (Fin n))
    ν (extend ν t) t 0 (fun _ => rfl) rfl
  exact ht.trans ((Classical.choose_spec
    (RQC.foCollapse σ (Option (Fin n)) (trans φ.val))).2 M (extend ν t))

def evaluator (L : Leaves order n 0 1) (φ : MFOLTL σ (Fin n)) :
    Family (widthEncoding σ n) (Layout.width σ n) id :=
  reindex (compile order 0 1 L (initialVars n) (collapsed φ)).family
    (initial σ n) (initialWidthWitness order n)

def total (L : Leaves order n 0 1) (V : Validator order n) (φ : MFOLTL σ (Fin n)) :
    Family (widthEncoding σ n) (Layout.width σ n) id :=
  binary 2 (evaluator order L φ) V.family

theorem evaluator_correct (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (φ : MFOLTL σ (Fin n)) (k : Nat) (bits : Fin (Layout.width σ n k) → Bool) :
    ((evaluator order L φ).source k).eval bits =
      (PolynomialStructuredLeaf.sourceTree order (collapsed φ)).eval
        (Layout.project order bits) := by
  have h := eval_compile order 0 1 L hL (collapsed φ)
    (initialVars n) (initial σ n k) bits
  simpa only [evaluator,reindex,referenceSource,initial,
    PolynomialStructuredLeaf.sourceTree,Layout.eval_projectedEvaluator] using h

theorem total_source (L : Leaves order n 0 1) (V : Validator order n)
    (φ : MFOLTL σ (Fin n)) (k : Nat) :
    (total order L V φ).source k = ThresholdCircuit.and2
      ((evaluator order L φ).source k) (V.family.source k) := rfl

theorem total_correct (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : MFOLTL σ (Fin n)) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) :
    ((total order L V φ).source k).eval bits = true ↔
      Layout.NormalizedAccepts order φ k bits := by
  rw [total_source,ThresholdCircuit.eval_and2,evaluator_correct order L hL,V.correct]
  simp only [Layout.ValidImage, Layout.NormalizedAccepts]
  constructor
  · rintro ⟨he, hp, x, hx, hr⟩
    refine ⟨hp,x,hx,hr,?_⟩
    rw [hr] at he
    exact (collapsed_correct φ (x.toEvent hx) x.realValuation x.queryTime).mpr
      ((PolynomialStructuredLeaf.eval_sourceTree_iff_sat order (collapsed φ)
        (collapsed_onlyAdom φ) x hx).mp he)
  · rintro ⟨hp,x,hx,hr,hs⟩
    refine ⟨?_,hp,x,hx,hr⟩
    rw [hr]
    exact (PolynomialStructuredLeaf.eval_sourceTree_iff_sat order (collapsed φ)
      (collapsed_onlyAdom φ) x hx).mpr
      ((collapsed_correct φ (x.toEvent hx) x.realValuation x.queryTime).mp hs)

theorem total_level (L : Leaves order n 0 1) (V : Validator order n)
    (φ : MFOLTL σ (Fin n)) (k : Nat) :
    (total order L V φ).descriptor.exponent ((total order L V φ).root k) = k := by
  have h := (compile order 0 1 L (initialVars n)
    (collapsed φ)).root_exponent (initial σ n k)
  simpa only [total,binary,evaluator,reindex,initial,DescriptorBinary.descriptor,
    Nat.zero_add,Nat.one_mul] using h

theorem language_eq (φ : MFOLTL σ (Fin n)) :
    widthLanguage (Layout.width σ n) (Layout.NormalizedAccepts order φ) =
      Layout.NormalizedNRALanguage order φ := by
  funext bits
  apply propext
  simp only [widthLanguage,Layout.NormalizedAccepts,Layout.NormalizedNRALanguage]
  constructor
  · rintro ⟨k,input,he,hpad,x,hx,hrep,hsat⟩
    exact ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
  · rintro ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
    exact ⟨k,input,he,hpad,x,hx,hrep,hsat⟩

/-- Connection of the actual formula compiler to both original normalized
MFOLTL endpoints. The concrete leaves and validator remain explicit premises. -/
theorem originalEndpoints (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : MFOLTL σ (Fin n)) :
    InBinaryDirectConnectionUniformTC0 (Layout.NormalizedNRALanguage order φ) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (Layout.NormalizedNRALanguage order φ) := by
  rw [← language_eq order φ]
  let F := compile order 0 1 L (initialVars n) (collapsed φ)
  apply PolynomialFamilyEndpoint.uniformEndpoints (total order L V φ)
    (total_level order L V φ) (F.depth+V.depth+1)
    (fun N => 1+F.budget N+V.budget N)
    (Arithmetic.PolyBound.add (Arithmetic.PolyBound.one_add F.polynomial) V.polynomial)
  · intro k
    rw [total_source]
    apply (ThresholdCircuit.depth_and2_le _ _).trans
    have hf := F.depth_le (initial σ n k)
    have hv := V.depth_le k
    change ((evaluator order L φ).source k).depth ≤ F.depth at hf
    omega
  · intro k
    rw [total_source,ThresholdCircuit.size_and2]
    have hf := F.size_le (initial σ n k)
    have hv := V.size_le k
    change ((evaluator order L φ).source k).size ≤ F.budget (Layout.capacity k) at hf
    omega
  · exact total_correct order L hL V φ

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialTemporalEndpoint
