module
public import Extensions.UniformTC0.Routes.Formula.PolynomialFormulaDescriptor
public import Extensions.UniformTC0.Routes.Formula.PolynomialFamilyEndpoint
public import Extensions.UniformTC0.Routes.Formula.PolynomialNormalizedFO

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialFormulaEndpoint
open RV.Extensions Structured Machines DescriptorFamily GuardedBinderFamily
open RefEnvironmentMachine PolynomialFormulaDescriptor PolynomialFamilyEndpoint
open Model Totalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}

/-- Actual normalized legality family. This interface is instantiated by the
padding, rational-cell and database consistency descriptor assembly. -/
structure Validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) where
  family : Family (widthEncoding σ n) (Layout.width σ n) id
  depth : Nat
  budget : Nat → Nat
  polynomial : Arithmetic.PolyBound budget
  depth_le : ∀ k, (family.source k).depth ≤ depth
  size_le : ∀ k, (family.source k).size ≤ budget (Layout.capacity k)
  correct : ∀ k bits, (family.source k).eval bits = true ↔ Layout.ValidImage order bits

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

def evaluator (L : Leaves order n 0 1) (φ : FOFormula σ (Fin n)) :
    Family (widthEncoding σ n) (Layout.width σ n) id :=
  reindex (compile order 0 1 L (initialVars n) (PolynomialNormalizedFO.collapsed φ)).family
    (initial σ n) (initialWidthWitness order n)

def total (L : Leaves order n 0 1) (V : Validator order n) (φ : FOFormula σ (Fin n)) :
    Family (widthEncoding σ n) (Layout.width σ n) id :=
  binary 2 (evaluator order L φ) V.family

 theorem evaluator_correct (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (φ : FOFormula σ (Fin n)) (k : Nat) (bits : Fin (Layout.width σ n k) → Bool) :
    ((evaluator order L φ).source k).eval bits =
      (PolynomialNormalizedFO.evaluatorTree order φ k).eval bits := by
  have h := eval_compile order 0 1 L hL (PolynomialNormalizedFO.collapsed φ)
    (initialVars n) (initial σ n k) bits
  simpa only [evaluator,reindex,referenceSource,initial,
    PolynomialNormalizedFO.evaluatorTree,PolynomialStructuredLeaf.sourceTree,
    Layout.eval_projectedEvaluator] using h

 theorem total_source (L : Leaves order n 0 1) (V : Validator order n)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (total order L V φ).source k = ThresholdCircuit.and2
      ((evaluator order L φ).source k) (V.family.source k) := rfl

 theorem total_correct (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : FOFormula σ (Fin n)) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) :
    ((total order L V φ).source k).eval bits = true ↔
      NRA.NormalizedFOAccepts order φ k bits := by
  rw [total_source,ThresholdCircuit.eval_and2,evaluator_correct order L hL,V.correct]
  have h := PolynomialNormalizedFO.circuit_accepts_iff order φ k bits
  rw [PolynomialNormalizedFO.circuit,DyadicTreeCompiler.accepts_compile,
    PolynomialNormalizedFO.totalTree,ThresholdCircuit.eval_and2,
    PolynomialNormalizedFO.eval_validatorTree] at h
  exact and_comm.trans h

 theorem total_level (L : Leaves order n 0 1) (V : Validator order n)
    (φ : FOFormula σ (Fin n)) (k : Nat) :
    (total order L V φ).descriptor.exponent ((total order L V φ).root k) = k := by
  have h := (compile order 0 1 L (initialVars n)
    (PolynomialNormalizedFO.collapsed φ)).root_exponent (initial σ n k)
  simpa only [total,binary,evaluator,reindex,initial,DescriptorBinary.descriptor,Nat.zero_add,Nat.one_mul] using h

 theorem uniformEndpoints (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : FOFormula σ (Fin n)) :
    InBinaryDirectConnectionUniformTC0
      (widthLanguage (Layout.width σ n) (NRA.NormalizedFOAccepts order φ)) ∧
    RandomAccess.InStandardDLogTimeUniformTC0
      (widthLanguage (Layout.width σ n) (NRA.NormalizedFOAccepts order φ)) := by
  let F := compile order 0 1 L (initialVars n) (PolynomialNormalizedFO.collapsed φ)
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

 theorem language_eq (φ : FOFormula σ (Fin n)) :
    widthLanguage (Layout.width σ n) (NRA.NormalizedFOAccepts order φ) =
      NRA.NormalizedFORealLanguage order φ := by
  funext bits
  apply propext
  simp only [widthLanguage,NRA.NormalizedFOAccepts,NRA.NormalizedFORealLanguage]
  constructor
  · rintro ⟨k,input,he,hpad,x,hx,hrep,hsat⟩
    exact ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
  · rintro ⟨k,input,x,hx,he,hpad,hrep,hsat⟩
    exact ⟨k,input,he,hpad,x,hx,hrep,hsat⟩

/-- Both original normalized FO endpoints, conditional only on concrete leaf
and validator implementations. This is not the closed uniform NRA theorem. -/
theorem originalEndpoints (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : FOFormula σ (Fin n)) :
    InBinaryDirectConnectionUniformTC0 (NRA.NormalizedFORealLanguage order φ) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (NRA.NormalizedFORealLanguage order φ) := by
  simpa only [language_eq] using uniformEndpoints order L hL V φ

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialFormulaEndpoint
