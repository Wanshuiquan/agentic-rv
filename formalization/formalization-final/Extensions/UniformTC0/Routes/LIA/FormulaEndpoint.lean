module
public import Extensions.UniformTC0.Routes.LIA.FormulaDescriptor
public import Extensions.UniformTC0.Routes.Formula.PolynomialFamilyEndpoint
public import Extensions.UniformTC0.LIA.Normalized

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.FormulaEndpoint
open RV.Extensions Structured Machines
open RV.Extensions.UniformTC0.LIA
open Formula DescriptorFamily GuardedBinderFamily RefEnvironmentMachine PolynomialFamilyEndpoint
open ExplicitSlotSemantics FormulaDescriptor Model Totalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n : Nat}

/-- Total normalized integer validator, including denominator-one checks. -/
structure Validator (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) where
  family : Family (widthEncoding σ n) (Layout.width σ n) id
  depth : Nat
  budget : Nat → Nat
  polynomial : Arithmetic.PolyBound budget
  depth_le : ∀ k, (family.source k).depth ≤ depth
  size_le : ∀ k, (family.source k).size ≤ budget (Layout.capacity k)
  correct : ∀ k bits, (family.source k).eval bits = true ↔
    Layout.CanonicalPadding order bits ∧
      ∃ x : FixedInput σ n (Layout.capacity k),
        IntegerInput.IntegerValid x ∧ Layout.Represents order x bits

variable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)

def collapseResult (φ : EmbeddedFormula σ (Fin n)) : RQResult (φ.rename some) :=
  Classical.choice (symbolicPresburgerRQC (φ.rename some))

def evaluator (L : Leaves order n 0 1) (φ : EmbeddedFormula σ (Fin n)) :
    Family (widthEncoding σ n) (Layout.width σ n) id :=
  reindex (compile order 0 1 L (initialVars n) (collapseResult φ).output).family
    (initial σ n) (initialWidthWitness order n)

def total (L : Leaves order n 0 1) (V : Validator order n)
    (φ : EmbeddedFormula σ (Fin n)) :
    Family (widthEncoding σ n) (Layout.width σ n) id :=
  binary 2 (evaluator order L φ) V.family

theorem evaluator_correct (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (φ : EmbeddedFormula σ (Fin n)) (k : Nat)
    (x : FixedInput σ n (Layout.capacity k)) (hx : IntegerInput.IntegerValid x)
    (bits : Fin (Layout.width σ n k) → Bool) (hr : Layout.Represents order x bits) :
    ((evaluator order L φ).source k).eval bits = true ↔
      EmbeddedFormula.sat (IntegerInput.toIntDatabase x) (IntegerInput.intValuation x) φ := by
  have h := eval_compile order 0 1 L hL (collapseResult φ).output
    (collapseResult φ).onlyAdom (initialVars n) (initial σ n k) x hx bits hr
  change ((evaluator order L φ).source k).eval bits = true ↔ _ at h
  rw [(collapseResult φ).correct, EmbeddedFormula.sat_rename] at h
  exact h

theorem total_source (L : Leaves order n 0 1) (V : Validator order n)
    (φ : EmbeddedFormula σ (Fin n)) (k : Nat) :
    (total order L V φ).source k = ThresholdCircuit.and2
      ((evaluator order L φ).source k) (V.family.source k) := rfl

theorem total_correct (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : EmbeddedFormula σ (Fin n)) (k : Nat)
    (bits : Fin (Layout.width σ n k) → Bool) :
    ((total order L V φ).source k).eval bits = true ↔
      NormalizedIntegerAccepts order φ k bits := by
  rw [total_source,ThresholdCircuit.eval_and2,V.correct]
  constructor
  · rintro ⟨he,hp,x,hx,hr⟩
    exact ⟨hp,x,hx,hr,(evaluator_correct order L hL φ k x hx bits hr).mp he⟩
  · rintro ⟨hp,x,hx,hr,hs⟩
    exact ⟨(evaluator_correct order L hL φ k x hx bits hr).mpr hs,hp,x,hx,hr⟩

theorem total_level (L : Leaves order n 0 1) (V : Validator order n)
    (φ : EmbeddedFormula σ (Fin n)) (k : Nat) :
    (total order L V φ).descriptor.exponent ((total order L V φ).root k) = k := by
  have h := (compile order 0 1 L (initialVars n)
    (collapseResult φ).output).root_exponent (initial σ n k)
  simpa only [total,binary,evaluator,reindex,initial,DescriptorBinary.descriptor,
    Nat.zero_add,Nat.one_mul] using h

theorem language_eq (φ : EmbeddedFormula σ (Fin n)) :
    widthLanguage (Layout.width σ n) (NormalizedIntegerAccepts order φ) =
      NormalizedIntegerLanguage order φ := by
  funext bits
  apply propext
  simp only [widthLanguage,NormalizedIntegerAccepts,NormalizedIntegerLanguage]
  constructor
  · rintro ⟨k,input,he,hpad,x,hx,hrep,hsat⟩
    exact ⟨k,input,x,he,hpad,hx,hrep,hsat⟩
  · rintro ⟨k,input,x,he,hpad,hx,hrep,hsat⟩
    exact ⟨k,input,he,hpad,x,hx,hrep,hsat⟩

/-- Both unchanged normalized integer language endpoints, once the actual
integer leaf circuits and total validator are supplied. -/
theorem originalEndpoints (L : Leaves order n 0 1) (hL : Correct order 0 1 L)
    (V : Validator order n) (φ : EmbeddedFormula σ (Fin n)) :
    InBinaryDirectConnectionUniformTC0 (NormalizedIntegerLanguage order φ) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (NormalizedIntegerLanguage order φ) := by
  rw [← language_eq order φ]
  let F := compile order 0 1 L (initialVars n) (collapseResult φ).output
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
end RV.Extensions.UniformTC0.Routes.LIA.FormulaEndpoint
