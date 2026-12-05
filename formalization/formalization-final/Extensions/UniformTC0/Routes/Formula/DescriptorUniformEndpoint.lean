module

public import Extensions.UniformTC0.Routes.Formula.DescriptorCompiler
public import Extensions.UniformTC0.Routes.Formula.DescriptorSizeContract
public import Extensions.UniformTC0.Routes.Formula.DescriptorEdgeCorrect

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions Model Machines Totalization
noncomputable section
variable {S : Type} {m n : Nat} {σ : Vocabulary}

/-- Concrete descriptor queries agree with all eight compiler table cases.
The size restriction supplies the needed radix bound for every descended node. -/
theorem compiledCircuit_answers (D : Descriptor S m) (root : Nat → S)
    (depth k : Nat) (source : ThresholdCircuit n) (allowance : Nat)
    (hr : allowance+1 ≤ 2^D.exponent (root k))
    (hs : source.size ≤ allowance) (hd : source.depth ≤ depth)
    (H : SourceContract D n) (hrel : H.Related source (root k)) (q : LocalQuery) :
    (descriptorAnswers D root depth).atLevel k q =
      answerAt (compiledCircuit D root depth k source allowance hr hs hd) q := by
  let HB := H.bounded D allowance
  have hB : HB.Related source (root k) := ⟨hrel,hs,hr⟩
  apply descriptorAnswers_correct
  · exact compiledCircuit_gateCount D root depth k source allowance hr hs hd
  · exact (FixedDyadicCompiler.compileAt_output_val _ _ _ _ _ _ _).trans
      (outputAddress_correct D H hrel depth).symm
  · intro g test p
    change kindValue D test depth ⟨root k,g.val,p⟩ = kindMatches test
      ((FixedDyadicCompiler.compileAt _ _ hr depth source hs hd).kind g) p
    rw [FixedDyadicCompiler.compileAt_kind]
    exact kindValue_correct D H test depth hrel g.val p
  · intro p c
    change edgeValue D depth ⟨root k,p.val,c.val⟩ =
      (FixedDyadicCompiler.compileAt _ _ hr depth source hs hd).edge p c
    rw [FixedDyadicCompiler.compileAt_edge]
    exact edgeValue_correct D HB (H.bounded_arity D allowance) depth hB p.val c.val

/-- A source family with actual descriptor/root machines has both uniform
endpoints. No local-table machine or semantic oracle is assumed here. -/
theorem descriptorUniformEndpoints (D : Descriptor S m) (root : Nat → S)
    (source : (k : Nat) → ThresholdCircuit (Layout.width σ n k))
    (P : (k : Nat) → (Fin (Layout.width σ n k) → Bool) → Prop)
    (allowance : Nat → Nat) (depth a b : Nat)
    (hr : ∀ k, allowance k+1 ≤ 2^D.exponent (root k))
    (hs : ∀ k, (source k).size ≤ allowance k)
    (hd : ∀ k, (source k).depth ≤ depth)
    (H : (k : Nat) → SourceContract D (Layout.width σ n k))
    (hrel : ∀ k, (H k).Related (source k) (root k))
    (haffine : ∀ k, D.exponent (root k) = a+b*k)
    (hsemantic : ∀ k input, (source k).eval input = true ↔ P k input)
    (R : WordLinearWitness (NormalizedQueryGuard.encoding σ n) (nodeEncoding D.fields)
      (fun q => root q.1)) :
    InBinaryDirectConnectionUniformTC0 (widthLanguage (Layout.width σ n) P) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (widthLanguage (Layout.width σ n) P) := by
  let C := fun k => compiledCircuit D root depth k (source k) (allowance k) (hr k) (hs k) (hd k)
  apply normalizedUniformEndpoints C P depth (b*(depth+1)) (2^(a*(depth+1))) (by positivity)
  · intro k; exact compiledCircuit_wellFormed D root depth k _ _ _ _ _
  · intro k; exact compiledCircuit_depth D root depth k _ _ _ _ _
  · intro k
    rw [show (C k).gateCount = block D depth (root k) from
      compiledCircuit_gateCount D root depth k _ _ _ _ _]
    exact block_polynomial_bound D root a b depth haffine k
  · intro k input
    exact (compiledCircuit_accepts D root depth k _ _ _ _ _ input).trans (hsemantic k input)
  · exact descriptorWitnesses D σ n root R depth
  · intro k q
    exact compiledCircuit_answers D root depth k _ _ _ _ _ (H k) (hrel k) q

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
