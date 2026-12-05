module

public import Extensions.UniformTC0.Routes.Machines.NormalizedQueryTable
public import Extensions.UniformTC0.Routes.Totalization.Endpoint
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Totalization
open Model Machines

/-- The actual complete table machine, specialized to a supplied family whose
normalized case descriptors have already been proved correct. -/
noncomputable def normalizedFamilyWitness {σ : Vocabulary} {n : Nat}
    {a : NormalizedQueryTable.Answers}
    (circuits : (k : Nat) → IndexedCircuit (Layout.width σ n k))
    (W : NormalizedQueryTable.Witnesses σ n a)
    (correct : ∀ k q, a.atLevel k q = answerAt (circuits k) q) :
    BoolLinearWitness LocalQuery.encode
      (localAnswer (selectFamily (Layout.width σ n) (normalizedLevel σ n) circuits)) :=
  W.full.congr (by
    intro q
    rw [NormalizedQueryTable.Answers.total_eq, localAnswer_selectFamily, correct])

/-- Export the same concrete family and query machine to both the internal
binary convention and the proved standard random-access DLOGTIME model.
Every numeric case machine is a required argument, not an existence oracle. -/
theorem normalizedUniformEndpoints {σ : Vocabulary} {n : Nat}
    {a : NormalizedQueryTable.Answers}
    (circuits : (k : Nat) → IndexedCircuit (Layout.width σ n k))
    (P : (k : Nat) → (Fin (Layout.width σ n k) → Bool) → Prop)
    (depth exponent coefficient : Nat) (hc : 0 < coefficient)
    (hw : ∀ k, (circuits k).WellFormed)
    (hd : ∀ k, (circuits k).DepthAtMost depth)
    (hs : ∀ k, (circuits k).gateCount ≤ coefficient * (Layout.width σ n k + 1)^exponent)
    (hsemantic : ∀ k input, (circuits k).Accepts input ↔ P k input)
    (W : NormalizedQueryTable.Witnesses σ n a)
    (hqueries : ∀ k q, a.atLevel k q = answerAt (circuits k) q) :
    InBinaryDirectConnectionUniformTC0 (widthLanguage (Layout.width σ n) P) ∧
    RandomAccess.InStandardDLogTimeUniformTC0 (widthLanguage (Layout.width σ n) P) := by
  let family := selectFamily (Layout.width σ n) (normalizedLevel σ n) circuits
  let full := normalizedFamilyWitness circuits W hqueries
  have hwell : ∀ N, (family N).WellFormed :=
    selectFamily_wellFormed _ _ circuits hw
  have hdepth : ∀ N, (family N).DepthAtMost depth :=
    selectFamily_depth _ _ circuits depth hd
  have hsize : ∀ N, (family N).gateCount ≤ coefficient * (N+1)^exponent :=
    selectFamily_size _ _ circuits coefficient exponent hc hs
  have hcorrect : ∀ N (input : Fin N → Bool),
      (family N).Accepts input ↔ widthLanguage (Layout.width σ n) P (List.ofFn input) :=
    selectFamily_correct _ _ (normalizedLevel_width σ n) circuits P hsemantic
  constructor
  · exact ⟨family, full.computableInLinearQueryTime, depth, exponent, coefficient,
      hc, hwell, hdepth, hsize, hcorrect⟩
  · exact RandomAccess.BoolLinearWitness.inStandardDLogTimeUniformTC0
      family depth exponent coefficient hc hwell hdepth hsize hcorrect full

end RV.Extensions.UniformTC0.Routes.Totalization
