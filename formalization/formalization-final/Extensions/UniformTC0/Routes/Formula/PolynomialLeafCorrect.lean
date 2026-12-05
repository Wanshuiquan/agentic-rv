module
public import Extensions.UniformTC0.Routes.Formula.PolynomialLeafFamily
public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitBounds

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.PolynomialLeafFamily
open RV.Extensions Structured Machines Arithmetic ThresholdCircuit
open RefEnvironmentMachine RefEnvironmentCarrier DescriptorFamily ExplicitOccurrenceSlots
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Vocabulary} {n v : Nat} {V : Type}

/-- Total bit addressing; padding is false at every recursive arithmetic node. -/
def component {w : Nat} (p : PolynomialSource.Packed w) (part : Fin 3) (j : Nat) :
    ThresholdCircuit w :=
  if part.val = 0 then
    if h : j < p.positiveWidth then p.bundle.positive.bit ⟨j,h⟩ else .const false
  else if part.val = 1 then
    if h : j < p.negativeWidth then p.bundle.negative.bit ⟨j,h⟩ else .const false
  else if h : j < p.denominatorWidth then p.bundle.denominator.bit ⟨j,h⟩ else .const false

@[simp] theorem binary2_eval {X I : Type} {ix : X → List Bool} {width : I → Nat}
    {index : X → I} (F G : Family ix width index) (q : X) (bits : Fin (width (index q)) → Bool) :
    ((binary 2 F G).source q).eval bits = true ↔
      (F.source q).eval bits = true ∧ (G.source q).eval bits = true :=
  eval_and2 bits _ _

@[simp] theorem neg_eval {X I : Type} {ix : X → List Bool} {width : I → Nat}
    {index : X → I} (F : Family ix width index) (q : X) (bits : Fin (width (index q)) → Bool) :
    ((DescriptorFamily.neg F).source q).eval bits = true ↔ (F.source q).eval bits = false := by
  simp only [DescriptorFamily.neg,ThresholdCircuit.eval,Bool.not_eq_true']

 theorem variableBit_eval (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (x : V) (part : Fin 3) (q : Query σ n V)
    (bits : Fin (Layout.width σ n q.1.level) → Bool) :
    ((variableBit order vars a b x part).source q).eval bits =
      (component (PolynomialSource.ofValueRef (q.1.value x)) part q.2).eval
        (Layout.project order bits) := by
  have hb (F G : Family (rawEncoding order vars) (Layout.width σ n)
      (fun q : Query σ n V => q.1.level)) := binary2_eval F G q bits
  have hn (F : Family (rawEncoding order vars) (Layout.width σ n)
      (fun q : Query σ n V => q.1.level)) := neg_eval F q bits
  have hr (part : Fin 3) := rawBit_eval order vars a b x part q bits
  apply Bool.eq_iff_iff.mpr
  fin_cases part <;> by_cases h : q.2 < Layout.capacity q.1.level
  all_goals simp only [Layout.capacity] at h
  all_goals simp only [variableBit]
  all_goals norm_num only
  all_goals simp only [hb,hn,hr]
  all_goals simp [hb,hn,hr,predicateFamily,bit,chosen,component,
    PolynomialSource.ofValueRef,PolynomialSource.ofSignedBits,
    RationalBundle.Bundle.ofSignedBits,SignedRationalSource.ofValueRef,
    DyadicExplicitMultiplication.operandWidth,Layout.capacity,h,ThresholdCircuit.eval]

 theorem constantBit_eval (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (vars : Fin v ≃ V)
    (a b : Nat) (r : ℚ) (part : Fin 3) (q : Query σ n V)
    (bits : Fin (Layout.width σ n q.1.level) → Bool) :
    ((constantBit order vars a b r part).source q).eval bits =
      (component (PolynomialSource.constant (Layout.width σ n q.1.level) r) part q.2).eval bits := by
  apply Bool.eq_iff_iff.mpr
  fin_cases part <;> by_cases h : q.2 < 2^PolynomialSource.constantExponent r
  all_goals simp [constantBit,predicateFamily,fixedTableValue,h,component,
    PolynomialSource.constant,PolynomialSource.ofSignedBits,PolynomialSource.constantBits,
    RationalBundle.Bundle.ofSignedBits,DyadicExplicitMultiplication.operandWidth,
    ThresholdCircuit.eval_and2,ThresholdCircuit.eval]

end
end RV.Extensions.UniformTC0.Routes.Formula.PolynomialLeafFamily
