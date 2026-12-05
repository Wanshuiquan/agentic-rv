module

public import Extensions.UniformTC0.Model.RandomAccess.Bridge
public import Extensions.UniformTC0.Model.RandomAccess.CanonicalQueryComplete
public import Extensions.UniformTC0.Model.RandomAccess.TotalQueryUniformity

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RV.Extensions.UniformTC0.Model.RandomAccess

open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Machines

/-- Fixed-language TC0 with an actual standard random-access multitape
DLOGTIME direct-connection machine. The machine decides every raw query word,
rejects malformed encodings, and runs in linear query-word time. The logarithmic
data-length clock applies on the polynomial label range induced by the same
size coefficient and exponent carried by the family. -/
def InStandardDLogTimeUniformTC0 (L : List Bool → Prop) : Prop :=
  ∃ family : (n : Nat) → IndexedCircuit n,
    ∃ depth exponent coefficient : Nat,
      0 < coefficient ∧
      TotalLinearDirectConnection (localAnswer family) ∧
      IsStandardDLogTimeUniform family (coefficient + 1) (exponent + 1) ∧
      (∀ n, (family n).WellFormed) ∧
      (∀ n, (family n).DepthAtMost depth) ∧
      (∀ n, (family n).gateCount ≤ coefficient * (n + 1) ^ exponent) ∧
      ∀ n (input : Fin n → Bool),
        (family n).Accepts input ↔ L (List.ofFn input)

/-- Packaging theorem for every explicitly constructed Boolean local-query
machine.  It retains the circuit family and all of its semantic, depth, and
size proofs, while replacing the internal timed convention by the compiled
standard random-access machine. -/
theorem BoolLinearWitness.inStandardDLogTimeUniformTC0
    {L : List Bool → Prop} (family : (n : Nat) → IndexedCircuit n)
    (depth exponent coefficient : Nat) (hcoefficient : 0 < coefficient)
    (hwellFormed : ∀ n, (family n).WellFormed)
    (hdepth : ∀ n, (family n).DepthAtMost depth)
    (hsize : ∀ n, (family n).gateCount ≤ coefficient * (n + 1) ^ exponent)
    (hcorrect : ∀ n (input : Fin n → Bool),
      (family n).Accepts input ↔ L (List.ofFn input))
    (W : BoolLinearWitness LocalQuery.encode (localAnswer family)) :
    InStandardDLogTimeUniformTC0 L := by
  have valid : BoolLinearWitness (id : List Bool → List Bool)
      (fun word => @decide (CanonicalQueryWord word) (Classical.propDecidable _)) :=
    CanonicalQuery.validWitness.congr (by intro word; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, CanonicalQueryWord])
  have raw := totalQueryWitness_standard valid W
  refine ⟨family, depth, exponent, coefficient, hcoefficient, raw, ?_,
    hwellFormed, hdepth, hsize, hcorrect⟩
  exact raw.standardDLogTime CanonicalQuery.encode_injective
    (coefficient + 1) (exponent + 1)

/-- The standard statement still forgets to the indexed nonuniform TC0
statement without changing its circuit family. -/
theorem InStandardDLogTimeUniformTC0.toIndexedNonuniform
    {L : List Bool → Prop} (h : InStandardDLogTimeUniformTC0 L) :
    InIndexedNonuniformTC0 L := by
  rcases h with ⟨family, depth, exponent, coefficient, hcoefficient, _, _,
    hwellFormed, hdepth, hsize, hcorrect⟩
  exact ⟨family, depth, exponent, coefficient, hcoefficient,
    hwellFormed, hdepth, hsize, hcorrect⟩

end RV.Extensions.UniformTC0.Model.RandomAccess
