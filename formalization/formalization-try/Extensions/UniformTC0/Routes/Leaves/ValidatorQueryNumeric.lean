module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorQueryDescriptor
public import Extensions.UniformTC0.Routes.Machines.LayoutMask
public import Extensions.UniformTC0.Routes.Machines.RecordProjectionComplete
public import Extensions.UniformTC0.Routes.Machines.NumericQueries

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorQueryNumeric

open Model Machines
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Leaves

noncomputable section

/-- The constant part of the validator's affine radix exponent. -/
def exponentOffset (σ : Vocabulary) (n : Nat) : Nat :=
  Nat.log 2 ((ValidatorQueryDescriptor.sizeBounds σ n).coefficient + 1) + 1 +
    (ValidatorQueryDescriptor.sizeBounds σ n).exponent

/-- Generate the actual validator radix from the serialized normalized width.
The transducer is `PowerAffine`; no size polynomial or logarithm is evaluated
at query time. -/
def radixFromWidth (σ : Vocabulary) (n : Nat) :
    WordLinearWitness
      (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat (ValidatorQueryDescriptor.radix σ n) := by
  let e := (ValidatorQueryDescriptor.sizeBounds σ n).exponent
  exact (Machines.LayoutMask.affine σ n e (exponentOffset σ n)).outputCongr
    Computability.encodeNat (ValidatorQueryDescriptor.radix σ n) (by
      intro k
      simp only [ValidatorQueryDescriptor.radix,
        ValidatorQueryDescriptor.radixExponent, exponentOffset]
      congr 2
      dsimp [e]
      rw [Nat.mul_succ]
      omega)

/-- Every fixed-depth dyadic slot is another affine-exponent power of two. -/
def slotFromWidth (σ : Vocabulary) (n depth : Nat) :
    WordLinearWitness
      (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat
        (fun k => Formula.FixedDyadicCompiler.budget
          (ValidatorQueryDescriptor.radix σ n k) depth) := by
  let e := (ValidatorQueryDescriptor.sizeBounds σ n).exponent
  let b := exponentOffset σ n
  exact (Machines.LayoutMask.affine σ n ((depth + 1) * e) ((depth + 1) * b)).outputCongr
    Computability.encodeNat
      (fun k => Formula.FixedDyadicCompiler.budget
        (ValidatorQueryDescriptor.radix σ n k) depth) (by
      intro k
      unfold Formula.FixedDyadicCompiler.budget ValidatorQueryDescriptor.radix
      rw [← pow_mul]
      congr 2
      simp only [ValidatorQueryDescriptor.radixExponent, e, b, exponentOffset,
        Nat.mul_add, Nat.add_mul, Nat.mul_succ]
      ring)

/-- In particular, generate the fixed-allocation validator gate count. -/
def gateCountFromWidth (σ : Vocabulary) (n : Nat) :
    WordLinearWitness
      (fun k => Computability.encodeNat (Layout.width σ n k))
      Computability.encodeNat
        (fun k => (ValidatorQueryDescriptor.radix σ n k) ^
          (ValidatorExplicit.depthBound + 1)) :=
  slotFromWidth σ n ValidatorExplicit.depthBound

/-- Canonical three-field record used by every ternary local-query case. -/
def tripleFields (q : Nat × Nat × Nat) : Fin 3 → Nat :=
  ![q.1, q.2.1, q.2.2]

@[simp] theorem tripleRecord_eq (q : Nat × Nat × Nat) :
    RecordProjection.encodeRecord (tripleFields q) = RV.Extensions.UniformTC0.Routes.Machines.NumericQueries.encoding q := by
  simp [RecordProjection.encodeRecord, tripleFields, RV.Extensions.UniformTC0.Routes.Machines.NumericQueries.encoding,
    List.ofFn_succ]

/-- Actual projection of any numeric field from a local-query ternary payload.
It consumes the whole payload and leaves only that field on output. -/
def tripleField (j : Fin 3) :
    WordLinearWitness RV.Extensions.UniformTC0.Routes.Machines.NumericQueries.encoding Computability.encodeNat
      (fun q : Nat × Nat × Nat => tripleFields q j) :=
  (RecordProjection.witness j).reindex RV.Extensions.UniformTC0.Routes.Machines.NumericQueries.encoding tripleFields
    (by intro q; exact (tripleRecord_eq q).symm)

/-- A normalized ternary query carries level `k` semantically while its first
serialized field is the actual layout width. -/
def normalizedTripleEncoding (σ : Vocabulary) (n : Nat)
    (q : Nat × Nat × Nat) : List Bool :=
  RV.Extensions.UniformTC0.Routes.Machines.NumericQueries.encoding (Layout.width σ n q.1, q.2.1, q.2.2)

/-- Generate the validator radix directly from a normalized ternary query.
The other two fields are still fully consumed by the projection machine. -/
def radixFromTriple (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (normalizedTripleEncoding σ n) Computability.encodeNat
      (fun q => ValidatorQueryDescriptor.radix σ n q.1) := by
  let P := (tripleField 0).reindex (normalizedTripleEncoding σ n)
    (fun q : Nat × Nat × Nat => (Layout.width σ n q.1, q.2.1, q.2.2)) (by
      intro q
      rfl)
  let PK := P.outputCongr (fun k => Computability.encodeNat (Layout.width σ n k))
    (fun q : Nat × Nat × Nat => q.1) (by
      intro q
      simp [P, tripleFields])
  exact (PK.comp (radixFromWidth σ n)).outputCongr Computability.encodeNat
    (fun q => ValidatorQueryDescriptor.radix σ n q.1) (by intro q; rfl)

/-- Generate the full validator gate count from the same actual query word. -/
def gateCountFromTriple (σ : Vocabulary) (n : Nat) :
    WordLinearWitness (normalizedTripleEncoding σ n) Computability.encodeNat
      (fun q => (ValidatorQueryDescriptor.radix σ n q.1) ^
        (ValidatorExplicit.depthBound + 1)) := by
  let P := (tripleField 0).reindex (normalizedTripleEncoding σ n)
    (fun q : Nat × Nat × Nat => (Layout.width σ n q.1, q.2.1, q.2.2)) (by
      intro q
      rfl)
  let PK := P.outputCongr (fun k => Computability.encodeNat (Layout.width σ n k))
    (fun q : Nat × Nat × Nat => q.1) (by
      intro q
      simp [P, tripleFields])
  exact (PK.comp (gateCountFromWidth σ n)).outputCongr Computability.encodeNat
    (fun q => (ValidatorQueryDescriptor.radix σ n q.1) ^
      (ValidatorExplicit.depthBound + 1)) (by intro q; rfl)

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorQueryNumeric
