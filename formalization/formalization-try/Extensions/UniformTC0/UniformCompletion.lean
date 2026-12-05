module
public import Extensions.UniformTC0.StandardNormalizedTargets
public import Extensions.UniformTC0.Routes.Arithmetic.RationalOperations
public import Extensions.UniformTC0.Routes.Leaves.TimestampValidatorFamily
public import Extensions.UniformTC0.Routes.Formula.ArithmeticEndpoints
public import Extensions.UniformTC0.Routes.LIA.ActualEndpoint

@[expose] public section
namespace RV.Extensions.UniformTC0

open Routes
noncomputable section

/-- The original real MFOLTL language on the normalized encoding has a complete
binary direct-connection generator. Arithmetic, database, and legality leaves
are concrete; no leaf-circuit or uniformity hypothesis remains. -/
theorem normalizedNRABinaryUniformTC0 (σ : Vocabulary) :
    NormalizedNRABinaryUniformTC0Statement σ := by
  intro order n φ
  exact (Formula.ArithmeticEndpoints.nraEndpoints order
    (fun vars => Arithmetic.RationalOperations.operations order vars)
    (Leaves.TimestampValidatorFamily.validator order) φ).1

/-- Arbitrary real first-order formulas, with unrestricted real quantification,
using the concrete arithmetic and total legality-checking implementation. -/
theorem normalizedFOBinaryUniformTC0 (σ : Vocabulary) :
    NormalizedFOBinaryUniformTC0Statement σ := by
  intro order n φ
  exact (Formula.ArithmeticEndpoints.foEndpoints order
    (fun vars => Arithmetic.RationalOperations.operations order vars)
    (Leaves.TimestampValidatorFamily.validator order) φ).1

/-- The all-integer Presburger extension, with actual fixed-modulus congruence
leaves and the concrete denominator-one legality checker. -/
theorem normalizedLIABinaryUniformTC0 (σ : Vocabulary) :
    NormalizedLIABinaryUniformTC0Statement σ := by
  intro order n φ
  exact (Routes.LIA.ActualEndpoint.originalEndpoints order
    (fun vars => Arithmetic.RationalOperations.operations order vars)
    (Leaves.TimestampValidatorFamily.validator order) φ).1

/-- Full normalized NRA with a standard finite-control random-access multitape
DLOGTIME direct-connection machine. All circuit and machine obligations are
instantiated, and malformed data inputs are rejected. -/
theorem normalizedNRAStandardUniformTC0 (σ : Vocabulary) :
    NormalizedNRAStandardUniformTC0Statement σ := by
  intro order n φ
  exact (Formula.ArithmeticEndpoints.nraEndpoints order
    (fun vars => Arithmetic.RationalOperations.operations order vars)
    (Leaves.TimestampValidatorFamily.validator order) φ).2

/-- Full normalized real FO with standard DLOGTIME uniformity. -/
theorem normalizedFOStandardUniformTC0 (σ : Vocabulary) :
    NormalizedFOStandardUniformTC0Statement σ := by
  intro order n φ
  exact (Formula.ArithmeticEndpoints.foEndpoints order
    (fun vars => Arithmetic.RationalOperations.operations order vars)
    (Leaves.TimestampValidatorFamily.validator order) φ).2

/-- Full normalized LIA with standard DLOGTIME uniformity. -/
theorem normalizedLIAStandardUniformTC0 (σ : Vocabulary) :
    NormalizedLIAStandardUniformTC0Statement σ := by
  intro order n φ
  exact (Routes.LIA.ActualEndpoint.originalEndpoints order
    (fun vars => Arithmetic.RationalOperations.operations order vars)
    (Leaves.TimestampValidatorFamily.validator order) φ).2

end
end RV.Extensions.UniformTC0
