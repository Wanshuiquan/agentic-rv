module

public import Extensions.UniformTC0.NRACompletion
public import Extensions.UniformTC0.LIA.AffineCuts
public import Extensions.UniformTC0.LIA.SignedCongruence
public import Extensions.UniformTC0.LIA.SamplingCardinality
public import Extensions.UniformTC0.LIA.IntervalElimination
public import Extensions.UniformTC0.LIA.FixedInputTarget
public import Extensions.UniformTC0.Model.Unroll
public import Extensions.UniformTC0.Model.Evaluation
public import Extensions.UniformTC0.StrongerTargets
public import Extensions.UniformTC0.LIA.Symbolic.Collapse
public import Extensions.UniformTC0.LIA.AffineIndexing
public import Extensions.UniformTC0.LIA.Completion
public import Extensions.UniformTC0.Layout.Nonuniform
public import Extensions.UniformTC0.Layout.AdditionCircuit
public import Extensions.UniformTC0.Model.QuerySize
public import Extensions.UniformTC0.Model.Timed.DFA
public import Extensions.UniformTC0.Model.Timed.Fields
public import Extensions.UniformTC0.Model.Timed.FieldCompare
public import Extensions.UniformTC0.Model.Timed.ProjectionFamily
public import Extensions.UniformTC0.LIA.Symbolic.TotalTC0
public import Extensions.UniformTC0.LIA.Normalized
public import Extensions.UniformTC0.Layout.SemanticTransport
public import Extensions.UniformTC0.Layout.AdditionArithmetic
public import Extensions.UniformTC0.Model.Timed.ProjectionMachine
public import Extensions.UniformTC0.NRA.FONormalized
public import Extensions.UniformTC0.Layout.AdditionDyadic
public import Extensions.UniformTC0.Model.Timed.LocalCompare
public import Extensions.UniformTC0.LIA.FormulaCuts
public import Extensions.UniformTC0.LIA.Symbolic.Audit
public import Extensions.UniformTC0.Layout.AdditionEvaluation
public import Extensions.UniformTC0.Model.Timed.ORMachine
public import Extensions.UniformTC0.Layout.AdditionAudit
public import Extensions.UniformTC0.Model.Timed.DyadicWidth
public import Extensions.UniformTC0.Model.Timed.CompareNumeric
public import Extensions.UniformTC0.Model.Timed.ORPayload
public import Extensions.UniformTC0.Model.Timed.ORCleanup
public import Extensions.UniformTC0.NormalizedTargets
public import Extensions.UniformTC0.Model.Timed.ORTags
public import Extensions.UniformTC0.Model.Timed.ORFields
public import Extensions.UniformTC0.Model.Timed.ORFinish
public import Extensions.UniformTC0.Model.Timed.ORComplete
public import Extensions.UniformTC0.Model.Timed.ORAnswers
public import Extensions.UniformTC0.Model.Timed.ORImmediate
public import Extensions.UniformTC0.Model.Timed.ORUniform
public import Extensions.UniformTC0.Routes
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0
public import Extensions.UniformTC0.Model.RandomAccess.SequentialAdapterRun
public import Extensions.UniformTC0.StandardNormalizedTargets
public import Extensions.UniformTC0.Model.RandomAccess.QueryEncodingTotalization
public import Extensions.UniformTC0.UniformCompletion
import Lean.Util.CollectAxioms

#print axioms RV.Extensions.UniformTC0.nraTotalTC0
#print axioms RV.Extensions.UniformTC0.NRA.validator_iff_valid_image
#print axioms RV.Extensions.UniformTC0.LIA.binaryCongruence_inNonuniformTC0
#print axioms RV.Extensions.UniformTC0.LIA.eval_signedCongruenceCircuit_int
#print axioms RV.Extensions.UniformTC0.LIA.signedMagnitudeIntCongruence_iff_dvd
#print axioms RV.Extensions.UniformTC0.LIA.exists_dvd_between_iff
#print axioms RV.Extensions.UniformTC0.Model.IndexedCircuit.existsUnique_evaluation

#print axioms RV.Extensions.UniformTC0.LIA.exists_cutSample
#print axioms RV.Extensions.UniformTC0.LIA.card_cutSamples_poly

#print axioms RV.Extensions.UniformTC0.LIA.Affine.eval_splitBound
#print axioms RV.Extensions.UniformTC0.LIA.affine_le_zero_invariant
#print axioms RV.Extensions.UniformTC0.LIA.Congruence.eval_extend_invariant_of_emod_eq
#print axioms RV.Extensions.UniformTC0.Model.InBinaryDirectConnectionUniformTC0.toNonuniform

#print axioms RV.Extensions.UniformTC0.LIA.symbolicPresburgerRQC
#print axioms RV.Extensions.UniformTC0.LIA.integerValidatorTC0
#print axioms RV.Extensions.UniformTC0.Model.Timed.FieldReader.consumeField

#print axioms RV.Extensions.UniformTC0.LIA.integerTotalTC0
#print axioms RV.Extensions.UniformTC0.LIA.normalizedInteger_inNonuniformTC0
#print axioms RV.Extensions.UniformTC0.Layout.normalized_encodeOriginal_iff
#print axioms RV.Extensions.UniformTC0.Model.Timed.ProjectionMachine.projectionLanguage_inBinaryDirectConnectionUniformTC0

#print axioms RV.Extensions.UniformTC0.Model.Timed.orLanguage_inBinaryDirectConnectionUniformTC0

#print axioms RV.Extensions.UniformTC0.normalizedNRABinaryUniformTC0
#print axioms RV.Extensions.UniformTC0.normalizedFOBinaryUniformTC0
#print axioms RV.Extensions.UniformTC0.normalizedLIABinaryUniformTC0
#print axioms RV.Extensions.UniformTC0.normalizedNRAStandardUniformTC0
#print axioms RV.Extensions.UniformTC0.normalizedFOStandardUniformTC0
#print axioms RV.Extensions.UniformTC0.normalizedLIAStandardUniformTC0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (`RV.Extensions.UniformTC0).isPrefixOf name then
      match info with
      | .thmInfo _ | .defnInfo _ =>
          count := count + 1
          let axioms ← Lean.collectAxioms name
          let extra := axioms.filter fun a => !allowed.contains a
          unless extra.isEmpty do
            throwError "Unexpected proof dependencies in {name}: {extra}"
      | _ => pure ()
  logInfo m!"UniformTC0 axiom audit passed for {count} theorem/definition declarations."
