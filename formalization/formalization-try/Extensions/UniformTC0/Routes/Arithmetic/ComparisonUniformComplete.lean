module

public import Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniformCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
open Model Machines.PresburgerPredicates Machines Totalization

theorem table_invalid (q : LocalQuery) (hodd : queryLength q % 2 ≠ 0) :
    table.answers.answer q = constantLocalAnswer false q := by
  cases q
  case isConst n g v =>
    cases v <;>
      simp_all [queryLength,table,Table.answers,LocalCases.Answers.answer,
        constantLocalAnswer,Predicate.evalPair,Predicate.eval,AffineQueries.form,
        evenLength,zeroGate,E,L]
  all_goals simp_all [queryLength,table,Table.answers,LocalCases.Answers.answer,
    constantLocalAnswer,Predicate.evalPair,Predicate.eval,AffineQueries.form,
    evenLength,zeroGate,E,L]
  all_goals omega

/-- Every case of the finite arithmetic table is the actual comparator DAG's
local answer, including malformed input lengths and out-of-range addresses. -/
theorem table_correct (q : LocalQuery) :
    table.answers.answer q = localAnswer unsignedComparisonFamily q := by
  change _ = unsignedComparisonLocalAnswer q
  rw [unsignedComparisonLocalAnswer_select]
  split
  · rename_i h
    exact table_valid (unsignedComparisonWidth (queryLength q)) q h.symm
  · rename_i h
    apply table_invalid
    unfold unsignedComparisonInputWidth unsignedComparisonWidth at h
    omega

/-- A single actual machine answers every query on the all-length comparator. -/
noncomputable def comparatorWitness :
    BoolLinearWitness LocalQuery.encode (localAnswer unsignedComparisonFamily) :=
  localMachine.congr table_correct

theorem unsignedComparisonFamily_uniform :
    IsBinaryDirectConnectionUniform unsignedComparisonFamily :=
  comparatorWitness.computableInLinearQueryTime

/-- Complete uniform TC0 result for unsigned comparison, with arbitrary word
width. This has no leaf-machine or local-table assumptions. -/
theorem unsignedComparison_inBinaryUniformTC0 :
    InBinaryDirectConnectionUniformTC0 unsignedComparisonLanguage := by
  refine ⟨unsignedComparisonFamily, unsignedComparisonFamily_uniform, 5, 1, 9,
    by omega, unsignedComparisonFamily_wellFormed,
    unsignedComparisonFamily_depthAtMost, ?_, unsignedComparisonFamily_accepts⟩
  intro n
  simpa using unsignedComparisonFamily_gateCount_le n

end RV.Extensions.UniformTC0.Routes.Arithmetic.ComparisonUniform
