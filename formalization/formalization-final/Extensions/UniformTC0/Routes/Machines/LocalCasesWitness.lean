module

public import Extensions.UniformTC0.Routes.Machines.LocalCases

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Machines

namespace BoolLinearWitness
/-- Change the specified answer using a pointwise proved equality; the machine
and every execution bound are retained. -/
def congr {X : Type} {encoding : X → List Bool} {f g : X → Bool}
    (w : BoolLinearWitness encoding f) (h : ∀ x, f x = g x) :
    BoolLinearWitness encoding g where
  program := w.program
  coefficient := w.coefficient
  coefficient_pos := w.coefficient_pos
  run x := by simpa only [h x] using w.run x
end BoolLinearWitness

namespace LocalCases

/-- The dispatcher is an actual fixed finite program: eight prefix guards,
run by the proved replay/composition construction. In particular the three
numeric fields are not preloaded by the specification. -/
def fullWitness {a : Answers} (w : Witnesses a) :
    BoolLinearWitness Model.LocalQuery.encode a.answer := by
  let joined := (((((((guarded_gateExists w).combine (guarded_isOutput w) (· || ·)).combine
    (guarded_isInput w) (· || ·)).combine (guarded_isConstFalse w) (· || ·)).combine
    (guarded_isConstTrue w) (· || ·)).combine (guarded_isNeg w) (· || ·)).combine
    (guarded_isThreshold w) (· || ·)).combine (guarded_edge w) (· || ·)
  apply joined.congr
  intro q
  cases q <;> simp [select_gateExists, select_isOutput, select_isInput,
    select_isConstFalse, select_isConstTrue, select_isNeg, select_isThreshold,
    select_edge, Answers.answer]
  rename_i n g value
  cases value <;> simp [select_isConstFalse, select_isConstTrue, Answers.answer]

/-- Complete linear-query generation from concrete machines for every local
case. This is a composition theorem; the case witnesses must be supplied and
are not replaced by computability oracles. -/
theorem full_computableInLinearQueryTime {a : Answers} (w : Witnesses a) :
    Model.ComputableInLinearQueryTime Model.LocalQuery.encode a.answer :=
  (fullWitness w).computableInLinearQueryTime

/-- Instantiate a circuit's whole direct-connection table, including range
checks, after proving the eight arithmetic predicates describe that table. -/
theorem uniform_of_cases (family : (n : Nat) → Model.IndexedCircuit n)
    (a : Answers) (w : Witnesses a)
    (correct : ∀ q, a.answer q = Model.localAnswer family q) :
    Model.IsBinaryDirectConnectionUniform family :=
  ((fullWitness w).congr correct).computableInLinearQueryTime

end LocalCases
end RV.Extensions.UniformTC0.Routes.Machines
