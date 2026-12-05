module

public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler
public import Extensions.UniformTC0.Routes.Machines.LocalFieldProjection

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

/-- Extend a two-field payload by an actual serialized zero field. -/
def padPair : WordLinearWitness LocalCases.pairEncoding NumericQueries.encoding
    (fun q : LocalCases.Pair => (q.1, q.2, 0)) :=
  ((WordIdentity.witness LocalCases.pairEncoding).appendConst [false]).outputCongr
    NumericQueries.encoding (fun q : LocalCases.Pair => (q.1, q.2, 0))
    (by intro q; rfl)

def pairOfTriple {answer : LocalCases.Triple → Bool}
    (W : BoolLinearWitness NumericQueries.encoding answer) :
    BoolLinearWitness LocalCases.pairEncoding
      (fun q => answer (q.1, q.2, 0)) := padPair.thenBool W

/-- All eight local-query cases, with no implicit missing kind or range test.
A concrete table must explicitly put its bounds tests in these predicates. -/
structure Table (fields powers : Nat) where
  gateExists : Predicate fields powers
  isOutput : Predicate fields powers
  isInput : Predicate fields powers
  isConstFalse : Predicate fields powers
  isConstTrue : Predicate fields powers
  isNeg : Predicate fields powers
  isThreshold : Predicate fields powers
  edge : Predicate fields powers

variable {fields powers : Nat}

def Table.answers (T : Table fields powers)
    (E : Environment NumericQueries.encoding fields powers) : LocalCases.Answers where
  gateExists q := E.evaluatePredicate T.gateExists (q.1, q.2, 0)
  isOutput q := E.evaluatePredicate T.isOutput (q.1, q.2, 0)
  isInput := E.evaluatePredicate T.isInput
  isConstFalse q := E.evaluatePredicate T.isConstFalse (q.1, q.2, 0)
  isConstTrue q := E.evaluatePredicate T.isConstTrue (q.1, q.2, 0)
  isNeg q := E.evaluatePredicate T.isNeg (q.1, q.2, 0)
  isThreshold := E.evaluatePredicate T.isThreshold
  edge := E.evaluatePredicate T.edge

noncomputable def Table.witnesses (T : Table fields powers)
    (E : Environment NumericQueries.encoding fields powers) :
    LocalCases.Witnesses (T.answers E) where
  gateExists := pairOfTriple (E.compilePredicate T.gateExists)
  isOutput := pairOfTriple (E.compilePredicate T.isOutput)
  isInput := E.compilePredicate T.isInput
  isConstFalse := pairOfTriple (E.compilePredicate T.isConstFalse)
  isConstTrue := pairOfTriple (E.compilePredicate T.isConstTrue)
  isNeg := pairOfTriple (E.compilePredicate T.isNeg)
  isThreshold := E.compilePredicate T.isThreshold
  edge := E.compilePredicate T.edge

noncomputable def Table.witness (T : Table fields powers)
    (E : Environment NumericQueries.encoding fields powers) :
    BoolLinearWitness Model.LocalQuery.encode (T.answers E).answer :=
  LocalCases.fullWitness (T.witnesses E)

theorem Table.uniform (T : Table fields powers)
    (E : Environment NumericQueries.encoding fields powers)
    (family : (n : Nat) → Model.IndexedCircuit n)
    (correct : ∀ q, (T.answers E).answer q = Model.localAnswer family q) :
    Model.IsBinaryDirectConnectionUniform family :=
  ((T.witness E).congr correct).computableInLinearQueryTime

/-- Actual unadorned three-field input environment. More specialized
compilers can extend it with computed one-hot power fields. -/
noncomputable def tripleEnvironment : Environment NumericQueries.encoding 3 0 where
  value i q := LocalFieldProjection.tripleFields q i
  exponent i := Fin.elim0 i
  valueMachine := LocalFieldProjection.triple
  powerMachine i := Fin.elim0 i

end RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
