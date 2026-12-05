module

public import Extensions.UniformTC0.Routes.Machines.NormalizedQueryGuard
public import Extensions.UniformTC0.Routes.Machines.NumericExpressionTable

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NormalizedQueryTable
open RV.Extensions.UniformTC0.Routes.Totalization
open Model LocalCases

/-- Eight numeric cases at a normalized level. The first semantic coordinate
is `k`, but every machine reads the actual binary width `Layout.width σ n k`. -/
structure Answers where
  gateExists : Triple → Bool
  isOutput : Triple → Bool
  isInput : Triple → Bool
  isConstFalse : Triple → Bool
  isConstTrue : Triple → Bool
  isNeg : Triple → Bool
  isThreshold : Triple → Bool
  edge : Triple → Bool

structure Witnesses (σ : Vocabulary) (n : Nat) (a : Answers) where
  gateExists : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.gateExists
  isOutput : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.isOutput
  isInput : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.isInput
  isConstFalse : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.isConstFalse
  isConstTrue : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.isConstTrue
  isNeg : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.isNeg
  isThreshold : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.isThreshold
  edge : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a.edge

def extend (σ : Vocabulary) (n : Nat) (a : Triple → Bool) (zeroFallback : Bool)
    (q : Triple) : Bool :=
  if NormalizedQueryGuard.Valid σ n q then
    a (normalizedLevel σ n q.1, q.2.1, q.2.2)
  else zeroFallback && decide (q.2.1 = 0)

noncomputable def fallbackWitness (zeroFallback : Bool) :
    BoolLinearWitness NumericQueries.encoding
      (fun q => zeroFallback && decide (q.2.1 = 0)) := by
  let E := NumericExpression.tripleEnvironment
  let p : NumericExpression.Predicate 3 0 :=
    .and (.constant zeroFallback) (.equal (.field 1) (.literal 0))
  exact E.compilePredicate p

noncomputable def extendWitness (σ : Vocabulary) (n : Nat)
    {a : Triple → Bool} (W : BoolLinearWitness (NormalizedQueryGuard.encoding σ n) a)
    (zeroFallback : Bool) :
    BoolLinearWitness NumericQueries.encoding (extend σ n a zeroFallback) :=
  NormalizedQueryGuard.totalize σ n W (fallbackWitness zeroFallback)

def Answers.total (a : Answers) (σ : Vocabulary) (n : Nat) : LocalCases.Answers where
  gateExists q := extend σ n a.gateExists true (q.1, q.2, 0)
  isOutput q := extend σ n a.isOutput true (q.1, q.2, 0)
  isInput := extend σ n a.isInput false
  isConstFalse q := extend σ n a.isConstFalse true (q.1, q.2, 0)
  isConstTrue q := extend σ n a.isConstTrue false (q.1, q.2, 0)
  isNeg q := extend σ n a.isNeg false (q.1, q.2, 0)
  isThreshold := extend σ n a.isThreshold false
  edge := extend σ n a.edge false

noncomputable def Witnesses.total {σ : Vocabulary} {n : Nat} {a : Answers}
    (W : Witnesses σ n a) : LocalCases.Witnesses (a.total σ n) where
  gateExists := NumericExpression.pairOfTriple (extendWitness σ n W.gateExists true)
  isOutput := NumericExpression.pairOfTriple (extendWitness σ n W.isOutput true)
  isInput := extendWitness σ n W.isInput false
  isConstFalse := NumericExpression.pairOfTriple (extendWitness σ n W.isConstFalse true)
  isConstTrue := NumericExpression.pairOfTriple (extendWitness σ n W.isConstTrue false)
  isNeg := NumericExpression.pairOfTriple (extendWitness σ n W.isNeg false)
  isThreshold := extendWitness σ n W.isThreshold false
  edge := extendWitness σ n W.edge false

/-- The whole actual query machine includes tag parsing, width recognition,
invalid-width constant circuits, and every normalized numeric case. -/
noncomputable def Witnesses.full {σ : Vocabulary} {n : Nat} {a : Answers}
    (W : Witnesses σ n a) :
    BoolLinearWitness LocalQuery.encode (a.total σ n).answer :=
  LocalCases.fullWitness W.total

def Answers.atLevel (a : Answers) (k : Nat) : LocalQuery → Bool
  | .gateExists _ g => a.gateExists (k,g,0)
  | .isOutput _ g => a.isOutput (k,g,0)
  | .isInput _ g i => a.isInput (k,g,i)
  | .isConst _ g false => a.isConstFalse (k,g,0)
  | .isConst _ g true => a.isConstTrue (k,g,0)
  | .isNeg _ g => a.isNeg (k,g,0)
  | .isThreshold _ g c => a.isThreshold (k,g,c)
  | .edge _ p c => a.edge (k,p,c)

theorem Answers.total_eq (a : Answers) (σ : Vocabulary) (n : Nat) (q : LocalQuery) :
    (a.total σ n).answer q =
      if Layout.width σ n (normalizedLevel σ n (queryLength q)) = queryLength q then
        a.atLevel (normalizedLevel σ n (queryLength q)) q
      else constantLocalAnswer false q := by
  cases q with
  | gateExists length gate =>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]
  | isOutput length gate =>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]
  | isInput length gate input =>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]
  | isConst length gate value =>
    cases value <;>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]
  | isNeg length gate =>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]
  | isThreshold length gate cutoff =>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]
  | edge length parent child =>
    by_cases h : Layout.width σ n (normalizedLevel σ n length) = length <;>
      simp [Answers.total, LocalCases.Answers.answer, extend,
        NormalizedQueryGuard.Valid, queryLength, Answers.atLevel, constantLocalAnswer, h]

/-- Transfer concrete normalized query machines to a total circuit family's
binary uniformity. Only semantic agreement with that family is needed here;
the time bound is supplied by the complete finite-machine construction above. -/
theorem uniform_of_cases {σ : Vocabulary} {n : Nat} {a : Answers}
    (circuits : (k : Nat) → IndexedCircuit (Layout.width σ n k))
    (W : Witnesses σ n a)
    (correct : ∀ k q, a.atLevel k q = answerAt (circuits k) q) :
    IsBinaryDirectConnectionUniform
      (selectFamily (Layout.width σ n) (normalizedLevel σ n) circuits) := by
  apply (W.full.congr ?_).computableInLinearQueryTime
  intro q
  rw [Answers.total_eq, localAnswer_selectFamily, correct]

end RV.Extensions.UniformTC0.Routes.Machines.NormalizedQueryTable
