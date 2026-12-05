module

public import Extensions.UniformTC0.Routes.Machines.PairPrimitives

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Machines.PresburgerPredicates

/-- Quantifier-free fixed-coefficient predicates on the numeric query fields.
All constructors compile to finite programs below; no evaluation oracle is
included in the instruction set. -/
inductive Predicate where
  | eq (a b c t : Int)
  | lt (a b c t : Int)
  | rem (modulus a b c residue : Nat) (positive : 0 < modulus)
  | conj (left right : Predicate)
  | disj (left right : Predicate)
  | neg (body : Predicate)

namespace Predicate

def eval : Predicate → (Nat × Nat × Nat) → Bool
  | .eq a b c t, q => decide (AffineQueries.form a b c q = t)
  | .lt a b c t, q => decide (AffineQueries.form a b c q < t)
  | .rem m a b c r _, q => decide ((a*q.1+b*q.2.1+c*q.2.2)%m=r%m)
  | .conj p q, x => p.eval x && q.eval x
  | .disj p q, x => p.eval x || q.eval x
  | .neg p, x => !p.eval x

abbrev evalPair (p : Predicate) (q : Nat × Nat) : Bool := p.eval (q.1,q.2,0)

noncomputable def tripleWitness : (p : Predicate) →
    BoolLinearWitness NumericQueries.encoding p.eval
  | .eq a b c t => AffineQueries.eqWitness a b c t
  | .lt a b c t => AffineQueries.ltWitness a b c t
  | .rem m a b c r hm => ModuloQueries.numericAffineCongruenceWitness m a b c r hm
  | .conj p q => p.tripleWitness.combine q.tripleWitness (· && ·)
  | .disj p q => p.tripleWitness.combine q.tripleWitness (· || ·)
  | .neg p => p.tripleWitness.combine p.tripleWitness (fun x _ => !x)

noncomputable def pairWitness : (p : Predicate) →
    BoolLinearWitness LocalCases.pairEncoding p.evalPair
  | .eq a b c t => (PairPrimitives.eqWitness a b t).congr (by
      intro q; simp [evalPair,eval,AffineQueries.form])
  | .lt a b c t => (PairPrimitives.ltWitness a b t).congr (by
      intro q; simp [evalPair,eval,AffineQueries.form])
  | .rem m a b c r hm => by
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      apply (PairPrimitives.numericWitness (ModuloQueries.automaton m a b c r)).congr
      intro q
      apply Bool.eq_iff_iff.mpr
      simpa [evalPair, eval, NumericQueries.value_encodeNat, AdditionScanner.value] using
        ModuloQueries.result_correct m a b c r
          (Computability.encodeNat q.1) (Computability.encodeNat q.2) []
  | .conj p q => p.pairWitness.combine q.pairWitness (· && ·)
  | .disj p q => p.pairWitness.combine q.pairWitness (· || ·)
  | .neg p => p.pairWitness.combine p.pairWitness (fun x _ => !x)

end Predicate

/-- An explicit finite syntax for every entry of a circuit's local table. -/
structure Table where
  gateExists : Predicate
  isOutput : Predicate
  isInput : Predicate
  isConstFalse : Predicate
  isConstTrue : Predicate
  isNeg : Predicate
  isThreshold : Predicate
  edge : Predicate

namespace Table

def answers (t : Table) : LocalCases.Answers where
  gateExists := t.gateExists.evalPair
  isOutput := t.isOutput.evalPair
  isInput := t.isInput.eval
  isConstFalse := t.isConstFalse.evalPair
  isConstTrue := t.isConstTrue.evalPair
  isNeg := t.isNeg.evalPair
  isThreshold := t.isThreshold.eval
  edge := t.edge.eval

noncomputable def witnesses (t : Table) : LocalCases.Witnesses t.answers where
  gateExists := t.gateExists.pairWitness
  isOutput := t.isOutput.pairWitness
  isInput := t.isInput.tripleWitness
  isConstFalse := t.isConstFalse.pairWitness
  isConstTrue := t.isConstTrue.pairWitness
  isNeg := t.isNeg.pairWitness
  isThreshold := t.isThreshold.tripleWitness
  edge := t.edge.tripleWitness

noncomputable def witness (t : Table) :
    BoolLinearWitness Model.LocalQuery.encode t.answers.answer :=
  LocalCases.fullWitness t.witnesses

theorem uniform (t : Table) (family : (n : Nat) → Model.IndexedCircuit n)
    (correct : ∀ q, t.answers.answer q = Model.localAnswer family q) :
    Model.IsBinaryDirectConnectionUniform family :=
  (t.witness.congr correct).computableInLinearQueryTime

end Table
end RV.Extensions.UniformTC0.Routes.Machines.PresburgerPredicates
