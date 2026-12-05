module

public import Extensions.UniformTC0.Routes.Machines.NumericExpression
public import Extensions.UniformTC0.Routes.Machines.NumericAddition
public import Extensions.UniformTC0.Routes.Machines.NumericPredecessor
public import Extensions.UniformTC0.Routes.Machines.RecordBuilder

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

noncomputable section
variable {X : Type} {ix : X → List Bool} {fields powers : Nat}

/-- Compilation of a fixed expression into an actual finite machine. Every
branch, arithmetic operation and copied intermediate word is charged through
the proved witness constructors. -/
def Environment.compile (E : Environment ix fields powers)
    (term : Expr fields powers) :
    WordLinearWitness ix Computability.encodeNat (E.evaluate term) := by
  induction term with
  | field i => exact E.valueMachine i
  | power i => exact E.powerMachine i
  | literal n =>
    exact (WordConstant.witness ix (Computability.encodeNat n)).outputCongr
      Computability.encodeNat (E.evaluate (.literal n)) (by intro x; rfl)
  | add a b ha hb => exact NumericAdapter.add ha hb
  | predecessor a ha => exact NumericAdapter.pred ha
  | low i a ha => exact NumericAdapter.low (E.powerMachine i) ha
  | high i a ha => exact NumericAdapter.high (E.powerMachine i) ha
  | shift i a ha => exact NumericAdapter.shift (E.powerMachine i) ha
  | ifEqual a b yes no ha hb hy hn =>
    exact (WordLinearWitness.ite (NumericAdapter.equal ha hb) hy hn).outputCongr
      Computability.encodeNat (E.evaluate (.ifEqual a b yes no)) (by
        intro x
        by_cases h : E.evaluate a x = E.evaluate b x <;>
          simp_all [Environment.evaluate, Expr.eval, Bool.cond_true, Bool.cond_false])
  | ifLess a b yes no ha hb hy hn =>
    exact (WordLinearWitness.ite (NumericAdapter.less ha hb) hy hn).outputCongr
      Computability.encodeNat (E.evaluate (.ifLess a b yes no)) (by
        intro x
        change Computability.encodeNat
          (if decide (E.evaluate a x < E.evaluate b x) then E.evaluate yes x else E.evaluate no x) =
          Computability.encodeNat
          (if E.evaluate a x < E.evaluate b x then E.evaluate yes x else E.evaluate no x)
        by_cases h : E.evaluate a x < E.evaluate b x <;>
          simp only [h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false])

/-- All boolean predicates are implemented by finite replay/composition,
including nested Boolean combinations of arithmetic tests. -/
def Environment.compilePredicate (E : Environment ix fields powers)
    (term : Predicate fields powers) :
    BoolLinearWitness ix (E.evaluatePredicate term) := by
  induction term with
  | constant b =>
    exact ((WordConstant.witness ix [b]).outputCongr Computability.encodeBool
      (E.evaluatePredicate (.constant b)) (by intro x; rfl)).toBool
  | equal a b => exact NumericAdapter.equal (E.compile a) (E.compile b)
  | less a b => exact NumericAdapter.less (E.compile a) (E.compile b)
  | neg p hp => exact hp.combine hp (fun b _ => !b)
  | and p q hp hq => exact hp.combine hq (· && ·)
  | or p q hp hq => exact hp.combine hq (· || ·)

/-- A fixed vector of expressions produces an actual encoded descriptor
record, suitable as the input to another transition of the same machine. -/
def Environment.compileRecord (E : Environment ix fields powers)
    (n : Nat) (terms : Fin n → Expr fields powers) :
    WordLinearWitness ix RecordProjection.encodeRecord
      (fun x i => E.evaluate (terms i) x) :=
  WordLinearWitness.record n (fun i => E.evaluate (terms i))
    (fun i => E.compile (terms i))

end
end RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
