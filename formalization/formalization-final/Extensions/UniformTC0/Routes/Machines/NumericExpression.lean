module

public import Extensions.UniformTC0.Routes.Machines.DyadicShiftTransducerComplete

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

/-- Formula-fixed query expressions. Powers refer to explicitly computed
one-hot fields; this syntax contains no unrestricted multiplication, exponent
oracle, table lookup, or operation on circuit trees. -/
inductive Expr (fields powers : Nat) where
  | field (index : Fin fields)
  | power (index : Fin powers)
  | literal (value : Nat)
  | add (left right : Expr fields powers)
  | predecessor (value : Expr fields powers)
  | low (power : Fin powers) (value : Expr fields powers)
  | high (power : Fin powers) (value : Expr fields powers)
  | shift (power : Fin powers) (value : Expr fields powers)
  | ifEqual (left right yes no : Expr fields powers)
  | ifLess (left right yes no : Expr fields powers)
  deriving DecidableEq

/-- Mathematical semantics of the finite expression, separate from its
machine implementation. `exponent` itself is never passed to a machine. -/
def Expr.eval {fields powers : Nat} (values : Fin fields → Nat)
    (exponent : Fin powers → Nat) : Expr fields powers → Nat
  | .field i => values i
  | .power i => 2 ^ exponent i
  | .literal n => n
  | .add a b => a.eval values exponent + b.eval values exponent
  | .predecessor a => a.eval values exponent - 1
  | .low i a => a.eval values exponent % 2 ^ exponent i
  | .high i a => a.eval values exponent / 2 ^ exponent i
  | .shift i a => a.eval values exponent * 2 ^ exponent i
  | .ifEqual a b yes no =>
      if a.eval values exponent = b.eval values exponent then
        yes.eval values exponent else no.eval values exponent
  | .ifLess a b yes no =>
      if a.eval values exponent < b.eval values exponent then
        yes.eval values exponent else no.eval values exponent

/-- All runtime fields, including powers, must be produced from the same
original serialized input by actual clean linear-time machines. -/
structure Environment {X : Type} (ix : X → List Bool) (fields powers : Nat) where
  value : Fin fields → X → Nat
  exponent : Fin powers → X → Nat
  valueMachine : ∀ i, WordLinearWitness ix Computability.encodeNat (value i)
  powerMachine : ∀ i, WordLinearWitness ix Computability.encodeNat
    (fun x => 2 ^ exponent i x)

def Environment.evaluate {X : Type} {ix : X → List Bool} {fields powers : Nat}
    (E : Environment ix fields powers) (term : Expr fields powers) (x : X) : Nat :=
  term.eval (fun i => E.value i x) (fun i => E.exponent i x)

end RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

namespace RV.Extensions.UniformTC0.Routes.Machines.NumericExpression

/-- Boolean combinations of fixed numeric query expressions. -/
inductive Predicate (fields powers : Nat) where
  | constant (value : Bool)
  | equal (left right : Expr fields powers)
  | less (left right : Expr fields powers)
  | neg (value : Predicate fields powers)
  | and (left right : Predicate fields powers)
  | or (left right : Predicate fields powers)
  deriving DecidableEq

def Predicate.eval {fields powers : Nat} (values : Fin fields → Nat)
    (exponent : Fin powers → Nat) : Predicate fields powers → Bool
  | .constant b => b
  | .equal a b => decide (a.eval values exponent = b.eval values exponent)
  | .less a b => decide (a.eval values exponent < b.eval values exponent)
  | .neg p => !(p.eval values exponent)
  | .and p q => p.eval values exponent && q.eval values exponent
  | .or p q => p.eval values exponent || q.eval values exponent

def Environment.evaluatePredicate {X : Type} {ix : X → List Bool}
    {fields powers : Nat} (E : Environment ix fields powers)
    (term : Predicate fields powers) (x : X) : Bool :=
  term.eval (fun i => E.value i x) (fun i => E.exponent i x)

end RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
