module

public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open Machines Machines.NumericExpression
noncomputable section

variable {S : Type} {m : Nat}

inductive KindTest where
  | input | constant (bit : Bool) | negation | threshold
  deriving DecidableEq

def pif (condition yes no : P) : P :=
  .or (.and condition yes) (.and (.neg condition) no)

def eqLit (i : Fin 7) (n : Nat) : P := .equal (.field i) (.literal n)

def paddingTest : KindTest → P
  | .constant false => .constant true
  | _ => .constant false

def inputTest : KindTest → P
  | .input => .equal (.field 6) (.field 3)
  | _ => .constant false

def constantTest : KindTest → P
  | .constant b => eqLit 4 (if b then 1 else 0)
  | _ => .constant false

def leafTest (test : KindTest) : P :=
  pif (.and (eqLit 5 0) (eqLit 0 0)) (inputTest test)
    (pif (.and (eqLit 5 0) (eqLit 0 1)) (constantTest test) (paddingTest test))

def effectiveCutoff : E :=
  .ifLess (.field 2) (.add (.field 1) (.literal 1))
    (.field 2) (.add (.field 1) (.literal 1))

def rootArity : E := .ifEqual (.field 0) (.literal 2) (.literal 1) (.field 1)

def rootAddress : E := .shift 0 rootArity

def innerTest : KindTest → P
  | .negation => eqLit 0 2
  | .threshold => .and (eqLit 0 3) (.equal (.field 6) effectiveCutoff)
  | _ => .constant false

def kindStop : P := .or (.less (.field 0) (.literal 2))
  (.neg (.less (.field 5) rootAddress))

def kindAnswer (test : KindTest) : P :=
  pif (.less (.field 0) (.literal 2)) (leafTest test)
    (pif (.equal (.field 5) rootAddress) (innerTest test) (paddingTest test))

def kindValue (D : Descriptor S m) (test : KindTest) : Nat → Query S → Bool :=
  BoundedQueryScan.evaluate ((environment D 0).evaluatePredicate (leafTest test))
    (fun d => (environment D d).evaluatePredicate kindStop)
    (fun d => (environment D d).evaluatePredicate (kindAnswer test)) (next D false)

/-- Full gate-kind lookup by bounded address descent. The depth argument is
fixed when the machine is constructed, never taken from the input tape. -/
def kindWitness (D : Descriptor S m) (test : KindTest) (depth : Nat) :
    BoolLinearWitness (encoding D) (kindValue D test depth) :=
  BoundedQueryScan.witness ((environment D 0).compilePredicate (leafTest test))
    (fun d => (environment D d).compilePredicate kindStop)
    (fun d => (environment D d).compilePredicate (kindAnswer test))
    (nextWitness D false) depth

/-- Output address of a fixed-allowance block. Leaves always output gate 0. -/
def outputExpr : E := .ifLess (.field 0) (.literal 2) (.literal 0) rootAddress

def outputAddress (D : Descriptor S m) : Nat → S → Nat
  | 0, _ => 0
  | d+1, s => if D.tag s < 2 then 0 else
      (if D.tag s = 2 then 1 else D.arity s) * block D d s

def outputWitness (D : Descriptor S m) (depth : Nat) :
    WordLinearWitness (encoding D) Computability.encodeNat
      (fun q => outputAddress D depth q.node) := by
  cases depth with
  | zero => exact (environment D 0).compile (.literal 0)
  | succ d => exact (environment D d).compile outputExpr

def outputTestWitness (D : Descriptor S m) (depth : Nat) :
    BoolLinearWitness (encoding D)
      (fun q => decide (q.gate = outputAddress D depth q.node)) :=
  NumericAdapter.equal (gateWitness D) (outputWitness D depth)

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
