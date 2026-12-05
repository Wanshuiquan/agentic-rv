module

public import Extensions.UniformTC0.Routes.Formula.DescriptorKindMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open Machines Machines.NumericExpression
noncomputable section
variable {S : Type} {m : Nat}

/-- Descent is possible exactly when both addresses lie below the root in the
same child block. All other cases terminate at the current node. -/
def edgeStop : P :=
  .or (.less (.field 0) (.literal 2)) <|
    .neg (.and (.less (.field 5) rootAddress)
      (.and (.less (.field 6) rootAddress)
        (.equal (.high 0 (.field 5)) (.high 0 (.field 6)))))

def edgeRootGuard : P :=
  .and (.neg (.less (.field 0) (.literal 2)))
    (.equal (.field 5) rootAddress)

def edgeChildRange : P :=
  .or (eqLit 0 2) (.less (.high 0 (.field 6)) (.field 1))

def edgeChildSlot : E :=
  .ifEqual (.field 0) (.literal 2) (.literal 0) (.high 0 (.field 6))

def edgeChildGate : E :=
  .ifEqual (.field 0) (.literal 2) (.field 6) (.low 0 (.field 6))

def edgeChildQuery (D : Descriptor S m) (d : Nat) (q : Query S) : Query S :=
  ⟨D.child q.node (if D.tag q.node = 2 then 0 else q.parameter / block D d q.node),
    if D.tag q.node = 2 then q.parameter else q.parameter % block D d q.node, 0⟩

def edgeChildWitness (D : Descriptor S m) (d : Nat) :
    WordLinearWitness (encoding D) (encoding D) (edgeChildQuery D d) :=
  assemble D (selectChild D (nodeWitness D) ((environment D d).compile edgeChildSlot))
    ((environment D d).compile edgeChildGate) ((environment D d).compile (.literal 0))

def edgeAnswer (D : Descriptor S m) (d : Nat) (q : Query S) : Bool :=
  (environment D d).evaluatePredicate edgeRootGuard q &&
    ((environment D d).evaluatePredicate edgeChildRange q &&
      decide ((edgeChildQuery D d q).gate = outputAddress D d (edgeChildQuery D d q).node))

def edgeAnswerWitness (D : Descriptor S m) (d : Nat) :
    BoolLinearWitness (encoding D) (edgeAnswer D d) :=
  ((environment D d).compilePredicate edgeRootGuard).combine
    (((environment D d).compilePredicate edgeChildRange).combine
      ((edgeChildWitness D d).thenBool (outputTestWitness D d)) (· && ·)) (· && ·)

def edgeValue (D : Descriptor S m) : Nat → Query S → Bool :=
  BoundedQueryScan.evaluate (fun _ => false)
    (fun d => (environment D d).evaluatePredicate edgeStop) (edgeAnswer D) (next D true)

/-- Complete local edge lookup. A root edge is checked by computing the
selected child's output address; no unbounded existential search is run. -/
def edgeWitness (D : Descriptor S m) (depth : Nat) :
    BoolLinearWitness (encoding D) (edgeValue D depth) :=
  BoundedQueryScan.witness ((environment D 0).compilePredicate (.constant false))
    (fun d => (environment D d).compilePredicate edgeStop) (edgeAnswerWitness D)
    (nextWitness D true) depth

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
