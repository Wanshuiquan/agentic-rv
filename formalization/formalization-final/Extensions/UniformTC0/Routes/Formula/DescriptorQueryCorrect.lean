module

public import Extensions.UniformTC0.Routes.Formula.DescriptorEdgeMachine
public import Extensions.UniformTC0.Routes.Formula.FixedDyadicTable
public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationExplicitDescriptor

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions Machines Machines.NumericExpression
open Arithmetic.ArithmeticSourceDescriptor
open Model
noncomputable section
variable {S : Type} {m n : Nat}

def sourceTag : ThresholdCircuit n → Nat
  | .input _ => 0
  | .const _ => 1
  | .neg _ => 2
  | .threshold _ _ _ => 3

/-- Semantic obligations for a concrete descriptor. These do not supply
machines: those are independently required by `Descriptor`. The relation
allows a fixed input width to be selected from a uniform family of states. -/
structure SourceContract (D : Descriptor S m) (n : Nat) where
  Related : ThresholdCircuit n → S → Prop
  tag : ∀ {C s}, Related C s → D.tag s = sourceTag C
  arity : ∀ {C s}, Related C s → D.arity s = Arithmetic.ArithmeticSourceDescriptor.arity C
  cutoff : ∀ {C s}, Related C s → D.cutoff s = Arithmetic.ArithmeticSourceDescriptor.cutoff C
  input : ∀ {i s}, Related (.input i) s → D.inputIndex s = i.val
  constant : ∀ {b s}, Related (.const b) s → D.constantBit s = if b then 1 else 0
  child : ∀ {C s}, Related C s → ∀ i : Fin (Arithmetic.ArithmeticSourceDescriptor.arity C),
    Related (Arithmetic.ArithmeticSourceDescriptor.child C i) (D.child s i.val)
  exponent_child : ∀ {C s}, Related C s →
    ∀ i : Fin (Arithmetic.ArithmeticSourceDescriptor.arity C),
      D.exponent (D.child s i.val) = D.exponent s

def kindMatches (test : KindTest) : GateKind n → Nat → Bool
  | .input i, p => match test with | .input => decide (p = i.val) | _ => false
  | .const b, _ => match test with | .constant c => decide (b = c) | _ => false
  | .neg, _ => match test with | .negation => true | _ => false
  | .threshold t, p => match test with | .threshold => decide (p = t) | _ => false

@[simp] theorem block_eq_budget (D : Descriptor S m) (s : S) (d : Nat) :
    block D d s = FixedDyadicCompiler.budget (2 ^ D.exponent s) d := by
  simp [block, FixedDyadicCompiler.budget, pow_mul]

theorem outputAddress_correct (D : Descriptor S m) (H : SourceContract D n)
    {C : ThresholdCircuit n} {s : S} (h : H.Related C s) (depth : Nat) :
    outputAddress D depth s = FixedDyadicCompiler.localOutput (2^D.exponent s) depth C := by
  have ht := H.tag h
  have ha := H.arity h
  cases depth <;> cases C <;>
    simp_all [outputAddress, FixedDyadicCompiler.localOutput, sourceTag]

@[simp] theorem evaluate_pif (D : Descriptor S m) (d : Nat) (a b c : P) (q : Query S) :
    (environment D d).evaluatePredicate (pif a b c) q =
      if (environment D d).evaluatePredicate a q then
        (environment D d).evaluatePredicate b q else (environment D d).evaluatePredicate c q := by
  change ((environment D d).evaluatePredicate a q && (environment D d).evaluatePredicate b q ||
    (!(environment D d).evaluatePredicate a q && (environment D d).evaluatePredicate c q)) = _
  cases (environment D d).evaluatePredicate a q <;> simp

theorem leafTest_correct (D : Descriptor S m) (H : SourceContract D n)
    {C : ThresholdCircuit n} {s : S} (h : H.Related C s)
    (test : KindTest) (gate parameter d : Nat) :
    (environment D d).evaluatePredicate (leafTest test) ⟨s,gate,parameter⟩ =
      kindMatches test (FixedDyadicCompiler.localKind (2^D.exponent s) (by positivity) 0 C gate)
        parameter := by
  have ht := H.tag h
  cases C with
  | input i =>
    have hi := H.input h
    cases test <;> (try (rename_i testBit; cases testBit)) <;> by_cases hg : gate = 0 <;>
      simp [leafTest, pif, inputTest, constantTest, paddingTest, eqLit,
        Environment.evaluatePredicate, environment, Predicate.eval, Expr.eval,
        ht, sourceTag, hi, hg, kindMatches, FixedDyadicCompiler.localKind] <;> rfl
  | const b =>
    have hb := H.constant h
    cases test <;> (try (rename_i testBit; cases testBit)) <;> cases b <;> by_cases hg : gate = 0 <;>
      simp [leafTest, pif, inputTest, constantTest, paddingTest, eqLit,
        Environment.evaluatePredicate, environment, Predicate.eval, Expr.eval,
        ht, sourceTag, hb, hg, kindMatches, FixedDyadicCompiler.localKind] <;> rfl
  | neg C =>
    cases test <;> (try (rename_i testBit; cases testBit)) <;>
      simp [leafTest, pif, inputTest, constantTest, paddingTest, eqLit,
        Environment.evaluatePredicate, environment, Predicate.eval, Expr.eval,
        ht, sourceTag, kindMatches, FixedDyadicCompiler.localKind] <;> rfl
  | threshold a t cs =>
    cases test <;> (try (rename_i testBit; cases testBit)) <;>
      simp [leafTest, pif, inputTest, constantTest, paddingTest, eqLit,
        Environment.evaluatePredicate, environment, Predicate.eval, Expr.eval,
        ht, sourceTag, kindMatches, FixedDyadicCompiler.localKind] <;> rfl


theorem kindValue_step (D : Descriptor S m) (test : KindTest) (d : Nat) (q : Query S) :
    kindValue D test (d+1) q =
      if D.tag q.node < 2 then (environment D d).evaluatePredicate (leafTest test) q
      else if q.gate < (if D.tag q.node = 2 then 1 else D.arity q.node) * block D d q.node then
        kindValue D test d (next D false d q)
      else if q.gate = (if D.tag q.node = 2 then 1 else D.arity q.node) * block D d q.node then
        (environment D d).evaluatePredicate (innerTest test) q
      else (environment D d).evaluatePredicate (paddingTest test) q := by
  have hstop : (environment D d).evaluatePredicate kindStop q =
      (decide (D.tag q.node < 2) ||
        !decide (q.gate < (if D.tag q.node = 2 then 1 else D.arity q.node) * block D d q.node)) := rfl
  have hleaf : (environment D d).evaluatePredicate (.less (.field 0) (.literal 2)) q =
      decide (D.tag q.node < 2) := rfl
  have hroot : (environment D d).evaluatePredicate (.equal (.field 5) rootAddress) q =
      decide (q.gate = (if D.tag q.node = 2 then 1 else D.arity q.node) * block D d q.node) := rfl
  simp only [kindValue, BoundedQueryScan.evaluate, kindAnswer, evaluate_pif, hstop, hleaf, hroot]
  by_cases ht : D.tag q.node < 2 <;>
    by_cases hg : q.gate < (if D.tag q.node = 2 then 1 else D.arity q.node) * block D d q.node <;>
    simp only [ht, hg, decide_true, decide_false, Bool.not_false, Bool.not_true,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true,
      ite_true, ite_false, decide_eq_true_eq]

@[simp] theorem paddingTest_correct (D : Descriptor S m) (test : KindTest) (d : Nat)
    (q : Query S) :
    (environment D d).evaluatePredicate (paddingTest test) q =
      kindMatches (n := n) test (.const false) q.parameter := by
  cases test <;> (try (rename_i b; cases b)) <;> rfl

theorem innerTest_neg (D : Descriptor S m) (test : KindTest) (d : Nat)
    (q : Query S) (h : D.tag q.node = 2) :
    (environment D d).evaluatePredicate (innerTest test) q =
      kindMatches (n := n) test .neg q.parameter := by
  cases test <;> simp [innerTest, eqLit, Environment.evaluatePredicate, environment,
    Predicate.eval, Expr.eval, h, kindMatches]

theorem innerTest_threshold (D : Descriptor S m) (test : KindTest) (d : Nat)
    (q : Query S) (h : D.tag q.node = 3) :
    (environment D d).evaluatePredicate (innerTest test) q =
      kindMatches (n := n) test
        (.threshold (TreeCompiler.effectiveCutoff (D.arity q.node) (D.cutoff q.node)))
        q.parameter := by
  cases test <;> simp [innerTest, eqLit, effectiveCutoff, Environment.evaluatePredicate,
    environment, Predicate.eval, Expr.eval, h, kindMatches, TreeCompiler.effectiveCutoff]
  change decide (q.parameter = if D.cutoff q.node ≤ D.arity q.node then D.cutoff q.node
    else D.arity q.node + 1) = decide (q.parameter = min (D.cutoff q.node) (D.arity q.node+1))
  have hm : (if D.cutoff q.node ≤ D.arity q.node then D.cutoff q.node else D.arity q.node+1) =
      min (D.cutoff q.node) (D.arity q.node+1) := by
    split
    · exact (min_eq_left (by omega)).symm
    · exact (min_eq_right (by omega)).symm
  rw [hm]

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
