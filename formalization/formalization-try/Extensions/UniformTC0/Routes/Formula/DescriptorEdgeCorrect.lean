module

public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Formula.DescriptorEdgeMachine

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions Machines Machines.NumericExpression
open Arithmetic.ArithmeticSourceDescriptor Model
noncomputable section
variable {S : Type} {m n : Nat}

theorem edgeValue_step (D : Descriptor S m) (d : Nat) (q : Query S) :
    edgeValue D (d+1) q =
      if D.tag q.node < 2 then false
      else if q.gate < (if D.tag q.node = 2 then block D d q.node
            else D.arity q.node * block D d q.node) ∧
          q.parameter < (if D.tag q.node = 2 then block D d q.node
            else D.arity q.node * block D d q.node) ∧
          q.gate / block D d q.node = q.parameter / block D d q.node then
        edgeValue D d (next D true d q)
      else edgeAnswer D d q := by
  have hs : (environment D d).evaluatePredicate edgeStop q =
      (decide (D.tag q.node < 2) ||
        !(decide (q.gate < (if D.tag q.node = 2 then block D d q.node
            else D.arity q.node * block D d q.node)) &&
          (decide (q.parameter < (if D.tag q.node = 2 then block D d q.node
            else D.arity q.node * block D d q.node)) &&
            decide (q.gate / block D d q.node = q.parameter / block D d q.node)))) := by
    by_cases htag : D.tag q.node = 2 <;>
      simp [environment, edgeStop, rootAddress, NumericExpression.Environment.evaluatePredicate,
        Predicate.eval, Expr.eval, rootArity, block, FixedDyadicCompiler.budget,
        pow_mul, htag]
  simp only [edgeValue, BoundedQueryScan.evaluate, hs]
  by_cases ht : D.tag q.node < 2 <;>
    by_cases hp : q.gate < (if D.tag q.node = 2 then block D d q.node
      else D.arity q.node * block D d q.node) <;>
    by_cases hc : q.parameter < (if D.tag q.node = 2 then block D d q.node
      else D.arity q.node * block D d q.node) <;>
    by_cases he : q.gate / block D d q.node = q.parameter / block D d q.node <;>
    (simp only [block_eq_budget] at hp hc he
     simp [ht, hp, hc, he, edgeAnswer, edgeRootGuard, environment,
       NumericExpression.Environment.evaluatePredicate, Predicate.eval, Expr.eval])

/-- Every semantic node output fits in its allocated block when all related
source arities fit below the descriptor radix. -/
theorem localOutput_lt_block (D : Descriptor S m) (H : SourceContract D n)
    (harity : ∀ {C : ThresholdCircuit n} {s}, H.Related C s →
      Arithmetic.ArithmeticSourceDescriptor.arity C < 2^D.exponent s)
    {C : ThresholdCircuit n} {s : S} (h : H.Related C s) (d : Nat) :
    FixedDyadicCompiler.localOutput (2^D.exponent s) d C <
      FixedDyadicCompiler.budget (2^D.exponent s) d := by
  have ha := harity h
  cases d with
  | zero =>
      cases C <;> simp [FixedDyadicCompiler.localOutput, FixedDyadicCompiler.budget]
  | succ d =>
      cases C with
      | input i => simp [FixedDyadicCompiler.localOutput, FixedDyadicCompiler.budget]
      | const b => simp [FixedDyadicCompiler.localOutput, FixedDyadicCompiler.budget]
      | neg C =>
          simp only [Arithmetic.ArithmeticSourceDescriptor.arity] at ha
          rw [FixedDyadicCompiler.localOutput, FixedDyadicCompiler.budget_succ]
          simpa using Nat.mul_lt_mul_of_pos_left ha
            (FixedDyadicCompiler.budget_pos (by exact pow_pos (by omega) _) d)
      | threshold a t children =>
          simp only [Arithmetic.ArithmeticSourceDescriptor.arity] at ha
          rw [FixedDyadicCompiler.localOutput, FixedDyadicCompiler.budget_succ]
          have hb : 0 < FixedDyadicCompiler.budget (2^D.exponent s) d :=
            FixedDyadicCompiler.budget_pos (pow_pos (by omega) _) d
          simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right ha hb


theorem edgeAnswer_neg (D : Descriptor S m) (H : SourceContract D n)
    {C : ThresholdCircuit n} {s : S} (h : H.Related (.neg C) s)
    (d parent child : Nat) :
    edgeAnswer D d ⟨s,parent,child⟩ =
      decide (parent = FixedDyadicCompiler.budget (2^D.exponent s) d ∧
        child = FixedDyadicCompiler.localOutput (2^D.exponent s) d C) := by
  have ht := H.tag h
  simp only [sourceTag] at ht
  have hr : H.Related C (D.child s 0) := H.child h (0 : Fin 1)
  have he := H.exponent_child h (0 : Fin 1)
  change D.exponent (D.child s 0) = D.exponent s at he
  have ho := outputAddress_correct D H hr d
  have ho' : outputAddress D d (D.child s 0) =
      FixedDyadicCompiler.localOutput (2 ^ D.exponent s) d C := by
    simpa only [he] using ho
  simp [edgeAnswer, edgeRootGuard, edgeChildRange, edgeChildQuery,
    edgeChildSlot, edgeChildGate, eqLit, environment,
    NumericExpression.Environment.evaluatePredicate, Predicate.eval, Expr.eval,
    rootAddress, rootArity, block, FixedDyadicCompiler.budget, pow_mul,
    ht, ho']
  rfl


theorem edgeAnswer_threshold (D : Descriptor S m) (H : SourceContract D n)
    (harity : ∀ {C : ThresholdCircuit n} {s}, H.Related C s →
      Arithmetic.ArithmeticSourceDescriptor.arity C < 2^D.exponent s)
    {a t : Nat} {cs : Fin a → ThresholdCircuit n} {s : S}
    (h : H.Related (.threshold a t cs) s)
    (d parent child : Nat) :
    edgeAnswer D d ⟨s,parent,child⟩ =
      decide (parent = a * FixedDyadicCompiler.budget (2^D.exponent s) d ∧
        ∃ i : Fin a, child = i.val * FixedDyadicCompiler.budget (2^D.exponent s) d +
          FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs i)) := by
  have ht := H.tag h
  simp only [sourceTag] at ht
  have ha := H.arity h
  simp only [Arithmetic.ArithmeticSourceDescriptor.arity] at ha
  let B := FixedDyadicCompiler.budget (2^D.exponent s) d
  have hB : 0 < B := FixedDyadicCompiler.budget_pos (pow_pos (by omega) _) d
  have hBdef : B = (2 ^ D.exponent s) ^ (d+1) := by
    rfl
  have output_lt (j : Fin a) :
      FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs j) < B := by
    have hrj := H.child h j
    have hej := H.exponent_child h j
    change D.exponent (D.child s j.val) = D.exponent s at hej
    have hj := localOutput_lt_block D H harity hrj d
    change FixedDyadicCompiler.localOutput (2^D.exponent (D.child s j.val)) d (cs j) <
      FixedDyadicCompiler.budget (2^D.exponent (D.child s j.val)) d at hj
    simpa only [hej] using hj
  have quotient_of_eq (j : Fin a)
      (hj : child = j.val * B +
        FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs j)) :
      child / B = j.val := by
    rw [hj, Nat.mul_comm, Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ hB]
    simp [Nat.div_eq_of_lt (output_lt j)]
  by_cases hc : child / B < a
  · let i : Fin a := ⟨child / B, hc⟩
    have hr : H.Related (cs i) (D.child s (child / B)) := by
      simpa [i] using H.child h i
    have he := H.exponent_child h i
    change D.exponent (D.child s (child / B)) = D.exponent s at he
    have ho := outputAddress_correct D H hr d
    have ho' : outputAddress D d (D.child s (child / B)) =
        FixedDyadicCompiler.localOutput (2 ^ D.exponent s) d (cs i) := by
      simpa only [he] using ho
    have hiff :
        child % B = FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs i) ↔
          ∃ j : Fin a, child = j.val * B +
            FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs j) := by
      constructor
      · intro hmod
        refine ⟨i, ?_⟩
        change child = (child / B) * B +
          FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs i)
        rw [← hmod]
        simpa only [Nat.mul_comm] using (Nat.div_add_mod child B).symm
      · rintro ⟨j, hj⟩
        have hij : i = j := Fin.ext (quotient_of_eq j hj)
        subst j
        rw [hj, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (output_lt i)
    simp [edgeAnswer, edgeRootGuard, edgeChildRange, edgeChildQuery,
      edgeChildSlot, edgeChildGate, eqLit, environment,
      NumericExpression.Environment.evaluatePredicate, Predicate.eval, Expr.eval,
      rootAddress, rootArity, block, FixedDyadicCompiler.budget, pow_mul,
      ht, ha, hc, ← hBdef, i, ho', hiff]
  · have hno : ¬ ∃ j : Fin a, child = j.val * B +
        FixedDyadicCompiler.localOutput (2^D.exponent s) d (cs j) := by
      rintro ⟨j, hj⟩
      exact hc (by simpa [quotient_of_eq j hj] using j.isLt)
    simp [edgeAnswer, edgeRootGuard, edgeChildRange, edgeChildQuery,
      edgeChildSlot, edgeChildGate, eqLit, environment,
      NumericExpression.Environment.evaluatePredicate, Predicate.eval, Expr.eval,
      rootAddress, rootArity, block, FixedDyadicCompiler.budget, pow_mul,
      ht, ha, hc, ← hBdef, hno]


/-- The descriptor edge scanner agrees with the fixed-dyadic compiler at every
finite depth, including recursive block descent, root edges, and padding. -/
theorem edgeValue_correct (D : Descriptor S m) (H : SourceContract D n)
    (harity : ∀ {C : ThresholdCircuit n} {s}, H.Related C s →
      Arithmetic.ArithmeticSourceDescriptor.arity C < 2^D.exponent s)
    (depth : Nat) {C : ThresholdCircuit n} {s : S} (h : H.Related C s)
    (parent child : Nat) :
    edgeValue D depth ⟨s,parent,child⟩ =
      FixedDyadicCompiler.localEdge (2^D.exponent s) (by positivity)
        depth C parent child := by
  induction depth generalizing C s parent child with
  | zero => cases C <;> simp [edgeValue, BoundedQueryScan.evaluate,
      FixedDyadicCompiler.localEdge]
  | succ d ih =>
    have ht := H.tag h
    have ha := H.arity h
    rw [edgeValue_step]
    cases C with
    | input x =>
      simp only [sourceTag] at ht
      simp [ht, FixedDyadicCompiler.localEdge]
    | const b =>
      simp only [sourceTag] at ht
      simp [ht, FixedDyadicCompiler.localEdge]
    | neg C =>
      simp only [sourceTag] at ht
      simp only [ht, Nat.reduceLT, ite_false, ite_true,
        FixedDyadicCompiler.localEdge, ← block_eq_budget]
      by_cases hp : parent < block D d s
      · by_cases hc : child < block D d s
        · have hdp : parent / block D d s = 0 := Nat.div_eq_of_lt hp
          have hdc : child / block D d s = 0 := Nat.div_eq_of_lt hc
          have hmp : parent % block D d s = parent := Nat.mod_eq_of_lt hp
          have hmc : child % block D d s = child := Nat.mod_eq_of_lt hc
          have hr : H.Related C (D.child s 0) := H.child h (0 : Fin 1)
          have he := H.exponent_child h (0 : Fin 1)
          change D.exponent (D.child s 0) = D.exponent s at he
          have hi := ih hr parent child
          simp only [he] at hi
          simpa only [hp, hc, hdp, hdc, hmp, hmc, true_and, ite_true,
            next, Bool.true_eq_false, Bool.false_eq_true,
            Arithmetic.ArithmeticSourceDescriptor.child, Fin.val_zero, he] using hi
        · simp [hp, hc, ← block_eq_budget, edgeAnswer_neg D H h d parent child]
          omega
      · by_cases heq : parent = block D d s
        · simp [hp, heq, ← block_eq_budget]
          rw [edgeAnswer_neg D H h]
          simp
        · simp [hp, heq, ← block_eq_budget, edgeAnswer_neg D H h d parent child]
    | threshold a t children =>
      simp only [sourceTag] at ht
      simp only [Arithmetic.ArithmeticSourceDescriptor.arity] at ha
      simp only [ht, Nat.reduceLT, show ¬(3 : Nat) = 2 by decide, ite_false, ha,
        FixedDyadicCompiler.localEdge, ← block_eq_budget]
      by_cases hp : parent < a * block D d s
      · by_cases hc : child < a * block D d s
        · by_cases hsame : parent / block D d s = child / block D d s
          · let i : Fin a := ⟨parent / block D d s,
              (Nat.div_lt_iff_lt_mul (by unfold block; positivity : 0 < block D d s)).mpr (by
                simpa only [Nat.mul_comm] using hp)⟩
            have hr : H.Related (children i) (D.child s i.val) := H.child h i
            have he := H.exponent_child h i
            have hi := ih hr (parent % block D d s) (child % block D d s)
            simp only [he] at hi
            simpa only [hp, hc, hsame, true_and, ite_true, dif_pos,
              next, i, he, Arithmetic.ArithmeticSourceDescriptor.child,
              GateBlock.blockIndex] using hi
          · simp [hp, hc, hsame, ← block_eq_budget,
              edgeAnswer_threshold D H harity h d parent child]
            omega
        · simp [hp, hc, ← block_eq_budget,
            edgeAnswer_threshold D H harity h d parent child]
          omega
      · by_cases heq : parent = a * block D d s
        · simp [hp, heq, ← block_eq_budget]
          rw [edgeAnswer_threshold D H harity h]
          simp
        · simp [hp, heq, ← block_eq_budget,
            edgeAnswer_threshold D H harity h d parent child]

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
