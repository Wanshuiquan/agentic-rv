module

public import Extensions.UniformTC0.Routes.Machines.NumericExpressionCompiler
public import Extensions.UniformTC0.Routes.Leaves.ExplicitUsed

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorPaddingMachine

open Structured Layout Machines Machines.NumericExpression
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

structure Query (σ : Vocabulary) (n : Nat) where
  level : Nat
  rank : Nat

def values (q : Query σ n) : Fin 2 → Nat := ![2^q.level,q.rank]
def encoding (q : Query σ n) : List Bool := RecordProjection.encodeRecord (values q)

/-- Powers are, in order, the free-variable, public-capacity, relation,
argument, and rational-part radices.  Every one is either a projected word or
an actual fixed constant word. -/
def environment (σ : Vocabulary) (n : Nat) : Environment (encoding (σ := σ) (n := n)) 2 5 where
  value := fun i q => values q i
  exponent := ![fun _ => n, Query.level, fun _ => Fintype.card σ.Rel,
    fun _ => Layout.argumentExponent σ, fun _ => 2]
  valueMachine := fun i => (RecordProjection.witness i).reindex encoding values (by intro q; rfl)
  powerMachine := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (fun i => Fin.elim0 i))))) i
    · exact (WordConstant.witness encoding (Computability.encodeNat (2^n))).outputCongr
        Computability.encodeNat (fun _ : Query σ n => 2^n) (by intro q; rfl)
    · exact ((RecordProjection.witness (0 : Fin 2)).reindex encoding values
        (by intro q; rfl)).outputCongr Computability.encodeNat
          (fun q : Query σ n => 2^q.level) (by intro q; simp [values])
    · exact (WordConstant.witness encoding
        (Computability.encodeNat (2^(Fintype.card σ.Rel)))).outputCongr
          Computability.encodeNat (fun _ : Query σ n => 2^(Fintype.card σ.Rel))
          (by intro q; rfl)
    · exact (WordConstant.witness encoding
        (Computability.encodeNat (2^(Layout.argumentExponent σ)))).outputCongr
          Computability.encodeNat (fun _ : Query σ n => 2^(Layout.argumentExponent σ))
          (by intro q; rfl)
    · exact (WordConstant.witness encoding (Computability.encodeNat 4)).outputCongr
        Computability.encodeNat (fun _ : Query σ n => 4) (by intro q; rfl)

abbrev E := Expr 2 5
abbrev P := Predicate 2 5

def freeVar : E := .low 0 (.field 1)
def afterFree : E := .high 0 (.field 1)
def bit : E := .low 1 afterFree
def afterBit : E := .high 1 afterFree
def ratPart : E := .low 4 afterBit
def afterRat : E := .high 4 afterBit
def argument : E := .low 3 afterRat
def afterArgument : E := .high 3 afterRat
def row : E := .low 1 afterArgument
def afterRow : E := .high 1 afterArgument
def relation : E := .low 2 afterRow
def afterRelation : E := .high 2 afterRow
def time : E := .low 1 afterRelation
def tag : E := .high 1 afterRelation

def eq0 (x : E) : P := .equal x (.literal 0)
def eqLit (x : E) (v : Nat) : P := .equal x (.literal v)
def all (a b : P) : P := .and a b

def ratShape : P := .or (.and (eq0 ratPart) (eq0 bit))
  (.or (eqLit ratPart 1) (eqLit ratPart 2))

def finiteLookup (key : E) : (count : Nat) → (Fin count → Nat) → E
  | 0, _ => .literal 0
  | count+1, table => .ifEqual key (.literal count)
      (.literal (table ⟨count,by omega⟩))
      (finiteLookup key count (fun i => table i.castSucc))

def relationArity (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : E :=
  finiteLookup relation (Fintype.card σ.Rel) (fun r => σ.arity (order r))

def usedPredicate (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : P :=
  .or
    (all (eqLit tag 0) (all (eq0 relation) (all (eq0 row)
      (all (eq0 argument) (all (eq0 ratPart) (all (eq0 bit) (eq0 freeVar)))))))
  (.or
    (all (eqLit tag 1) (all (eq0 relation) (all (eq0 row)
      (all (eq0 argument) (all (eq0 freeVar) ratShape)))))
  (.or
    (all (eqLit tag 2) (all (.less relation (.literal (Fintype.card σ.Rel)))
      (all (eq0 argument) (all (eq0 ratPart) (all (eq0 bit) (eq0 freeVar))))))
  (.or
    (all (eqLit tag 3) (all (.less relation (.literal (Fintype.card σ.Rel)))
      (all (.less argument (relationArity order)) (all (eq0 freeVar) ratShape))))
  (.or
    (all (eqLit tag 4) (all (eq0 relation) (all (eq0 row)
      (all (eq0 argument) (all (eq0 ratPart) (all (eq0 bit) (eq0 freeVar)))))))
    (all (eqLit tag 5) (all (eq0 time) (all (eq0 relation) (all (eq0 row)
      (all (eq0 argument) (all (.less freeVar (.literal n)) ratShape))))))))))

def usedWitness (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    BoolLinearWitness encoding (fun q => (environment σ n).evaluatePredicate
      (usedPredicate (n := n) order) q) :=
  (environment σ n).compilePredicate (usedPredicate (n := n) order)

private theorem decode_freeVar (i : Fin (width σ n k)) :
    (unrank i).freeVar.val = i.val % variableSlots n := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
private theorem decode_bit (i : Fin (width σ n k)) :
    (unrank i).bit.val = i.val / variableSlots n % capacity k := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  convert Nat.mod_mul_left_div_self _ _ _ using 1 <;> ring
private theorem decode_ratPart (i : Fin (width σ n k)) :
    (unrank i).ratPart.val = i.val / variableSlots n / capacity k % 4 := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm (variableSlots n) (capacity k)]
  convert Nat.mod_mul_left_div_self _ _ _ using 1 <;> ring

private theorem decode_argument (i : Fin (width σ n k)) :
    (unrank i).argument.val =
      i.val / variableSlots n / capacity k / 4 % argumentSlots σ := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [show variableSlots n * (capacity k * 4) =
    4 * (capacity k * variableSlots n) by ring]
  convert Nat.mod_mul_left_div_self _ _ _ using 1 <;> ring

private theorem decode_row (i : Fin (width σ n k)) :
    (unrank i).row.val =
      i.val / variableSlots n / capacity k / 4 / argumentSlots σ % capacity k := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  repeat rw [Nat.div_div_eq_div_mul]
  congr 1
  ring
  convert Nat.mod_mul_left_div_self _ _ _ using 1 <;> ring

private theorem decode_relation (i : Fin (width σ n k)) :
    (unrank i).relation.val =
      i.val / variableSlots n / capacity k / 4 / argumentSlots σ / capacity k % relationSlots σ := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  repeat rw [Nat.div_div_eq_div_mul]
  congr 1
  ring
  convert Nat.mod_mul_left_div_self _ _ _ using 1 <;> ring

private theorem decode_time (i : Fin (width σ n k)) :
    (unrank i).time.val =
      i.val / variableSlots n / capacity k / 4 / argumentSlots σ / capacity k / relationSlots σ % capacity k := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  repeat rw [Nat.div_div_eq_div_mul]
  congr 1
  ring
  convert Nat.mod_mul_left_div_self _ _ _ using 1 <;> ring

private theorem decode_tag (i : Fin (width σ n k)) :
    (unrank i).tag.val =
      i.val / variableSlots n / capacity k / 4 / argumentSlots σ / capacity k / relationSlots σ / capacity k := by
  simp [unrank, tupleEquiv, tailEquiv, ofProduct, finProdFinEquiv]
  repeat rw [Nat.div_div_eq_div_mul]
  congr 1
  ring

theorem evaluate_freeVar (i : Fin (width σ n k)) :
    (environment σ n).evaluate freeVar ⟨k,i.val⟩ = (unrank i).freeVar.val := by
  rw [decode_freeVar]
  simp [environment, freeVar, values, NumericExpression.Environment.evaluate,
    NumericExpression.Expr.eval, variableSlots, capacity]


theorem evaluate_bit (i : Fin (width σ n k)) :
    (environment σ n).evaluate bit ⟨k,i.val⟩ = (unrank i).bit.val := by
  rw [decode_bit]
  simp [environment, bit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity]

theorem evaluate_ratPart (i : Fin (width σ n k)) :
    (environment σ n).evaluate ratPart ⟨k,i.val⟩ = (unrank i).ratPart.val := by
  rw [decode_ratPart]
  simp [environment, ratPart, afterBit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity]


theorem evaluate_argument (i : Fin (width σ n k)) :
    (environment σ n).evaluate argument ⟨k,i.val⟩ = (unrank i).argument.val := by
  rw [decode_argument]
  simp [environment, argument, afterRat, afterBit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity, argumentSlots]

theorem evaluate_row (i : Fin (width σ n k)) :
    (environment σ n).evaluate row ⟨k,i.val⟩ = (unrank i).row.val := by
  rw [decode_row]
  simp [environment, row, afterArgument, afterRat, afterBit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity, argumentSlots]

theorem evaluate_relation (i : Fin (width σ n k)) :
    (environment σ n).evaluate relation ⟨k,i.val⟩ = (unrank i).relation.val := by
  rw [decode_relation]
  simp [environment, relation, afterRow, afterArgument, afterRat, afterBit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity, argumentSlots, relationSlots]

theorem evaluate_time (i : Fin (width σ n k)) :
    (environment σ n).evaluate time ⟨k,i.val⟩ = (unrank i).time.val := by
  rw [decode_time]
  simp [environment, time, afterRelation, afterRow, afterArgument, afterRat, afterBit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity, argumentSlots, relationSlots]

theorem evaluate_tag (i : Fin (width σ n k)) :
    (environment σ n).evaluate tag ⟨k,i.val⟩ = (unrank i).tag.val := by
  rw [decode_tag]
  simp [environment, tag, afterRelation, afterRow, afterArgument, afterRat, afterBit, afterFree, values,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    variableSlots, capacity, argumentSlots, relationSlots]


theorem eval_tag_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) tag =
        (unrank i).tag.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_tag (σ := σ) (n := n) i

theorem eval_time_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) time =
        (unrank i).time.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_time (σ := σ) (n := n) i

theorem eval_relation_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) relation =
        (unrank i).relation.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_relation (σ := σ) (n := n) i

theorem eval_row_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) row =
        (unrank i).row.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_row (σ := σ) (n := n) i

theorem eval_argument_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) argument =
        (unrank i).argument.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_argument (σ := σ) (n := n) i

theorem eval_ratPart_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) ratPart =
        (unrank i).ratPart.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_ratPart (σ := σ) (n := n) i

theorem eval_bit_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) bit =
        (unrank i).bit.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_bit (σ := σ) (n := n) i

theorem eval_freeVar_raw (i : Fin (width σ n k)) :
    Expr.eval (fun j => (environment σ n).value j ⟨k,i.val⟩)
      (fun j => (environment σ n).exponent j ⟨k,i.val⟩) freeVar =
        (unrank i).freeVar.val := by
  simpa [NumericExpression.Environment.evaluate] using evaluate_freeVar (σ := σ) (n := n) i

theorem evaluate_finiteLookup (values : Fin 2 → Nat) (powers : Fin 5 → Nat)
    (key : E) (count : Nat) (table : Fin count → Nat) :
    Expr.eval values powers (finiteLookup key count table) =
      if h : Expr.eval values powers key < count then
        table ⟨Expr.eval values powers key,h⟩ else 0 := by
  induction count with
  | zero => simp [finiteLookup, Expr.eval]
  | succ count ih =>
      by_cases heq : Expr.eval values powers key = count
      · subst_vars
        simp [finiteLookup, Expr.eval, ih]
      · by_cases hlt : Expr.eval values powers key < count
        · simp [finiteLookup, Expr.eval, heq, ih, hlt] <;> omega
        · have hge : count + 1 ≤ Expr.eval values powers key := by omega
          simp [finiteLookup, Expr.eval, heq, ih, hlt, hge] <;> omega

def PredicateHolds (values : Fin 2 → Nat) (powers : Fin 5 → Nat) : P → Prop
  | .constant b => b = true
  | .equal a b => Expr.eval values powers a = Expr.eval values powers b
  | .less a b => Expr.eval values powers a < Expr.eval values powers b
  | .neg p => ¬ PredicateHolds values powers p
  | .and p q => PredicateHolds values powers p ∧ PredicateHolds values powers q
  | .or p q => PredicateHolds values powers p ∨ PredicateHolds values powers q

theorem predicate_eval_true_iff_holds (values : Fin 2 → Nat) (powers : Fin 5 → Nat)
    (p : P) : Predicate.eval values powers p = true ↔ PredicateHolds values powers p := by
  induction p with
  | constant b => cases b <;> simp [Predicate.eval, PredicateHolds]
  | equal a b => simp [Predicate.eval, PredicateHolds]
  | less a b => simp [Predicate.eval, PredicateHolds]
  | neg p ih => cases h : Predicate.eval values powers p <;> simp_all [Predicate.eval, PredicateHolds]
  | and p q ihp ihq => simp [Predicate.eval, PredicateHolds, ihp, ihq]
  | or p q ihp ihq => simp [Predicate.eval, PredicateHolds, ihp, ihq]

set_option maxRecDepth 20000 in
theorem evaluate_usedPredicate
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i : Fin (width σ n k)) :
    (environment σ n).evaluatePredicate (usedPredicate (n := n) order) ⟨k,i.val⟩ = true ↔
      ExplicitUsed order (unrank i) := by
  unfold NumericExpression.Environment.evaluatePredicate
  rw [predicate_eval_true_iff_holds]
  simp only [usedPredicate, ratShape, all, eqLit, eq0, PredicateHolds]
  rw [eval_tag_raw, eval_time_raw, eval_relation_raw, eval_row_raw, eval_argument_raw,
    eval_ratPart_raw, eval_bit_raw, eval_freeVar_raw]
  unfold relationArity
  rw [evaluate_finiteLookup]
  rw [eval_relation_raw]
  simp only [NumericExpression.Expr.eval, ExplicitUsed, RatShape]
  by_cases hr : (unrank i).relation.val < Fintype.card σ.Rel
  · simp only [hr, Fin.ext_iff, dif_pos, exists_true_left, true_and, false_and, true_or, false_or]
  · simp only [hr, Fin.ext_iff, dif_neg, exists_false, true_and, false_and, true_or, false_or]
    constructor <;> aesop

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorPaddingMachine
