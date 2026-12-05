module

public import Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDyadic
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorQuery

open RV.Extensions Machines Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Arithmetic
open Formula.DescriptorQueryMachine
open ConstantCongruenceDyadic ArithmeticSourceDescriptor
open Machines.PresburgerPredicates

noncomputable section

@[ext] structure State where
  exponent : Nat
  width : Nat
  code : Nat
  value : Nat
  deriving DecidableEq

def fields (s : State) : Fin 4 → Nat := ![2^s.exponent,s.width,s.code,s.value]
abbrev nodeEncoding := Formula.DescriptorQueryMachine.nodeEncoding fields
abbrev childEncoding := Formula.DescriptorQueryMachine.childEncoding fields

def codeOf : Node width pad modulus residue → Nat
  | .root => 0 | .equal _ => 1 | .lower _ => 2 | .upper _ => 3
  | .negUpper _ => 4 | .input _ => 5 | .constant => 6

def valueOf : Node width pad modulus residue → Nat
  | .equal v | .lower v | .upper v | .negUpper v | .input v => v
  | _ => 0

def ofNode (exponent : Nat) (d : Node width pad modulus residue) : State :=
  ⟨exponent,width,codeOf d,valueOf d⟩

def toNode (pad modulus residue : Nat) (s : State) : Node s.width pad modulus residue :=
  match s.code with
  | 0 => .root | 1 => .equal s.value | 2 => .lower s.value | 3 => .upper s.value
  | 4 => .negUpper s.value | 5 => .input s.value | _ => .constant

@[simp] theorem toNode_ofNode (exponent : Nat) (d : Node width pad modulus residue) :
    toNode pad modulus residue (ofNode exponent d) = d := by cases d <;> rfl

@[simp] theorem append4_zero (a b c d x : Nat) : Fin.append ![a,b,c,d] ![x] (0 : Fin 5) = a := rfl
@[simp] theorem append4_one (a b c d x : Nat) : Fin.append ![a,b,c,d] ![x] (1 : Fin 5) = b := rfl
@[simp] theorem append4_two (a b c d x : Nat) : Fin.append ![a,b,c,d] ![x] (2 : Fin 5) = c := rfl
@[simp] theorem append4_three (a b c d x : Nat) : Fin.append ![a,b,c,d] ![x] (3 : Fin 5) = d := rfl
@[simp] theorem append4_four (a b c d x : Nat) : Fin.append ![a,b,c,d] ![x] (4 : Fin 5) = x := rfl
@[simp] theorem childValues_zero (q : State × Nat) : Fin.append (fields q.1) ![q.2] (0 : Fin 5) = 2^q.1.exponent := rfl
@[simp] theorem childValues_one (q : State × Nat) : Fin.append (fields q.1) ![q.2] (1 : Fin 5) = q.1.width := rfl
@[simp] theorem childValues_two (q : State × Nat) : Fin.append (fields q.1) ![q.2] (2 : Fin 5) = q.1.code := rfl
@[simp] theorem childValues_three (q : State × Nat) : Fin.append (fields q.1) ![q.2] (3 : Fin 5) = q.1.value := rfl
@[simp] theorem childValues_four (q : State × Nat) : Fin.append (fields q.1) ![q.2] (4 : Fin 5) = q.2 := rfl

def nodeField (i : Fin 4) : WordLinearWitness nodeEncoding Computability.encodeNat
    (fun s => fields s i) :=
  (RecordProjection.witness i).reindex nodeEncoding fields (by intro s; rfl)

def childField (i : Fin 5) : WordLinearWitness childEncoding Computability.encodeNat
    (fun q => Fin.append (fields q.1) ![q.2] i) :=
  (RecordProjection.witness i).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)

def literal {X : Type} (ix : X → List Bool) (n : Nat) :
    WordLinearWitness ix Computability.encodeNat (fun _ => n) :=
  (WordConstant.witness ix (Computability.encodeNat n)).outputCongr _ _ (by intro; rfl)

def nodeEnv (pad : Nat) : Environment nodeEncoding 4 1 where
  value := fun i s => fields s i
  exponent := fun _ _ => pad
  valueMachine := nodeField
  powerMachine := fun _ => literal nodeEncoding (2^pad)

def childEnv (pad : Nat) : Environment childEncoding 5 1 where
  value := fun i q => Fin.append (fields q.1) ![q.2] i
  exponent := fun _ _ => pad
  valueMachine := childField
  powerMachine := fun _ => literal childEncoding (2^pad)

abbrev E4 := Expr 4 1
abbrev E5 := Expr 5 1

def arityExpr : E4 :=
  .ifEqual (.field 2) (.literal 0) (.add (.shift 0 (.field 1)) (.literal 1))
  (.ifEqual (.field 2) (.literal 1) (.literal 2)
  (.ifEqual (.field 2) (.literal 2) (.shift 0 (.field 1))
  (.ifEqual (.field 2) (.literal 3) (.shift 0 (.field 1))
  (.ifEqual (.field 2) (.literal 4) (.literal 1) (.literal 0)))))

def cutoffExpr : E4 :=
  .ifEqual (.field 2) (.literal 0) (.literal 1)
  (.ifEqual (.field 2) (.literal 1) (.literal 2)
  (.ifEqual (.field 2) (.literal 2) (.field 3)
  (.ifEqual (.field 2) (.literal 3) (.add (.field 3) (.literal 1)) (.literal 0))))

def tagExpr : E4 :=
  .ifEqual (.field 2) (.literal 5)
    (.ifLess (.field 3) (.field 1) (.literal 0) (.literal 1))
  (.ifEqual (.field 2) (.literal 6) (.literal 1)
  (.ifEqual (.field 2) (.literal 4) (.literal 2) (.literal 3)))

def arity (pad : Nat) (s : State) := (nodeEnv pad).evaluate arityExpr s
def cutoff (pad : Nat) (s : State) := (nodeEnv pad).evaluate cutoffExpr s
def tag (pad : Nat) (s : State) := (nodeEnv pad).evaluate tagExpr s
def inputIndex (s : State) := s.value
def constantBit (_ : State) := 0

def arityMachine (pad : Nat) := (nodeEnv pad).compile arityExpr
def cutoffMachine (pad : Nat) := (nodeEnv pad).compile cutoffExpr
def tagMachine (pad : Nat) := (nodeEnv pad).compile tagExpr

def inputMachine : WordLinearWitness nodeEncoding Computability.encodeNat inputIndex := nodeField 3
def constantMachine : WordLinearWitness nodeEncoding Computability.encodeNat constantBit := literal nodeEncoding 0

/-- Runtime copy test: the finite disjunction chooses the fixed copy value,
then the existing periodic power predicate tests that copy against `2^i % m`. -/
noncomputable def runtimeWeight (m : Nat) (hm : 0 < m) : PresburgerPredicates.Predicate :=
  Predicate.anyFin m fun k => .conj (.eq 0 1 0 k.val) (PowerWeightPredicates.weightPredicate m hm k.val)

theorem runtimeWeight_correct (m : Nat) (hm : 0 < m) (q : Nat × Nat × Nat) :
    (runtimeWeight m hm).eval q = decide (q.2.1 < 2^q.2.2 % m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [runtimeWeight, Predicate.eval_anyFin, PresburgerPredicates.Predicate.eval, Bool.and_eq_true,
    decide_eq_true_eq, AffineQueries.form, zero_mul, one_mul, zero_add, add_zero,
    PowerWeightPredicates.weightPredicate_correct]
  constructor
  · rintro ⟨k,hk,h⟩
    have he : q.2.1 = k.val := by exact_mod_cast hk
    simpa [he] using h
  · intro h
    have hk : q.2.1 < m := Nat.lt_of_lt_of_le h (Nat.le_of_lt (Nat.mod_lt _ hm))
    exact ⟨⟨q.2.1,hk⟩,rfl,h⟩

/-- Semantic total transition on raw states. -/
def next (pad modulus residue : Nat) (s : State) (slot : Nat) : State :=
  let same c v := ⟨s.exponent,s.width,c,v⟩
  match s.code with
  | 0 => if slot % modulus = residue % modulus then same 1 slot else same 6 0
  | 1 => if slot = 0 then same 2 s.value else same 4 s.value
  | 2 | 3 =>
      let i := slot / 2^pad; let copy := slot % 2^pad
      if i < s.width ∧ copy < 2^i % modulus then same 5 i else same 6 0
  | 4 => same 3 s.value
  | _ => same 6 0

/-- Build a state record from four actual numeric component witnesses. -/
def stateRecord {X : Type} {ix : X → List Bool} (f : X → State)
    (W : ∀ i : Fin 4, WordLinearWitness ix Computability.encodeNat (fun x => fields (f x) i)) :
    WordLinearWitness ix nodeEncoding f :=
  (WordLinearWitness.record 4 (fun i x => fields (f x) i) W).outputCongr nodeEncoding f (by intro; rfl)

/-- Actual transition machine. All branches preserve the charged radix field;
HIGH/LOW decode the padded slot and finite Presburger programs decide residue
and periodic weight conditions. -/
noncomputable def childMachine (pad modulus residue : Nat) (hm : 0 < modulus) :
    WordLinearWitness childEncoding nodeEncoding (fun q => next pad modulus residue q.1 q.2) := by
  let E := childEnv pad
  let same (c : Nat) (v : E5) : (State × Nat) → State := fun q =>
    ⟨q.1.exponent,q.1.width,c,E.evaluate v q⟩
  let build (c : Nat) (v : E5) : WordLinearWitness childEncoding nodeEncoding (same c v) := by
    apply stateRecord
    intro i
    refine Fin.cases (childField 0) (Fin.cases (childField 1)
      (Fin.cases (literal childEncoding c) (Fin.cases (E.compile v) (fun j => Fin.elim0 j)))) i
  let codeEq (c : Nat) := E.compilePredicate (.equal (.field 2) (.literal c))
  let slotZero := E.compilePredicate (.equal (.field 4) (.literal 0))
  let R := NumericAdapter.numericTriple (literal childEncoding 0) (literal childEncoding 0) (childField 4)
  let residueTest : BoolLinearWitness childEncoding (fun q => decide (q.2 % modulus = residue % modulus)) :=
    (R.thenBool (Predicate.rem modulus 0 0 1 residue hm).tripleWitness).congr (by
      intro q
      simp [Function.comp_apply, PresburgerPredicates.Predicate.eval, AffineQueries.form,
        fields])
  let indexW := E.compile (.high 0 (.field 4))
  let copyW := E.compile (.low 0 (.field 4))
  let Q := NumericAdapter.numericTriple (childField 1) copyW indexW
  let weightTest : BoolLinearWitness childEncoding (fun q => decide (q.2 / 2^pad < q.1.width ∧ q.2 % 2^pad < 2^(q.2 / 2^pad)%modulus)) :=
    ((NumericAdapter.less indexW (childField 1)).combine
      (Q.thenBool (runtimeWeight modulus hm).tripleWitness) (· && ·)).congr (by
        intro q
        simp [Function.comp_apply, runtimeWeight_correct, E, childEnv,
          Environment.evaluate, Expr.eval, fields, Bool.and_eq_true, decide_eq_true_eq])
  let rootW := WordLinearWitness.ite residueTest (build 1 (.field 4)) (build 6 (.literal 0))
  let equalW := WordLinearWitness.ite slotZero (build 2 (.field 3)) (build 4 (.field 3))
  let weightedW := WordLinearWitness.ite weightTest (build 5 (.high 0 (.field 4))) (build 6 (.literal 0))
  let negW := build 3 (.field 3)
  let falseW := build 6 (.literal 0)
  let W := WordLinearWitness.ite (codeEq 0) rootW
    (WordLinearWitness.ite (codeEq 1) equalW
      (WordLinearWitness.ite (codeEq 2) weightedW
        (WordLinearWitness.ite (codeEq 3) weightedW
          (WordLinearWitness.ite (codeEq 4) negW falseW))))
  exact W.outputCongr nodeEncoding (fun q => next pad modulus residue q.1 q.2) (by
    rintro ⟨⟨e,w,c,v⟩,slot⟩
    by_cases hc : c < 5
    · interval_cases c <;>
        simp [W, codeEq, rootW, equalW, weightedW, negW, falseW, same, next, E,
          childEnv, Environment.evaluate, Environment.evaluatePredicate, Expr.eval,
          NumericExpression.Predicate.eval, fields]
    · have h0 : c ≠ 0 := by omega
      have h1 : c ≠ 1 := by omega
      have h2 : c ≠ 2 := by omega
      have h3 : c ≠ 3 := by omega
      have h4 : c ≠ 4 := by omega
      simp [W, codeEq, rootW, equalW, weightedW, negW, falseW, same, next, E,
        childEnv, Environment.evaluate, Environment.evaluatePredicate, Expr.eval,
        NumericExpression.Predicate.eval, fields, h0,h1,h2,h3,h4])

def powerMachine (d : Nat) : WordLinearWitness nodeEncoding Computability.encodeNat
    (fun s => 2^(s.exponent*d)) := by
  let P := (nodeField 0).outputCongr (fun k => Computability.encodeNat (2^k))
    State.exponent (by intro s; simp [fields])
  let A := (PowerAffine.witness 0 0 d 0).reindex (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat _ (by intro s; simp [Nat.mul_comm])

def descriptor (pad modulus residue : Nat) (hm : 0 < modulus) :
    Formula.DescriptorQueryMachine.Descriptor State 4 where
  fields := fields
  tag := tag pad
  arity := arity pad
  cutoff := cutoff pad
  inputIndex := inputIndex
  constantBit := constantBit
  child := next pad modulus residue
  exponent := State.exponent
  tagMachine := tagMachine pad
  arityMachine := arityMachine pad
  cutoffMachine := cutoffMachine pad
  inputMachine := inputMachine
  constantMachine := constantMachine
  childMachine := childMachine pad modulus residue hm
  powerMachine := powerMachine

end
end RV.Extensions.UniformTC0.Routes.LIA.ConstantCongruenceDescriptorQuery
