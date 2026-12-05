module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorAllCellsMachine
public import Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorSimpleMachine
public import Extensions.UniformTC0.Routes.Leaves.ValidatorQueryNumeric
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorQuery

open Model Machines
open RV.Extensions.UniformTC0.Routes.Machines
open RV.Extensions.UniformTC0.Routes.Machines.NumericExpression
open RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
noncomputable section
variable {σ : Vocabulary} {n k : Nat}

def finiteLookup11 (key : Expr 11 1) : (count : Nat) →
    (Fin count → Nat) → Expr 11 1
  | 0, _ => .literal 0
  | count+1, table => .ifEqual key (.literal count)
      (.literal (table ⟨count, by omega⟩))
      (finiteLookup11 key count (fun i => table i.castSucc))

theorem evaluate_finiteLookup11 (values : Fin 11 → Nat) (powers : Fin 1 → Nat)
    (key : Expr 11 1) (count : Nat) (table : Fin count → Nat) :
    Expr.eval values powers (finiteLookup11 key count table) =
      if h : Expr.eval values powers key < count then
        table ⟨Expr.eval values powers key,h⟩ else 0 := by
  induction count with
  | zero => simp [finiteLookup11, Expr.eval]
  | succ count ih =>
      by_cases heq : Expr.eval values powers key = count
      · subst_vars
        simp [finiteLookup11, Expr.eval, ih]
      · by_cases hlt : Expr.eval values powers key < count
        · simp [finiteLookup11, Expr.eval, heq, ih, hlt] <;> omega
        · have hge : count + 1 ≤ Expr.eval values powers key := by omega
          simp [finiteLookup11, Expr.eval, heq, ih, hlt, hge] <;> omega


theorem sourceChild_eq_of_eq {a : Nat} {C D : ThresholdCircuit a}
    (h : C = D) (i : Fin (Arithmetic.ArithmeticSourceDescriptor.arity C)) :
    Arithmetic.ArithmeticSourceDescriptor.child C i =
      Arithmetic.ArithmeticSourceDescriptor.child D
        (Fin.cast (congrArg Arithmetic.ArithmeticSourceDescriptor.arity h) i) := by
  subst D
  rfl

structure SimpleState (σ : Vocabulary) (n : Nat) where
  level : Nat
  node : ValidatorDescriptorSimple.Node σ n (Layout.capacity level)

def simpleFields {σ : Vocabulary} {n : Nat} (s : SimpleState σ n) : Fin 5 → Nat :=
  ![2^s.level, ValidatorDescriptorSimpleMachine.code s.node 0,
    ValidatorDescriptorSimpleMachine.code s.node 1,
    ValidatorDescriptorSimpleMachine.code s.node 2,
    ValidatorDescriptorSimpleMachine.code s.node 3]

def simpleNodeEnv {σ : Vocabulary} {n : Nat} :
    Environment (nodeEncoding (simpleFields (σ := σ) (n := n))) 5 1 where
  value := fun i s => simpleFields s i
  exponent := fun _ s => s.level
  valueMachine := fun i => (RecordProjection.witness i).reindex
    (nodeEncoding (simpleFields (σ := σ) (n := n))) simpleFields (by intro s; rfl)
  powerMachine := fun _ =>
    let P := (RecordProjection.witness (0 : Fin 5)).reindex
      (nodeEncoding (simpleFields (σ := σ) (n := n))) simpleFields (by intro s; rfl)
    P.outputCongr Computability.encodeNat (fun s : SimpleState σ n => 2^s.level)
      (by intro s; simp [simpleFields])

def simpleQueryRecord : Fin 6 → Expr 5 1 :=
  ![.field 0, .field 1, .field 2, .field 3, .field 4, .literal 0]

def simpleQueryMachine {σ : Vocabulary} {n : Nat} :
    WordLinearWitness (nodeEncoding (simpleFields (σ := σ) (n := n)))
      ValidatorDescriptorSimpleMachine.encoding
      (fun s => ValidatorDescriptorSimpleMachine.queryOf s.node 0) :=
  ((simpleNodeEnv (σ := σ) (n := n)).compileRecord 6 simpleQueryRecord).outputCongr
    ValidatorDescriptorSimpleMachine.encoding
    (fun s => ValidatorDescriptorSimpleMachine.queryOf s.node 0) (by
      intro s
      apply congrArg RecordProjection.encodeRecord
      funext i
      fin_cases i <;> simp [simpleNodeEnv, simpleQueryRecord, simpleFields,
        ValidatorDescriptorSimpleMachine.values,
        ValidatorDescriptorSimpleMachine.queryOf,
        NumericExpression.Environment.evaluate, NumericExpression.Expr.eval])

def simpleChild (s : SimpleState σ n) (slot : Nat) : SimpleState σ n :=
  if h : slot < ValidatorDescriptorSimple.arity s.node then
    ⟨s.level, ValidatorDescriptorSimple.children s.node ⟨slot,h⟩⟩
  else s

def simpleChildEnv {σ : Vocabulary} {n : Nat} :
    Environment (childEncoding (simpleFields (σ := σ) (n := n))) 6 1 where
  value := fun i q => Fin.append (simpleFields q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex
    (childEncoding (simpleFields (σ := σ) (n := n)))
    (fun q => Fin.append (simpleFields q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ =>
    let P := (RecordProjection.witness (0 : Fin 6)).reindex
      (childEncoding (simpleFields (σ := σ) (n := n)))
      (fun q => Fin.append (simpleFields q.1) ![q.2]) (by intro q; rfl)
    P.outputCongr Computability.encodeNat
      (fun q : SimpleState σ n × Nat => 2^q.1.level)
      (by intro q
          change Computability.encodeNat (simpleFields q.1 0) = _
          simp [simpleFields])

theorem simpleChild_evaluate {σ : Vocabulary} {n : Nat} (term : Expr 6 1)
    (s : SimpleState σ n) (slot : Nat) :
    (simpleChildEnv (σ := σ) (n := n)).evaluate term (s,slot) =
      ValidatorDescriptorSimpleMachine.environment.evaluate term
        (ValidatorDescriptorSimpleMachine.queryOf s.node slot) := by
  unfold NumericExpression.Environment.evaluate
  apply congrArg₂ (fun v p => NumericExpression.Expr.eval v p term)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    rfl

def simpleChildRecord (relationCount : Nat) : Fin 5 → Expr 6 1 :=
  fun i => ValidatorDescriptorSimpleMachine.totalNextRecord relationCount (Fin.castSucc i)

def simpleChildMachine {σ : Vocabulary} {n : Nat} :
    WordLinearWitness (childEncoding (simpleFields (σ := σ) (n := n)))
      (nodeEncoding simpleFields) (fun q => simpleChild q.1 q.2) := by
  let W := (simpleChildEnv (σ := σ) (n := n)).compileRecord 5
    (simpleChildRecord (Fintype.card σ.Rel))
  refine W.outputCongr (nodeEncoding simpleFields) (fun q => simpleChild q.1 q.2) ?_
  rintro ⟨s,slot⟩
  apply congrArg RecordProjection.encodeRecord
  funext i
  simp only [simpleChildRecord]
  by_cases h : slot < ValidatorDescriptorSimple.arity s.node
  · let j : Fin (ValidatorDescriptorSimple.arity s.node) := ⟨slot,h⟩
    have he := ValidatorDescriptorSimpleMachine.evaluate_totalNextRecord
      s.node j (Fin.castSucc i)
    have hn := ValidatorDescriptorSimpleMachine.evaluate_nextRecord
      s.node j (Fin.castSucc i)
    rw [simpleChild_evaluate, he, hn]
    unfold simpleChild
    rw [dif_pos h]
    fin_cases i <;> rfl
  · rw [simpleChild_evaluate]
    unfold ValidatorDescriptorSimpleMachine.totalNextRecord
    rw [NumericExpression.Environment.evaluate]
    simp only [NumericExpression.Expr.eval]
    have ha := ValidatorDescriptorSimpleMachine.evaluate_arityExpr s.node slot
    change NumericExpression.Expr.eval _ _
      (ValidatorDescriptorSimpleMachine.arityExpr (Fintype.card σ.Rel)) =
        ValidatorDescriptorSimple.arity s.node at ha
    rw [ha]
    have hs : NumericExpression.Expr.eval
        (fun i => ValidatorDescriptorSimpleMachine.environment.value i
          (ValidatorDescriptorSimpleMachine.queryOf s.node slot))
        (fun i => ValidatorDescriptorSimpleMachine.environment.exponent i
          (ValidatorDescriptorSimpleMachine.queryOf s.node slot))
        ValidatorDescriptorSimpleMachine.slot = slot := by rfl
    rw [hs, if_neg h]
    unfold simpleChild
    rw [dif_neg h]
    fin_cases i <;> simp [simpleFields,
      ValidatorDescriptorSimpleMachine.environment,
      ValidatorDescriptorSimpleMachine.queryOf,
      ValidatorDescriptorSimpleMachine.values,
      ValidatorDescriptorSimpleMachine.field,
      NumericExpression.Environment.evaluate,
      NumericExpression.Expr.eval]

def simplePowerMachine (σ : Vocabulary) (n d : Nat) :
    WordLinearWitness (nodeEncoding (simpleFields (σ := σ) (n := n)))
      Computability.encodeNat
      (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) := by
  let P := (RecordProjection.witness (0 : Fin 5)).reindex
    (nodeEncoding (simpleFields (σ := σ) (n := n))) simpleFields (by intro s; rfl)
  let e := (ValidatorQueryDescriptor.sizeBounds σ n).exponent
  let b := ValidatorQueryNumeric.exponentOffset σ n
  let A := P.outputCongr (fun k => Computability.encodeNat (2^k))
    (fun s : SimpleState σ n => s.level) (by intro s; simp [simpleFields])
  let PW : WordLinearWitness (fun k => Computability.encodeNat (2^k))
      Computability.encodeNat (fun k => 2^(d*e*k+d*b)) := by
    simpa using (Machines.PowerAffine.witness 0 0 (d*e) (d*b))
  exact (A.comp PW).outputCongr
    Computability.encodeNat
    (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) (by
      intro s
      apply congrArg Computability.encodeNat
      apply congrArg (fun x => 2^x)
      dsimp [e, b]
      unfold ValidatorQueryNumeric.exponentOffset
        ValidatorQueryDescriptor.radixExponent
      ring)

noncomputable def relationOrder (σ : Vocabulary) :
    Fin (Fintype.card σ.Rel) ≃ σ.Rel := (Fintype.equivFin σ.Rel).symm

def simpleDescriptor (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n : Nat) :
    Descriptor (SimpleState σ n) 5 where
  fields := simpleFields
  tag s := ValidatorDescriptorSimpleMachine.kindTagNode s.node
  arity s := ValidatorDescriptorSimple.arity s.node
  cutoff s := ValidatorDescriptorSimple.cutoff s.node
  inputIndex s := ValidatorDescriptorSimpleMachine.inputIndexNode order s.node
  constantBit _ := 0
  child := simpleChild
  exponent s := ValidatorQueryDescriptor.radixExponent σ n s.level
  tagMachine := ((simpleQueryMachine (σ := σ) (n := n)).comp
    ValidatorDescriptorSimpleMachine.tagWitness).outputCongr Computability.encodeNat
      (fun s => ValidatorDescriptorSimpleMachine.kindTagNode s.node) (by intro s; simp)
  arityMachine := ((simpleQueryMachine (σ := σ) (n := n)).comp
    (ValidatorDescriptorSimpleMachine.arityWitness (Fintype.card σ.Rel))).outputCongr
      Computability.encodeNat (fun s => ValidatorDescriptorSimple.arity s.node)
      (by intro s; simp)
  cutoffMachine := ((simpleQueryMachine (σ := σ) (n := n)).comp
    (ValidatorDescriptorSimpleMachine.cutoffWitness (Fintype.card σ.Rel))).outputCongr
      Computability.encodeNat (fun s => ValidatorDescriptorSimple.cutoff s.node)
      (by intro s; simp)
  inputMachine := ((simpleQueryMachine (σ := σ) (n := n)).comp
    (ValidatorDescriptorSimpleMachine.inputIndexWitness
      (Layout.relationSlots σ) (Layout.argumentSlots σ) (Layout.variableSlots n))).outputCongr
      Computability.encodeNat
      (fun s => ValidatorDescriptorSimpleMachine.inputIndexNode order s.node)
      (by
        intro s
        change Computability.encodeNat
          (ValidatorDescriptorSimpleMachine.environment.evaluate _
            (ValidatorDescriptorSimpleMachine.queryOf s.node 0)) = _
        rw [ValidatorDescriptorSimpleMachine.evaluate_inputIndexExpr])
  constantMachine := (simpleNodeEnv (σ := σ) (n := n)).compile (.literal 0)
  childMachine := simpleChildMachine
  powerMachine := simplePowerMachine σ n

@[simp] theorem simple_arity_realize
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorSimple.Node σ n (Layout.capacity k)) :
    Arithmetic.ArithmeticSourceDescriptor.arity
      (ValidatorDescriptorSimple.realize order d) = ValidatorDescriptorSimple.arity d := by
  cases d <;> rfl




def simpleRelated (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (C : ThresholdCircuit (Layout.width σ n k)) (s : SimpleState σ n) : Prop :=
  ∃ node : ValidatorDescriptorSimple.Node σ n (Layout.capacity k),
    s = ⟨k,node⟩ ∧ C = ValidatorDescriptorSimple.realize order node


def simpleContract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n k : Nat) :
    SourceContract (simpleDescriptor order n) (Layout.width σ n k) where
  Related := simpleRelated order k
  tag := by
    rintro C s ⟨node,rfl,rfl⟩
    cases node <;> rfl
  arity := by
    rintro C s ⟨node,rfl,rfl⟩
    exact simple_arity_realize order node |>.symm
  cutoff := by
    rintro C s ⟨node,rfl,rfl⟩
    cases node <;> rfl
  input := by
    rintro i s ⟨node,rfl,h⟩
    rw [ValidatorDescriptorSimple.transition_correct] at h
    cases node <;> simp [ValidatorDescriptorSimple.transition,
      simpleDescriptor, ValidatorDescriptorSimpleMachine.inputIndexNode] at h ⊢
    all_goals omega
  constant := by
    rintro b s ⟨node,rfl,h⟩
    rw [ValidatorDescriptorSimple.transition_correct] at h
    cases node <;> simp [ValidatorDescriptorSimple.transition] at h
  child := by
    rintro C s ⟨node,rfl,rfl⟩ i
    have hj : i.val < ValidatorDescriptorSimple.arity node := by
      rw [← simple_arity_realize order node]
      exact i.isLt
    let j : Fin (ValidatorDescriptorSimple.arity node) := ⟨i.val,hj⟩
    have hc : simpleChild ⟨k,node⟩ i.val =
        ⟨k, ValidatorDescriptorSimple.children node j⟩ := by
      unfold simpleChild
      rw [dif_pos hj]
    rw [show (simpleDescriptor order n).child ⟨k,node⟩ i.val =
      simpleChild ⟨k,node⟩ i.val by rfl, hc]
    refine ⟨ValidatorDescriptorSimple.children node j, rfl, ?_⟩
    let ip := Fin.cast (congrArg Arithmetic.ArithmeticSourceDescriptor.arity
      (ValidatorDescriptorSimple.transition_correct order node)) i
    calc
      Arithmetic.ArithmeticSourceDescriptor.child
          (ValidatorDescriptorSimple.realize order node) i =
        Arithmetic.ArithmeticSourceDescriptor.child
          (ValidatorDescriptorSimple.transition order node) ip :=
            sourceChild_eq_of_eq
              (ValidatorDescriptorSimple.transition_correct order node) i
      _ = ValidatorDescriptorSimple.realize order
          (ValidatorDescriptorSimple.children node j) := by
        cases node <;> simp [ip, ValidatorDescriptorSimple.transition,
          ValidatorDescriptorSimple.children] at i j ⊢
        all_goals try { fin_cases i <;> rfl }
        all_goals try { congr 4 <;> apply Fin.ext <;> rfl }
  exponent_child := by
    rintro C s ⟨node,rfl,rfl⟩ i
    have hj : i.val < ValidatorDescriptorSimple.arity node := by
      rw [← simple_arity_realize order node]
      exact i.isLt
    let j : Fin (ValidatorDescriptorSimple.arity node) := ⟨i.val,hj⟩
    simp [simpleDescriptor, simpleChild, hj]

theorem simpleContract_uniqueRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n k : Nat) :
    (simpleContract order n k).Related (ValidatorExplicit.uniqueQuery order)
      ⟨k, .uniqueRoot⟩ := ⟨.uniqueRoot,rfl,rfl⟩

theorem simpleContract_nonemptyRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n k : Nat) :
    (simpleContract order n k).Related (ValidatorExplicit.nonempty order)
      ⟨k, .nonemptyRoot⟩ := ⟨.nonemptyRoot,rfl,rfl⟩

theorem simpleContract_rowRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n k : Nat) :
    (simpleContract order n k).Related (ValidatorExplicit.rowOwner order)
      ⟨k, .rowRel⟩ := ⟨.rowRel,rfl,rfl⟩

theorem simpleContract_activeRoot (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (n k : Nat) :
    (simpleContract order n k).Related (ValidatorExplicit.queryActive order)
      ⟨k, .activeRoot⟩ := ⟨.activeRoot,rfl,rfl⟩


structure AllCellsState (σ : Vocabulary) (n : Nat) where
  level : Nat
  node : ValidatorDescriptorAllCells.Node σ n (Layout.capacity level)

def allCellsFields (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : AllCellsState σ n) : Fin 10 → Nat :=
  ![2^s.level, ValidatorDescriptorAllCellsMachine.code order s.node 0,
    ValidatorDescriptorAllCellsMachine.code order s.node 1,
    ValidatorDescriptorAllCellsMachine.code order s.node 2,
    ValidatorDescriptorAllCellsMachine.code order s.node 3,
    ValidatorDescriptorAllCellsMachine.code order s.node 4,
    ValidatorDescriptorAllCellsMachine.code order s.node 5,
    ValidatorDescriptorAllCellsMachine.code order s.node 6,
    ValidatorDescriptorAllCellsMachine.code order s.node 7,
    ValidatorDescriptorAllCellsMachine.relationArityOf order s.node]

def allCellsChildEnv (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Environment (childEncoding (allCellsFields (n := n) order)) 11 1 where
  value := fun i q => Fin.append (allCellsFields order q.1) ![q.2] i
  exponent := fun _ q => q.1.level
  valueMachine := fun i => (RecordProjection.witness i).reindex
    (childEncoding (allCellsFields (n := n) order))
    (fun q => Fin.append (allCellsFields order q.1) ![q.2]) (by intro q; rfl)
  powerMachine := fun _ =>
    let P := (RecordProjection.witness (0 : Fin 11)).reindex
      (childEncoding (allCellsFields (n := n) order))
      (fun q => Fin.append (allCellsFields order q.1) ![q.2]) (by intro q; rfl)
    P.outputCongr Computability.encodeNat
      (fun q : AllCellsState σ n × Nat => 2^q.1.level) (by
        intro q
        change Computability.encodeNat (allCellsFields order q.1 0) = _
        simp [allCellsFields])

@[simp] theorem append10_one_apply (v : Fin 10 → Nat) (x : Nat) (i : Fin 11) :
    Fin.append v ![x] i = if h : i.val < 10 then v ⟨i.val,h⟩ else x := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using Fin.append_right v ![x] (0 : Fin 1)
  · simp [show j.castSucc = Fin.castAdd 1 j by apply Fin.ext; rfl, Fin.append_left]

def allCellsRelationLookup (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) : Expr 11 1 :=
  finiteLookup11 (.field 10) (Fintype.card σ.Rel) (fun i => σ.arity (order i))

def allCellsLegacyRecord (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Fin 11 → Expr 11 1 :=
  ![.field 0, .field 1, .field 2, .field 3, .field 4, .field 5,
    .field 6, .field 7, .field 8, .field 10,
    .ifEqual (.field 1) (.literal 3) (allCellsRelationLookup order) (.field 9)]

def allCellsLegacyQueryMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (childEncoding (allCellsFields (n := n) order))
      ValidatorDescriptorAllCellsMachine.encoding
      (fun q => ValidatorDescriptorAllCellsMachine.queryOf order q.1.node q.2) := by
  let W := (allCellsChildEnv (n := n) order).compileRecord 11
    (allCellsLegacyRecord order)
  refine W.outputCongr ValidatorDescriptorAllCellsMachine.encoding
    (fun q => ValidatorDescriptorAllCellsMachine.queryOf order q.1.node q.2) ?_
  rintro ⟨s,slot⟩
  apply congrArg RecordProjection.encodeRecord
  funext i
  fin_cases i <;> simp [allCellsChildEnv, allCellsLegacyRecord,
    allCellsRelationLookup, allCellsFields,
    ValidatorDescriptorAllCellsMachine.values,
    ValidatorDescriptorAllCellsMachine.queryOf,
    ValidatorDescriptorAllCellsMachine.queryRelationArity,
    ValidatorDescriptorAllCellsMachine.relationArityOf,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval,
    evaluate_finiteLookup11, append10_one_apply]
  cases s.node <;> simp [ValidatorDescriptorAllCellsMachine.code,
    ValidatorDescriptorAllCellsMachine.relationArityOf,
    ValidatorDescriptorAllCellsMachine.queryRelationArity, evaluate_finiteLookup11]

def allCellsNodeEnv (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Environment (nodeEncoding (allCellsFields (n := n) order)) 10 1 where
  value := fun i s => allCellsFields order s i
  exponent := fun _ s => s.level
  valueMachine := fun i => (RecordProjection.witness i).reindex
    (nodeEncoding (allCellsFields (n := n) order)) (allCellsFields order)
    (by intro s; rfl)
  powerMachine := fun _ =>
    let P := (RecordProjection.witness (0 : Fin 10)).reindex
      (nodeEncoding (allCellsFields (n := n) order)) (allCellsFields order)
      (by intro s; rfl)
    P.outputCongr Computability.encodeNat
      (fun s : AllCellsState σ n => 2^s.level) (by
        intro s
        change Computability.encodeNat (allCellsFields order s 0) = _
        simp [allCellsFields])

def allCellsAppendZeroRecord : Fin 11 → Expr 10 1 := fun i =>
  if h : i.val < 10 then .field ⟨i.val,h⟩ else .literal 0

def allCellsAppendZero (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (nodeEncoding (allCellsFields (n := n) order))
      (childEncoding (allCellsFields order)) (fun s : AllCellsState σ n => (s,0)) := by
  refine ((allCellsNodeEnv (n := n) order).compileRecord 11
    allCellsAppendZeroRecord).outputCongr (childEncoding (allCellsFields order))
      (fun s : AllCellsState σ n => (s,0)) ?_
  intro s
  apply congrArg RecordProjection.encodeRecord
  funext i
  fin_cases i <;> simp [allCellsAppendZeroRecord, allCellsNodeEnv,
    allCellsFields, NumericExpression.Environment.evaluate, NumericExpression.Expr.eval, append10_one_apply]

def allCellsNodeQueryMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (nodeEncoding (allCellsFields (n := n) order))
      ValidatorDescriptorAllCellsMachine.encoding
      (fun s => ValidatorDescriptorAllCellsMachine.queryOf order s.node 0) :=
  (allCellsAppendZero (n := n) order).comp (allCellsLegacyQueryMachine order)



def allCellsChild (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (s : AllCellsState σ n) (slot : Nat) : AllCellsState σ n :=
  if h : slot < ValidatorDescriptorAllCells.arity s.node then
    ⟨s.level, ValidatorDescriptorAllCells.children order s.node ⟨slot,h⟩⟩
  else s

def allCellsStepped (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (q : AllCellsState σ n × Nat) : Fin 11 → Nat := fun i =>
  ValidatorDescriptorAllCellsMachine.environment.evaluate
    (ValidatorDescriptorAllCellsMachine.totalNextRecord (Fintype.card σ.Rel) n
      (Layout.argumentSlots σ) i)
    (ValidatorDescriptorAllCellsMachine.queryOf order q.1.node q.2)

theorem evaluate_totalNextRecord_invalid
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k))
    (slot : Nat) (h : ValidatorDescriptorAllCells.arity d ≤ slot) (i : Fin 11) :
    ValidatorDescriptorAllCellsMachine.environment.evaluate
      (ValidatorDescriptorAllCellsMachine.totalNextRecord (Fintype.card σ.Rel) n
        (Layout.argumentSlots σ) i)
      (ValidatorDescriptorAllCellsMachine.queryOf order d slot) =
      ValidatorDescriptorAllCellsMachine.values
        (ValidatorDescriptorAllCellsMachine.queryOf order d slot) i := by
  unfold ValidatorDescriptorAllCellsMachine.totalNextRecord
  change (if slot < ValidatorDescriptorAllCellsMachine.environment.evaluate
      (ValidatorDescriptorAllCellsMachine.arityExpr (Fintype.card σ.Rel) n
        (Layout.argumentSlots σ))
      (ValidatorDescriptorAllCellsMachine.queryOf order d slot) then _ else _) = _
  rw [ValidatorDescriptorAllCellsMachine.evaluate_arityExpr]
  simp [h, ValidatorDescriptorAllCellsMachine.environment,
    ValidatorDescriptorAllCellsMachine.field,
    NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]

def allCellsStepLegacy (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (childEncoding (allCellsFields (n := n) order))
      RecordProjection.encodeRecord (allCellsStepped order) :=
  ((allCellsLegacyQueryMachine (n := n) order).comp
    (ValidatorDescriptorAllCellsMachine.totalStepWitness
      (Fintype.card σ.Rel) n (Layout.argumentSlots σ))).outputCongr
      RecordProjection.encodeRecord (allCellsStepped order) (by intro q; rfl)

def allCellsDropIndex : Fin 10 → Fin 11 := ![0,1,2,3,4,5,6,7,8,10]

def allCellsDropSlot (v : Fin 11 → Nat) : Fin 10 → Nat :=
  fun i => v (allCellsDropIndex i)

def allCellsDropSlotWitness :
    WordLinearWitness (RecordProjection.encodeRecord : (Fin 11 → Nat) → List Bool)
      RecordProjection.encodeRecord allCellsDropSlot :=
  WordLinearWitness.record 10 (fun i v => allCellsDropSlot v i) (fun i =>
    (RecordProjection.witness (allCellsDropIndex i)).outputCongr
      Computability.encodeNat (fun v => allCellsDropSlot v i) (by intro v; rfl))

def allCellsChildMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    WordLinearWitness (childEncoding (allCellsFields (n := n) order))
      (nodeEncoding (allCellsFields order)) (fun q => allCellsChild order q.1 q.2) := by
  let W := (allCellsStepLegacy (n := n) order).comp allCellsDropSlotWitness
  refine W.outputCongr (nodeEncoding (allCellsFields order))
    (fun q => allCellsChild order q.1 q.2) ?_
  rintro ⟨s,slot⟩
  apply congrArg RecordProjection.encodeRecord
  funext i
  by_cases h : slot < ValidatorDescriptorAllCells.arity s.node
  · let j : Fin (ValidatorDescriptorAllCells.arity s.node) := ⟨slot,h⟩
    rw [show allCellsChild order s slot =
      ⟨s.level, ValidatorDescriptorAllCells.children order s.node j⟩ by
        unfold allCellsChild
        rw [dif_pos h]]
    have ht := ValidatorDescriptorAllCellsMachine.evaluate_totalNextRecord order
      s.node j (allCellsDropIndex i)
    have hn := ValidatorDescriptorAllCellsMachine.evaluate_nextRecord order
      s.node j (allCellsDropIndex i)
    fin_cases i <;> simpa [W, allCellsStepLegacy, allCellsStepped,
      allCellsDropSlotWitness, allCellsDropSlot, allCellsDropIndex, allCellsChild, h, j,
      allCellsFields, ValidatorDescriptorAllCellsMachine.values,
      ValidatorDescriptorAllCellsMachine.stateOf] using ht.trans hn
  · rw [show allCellsChild order s slot = s by
      unfold allCellsChild
      rw [dif_neg h]]
    have hle : ValidatorDescriptorAllCells.arity s.node ≤ slot := by omega
    have hq : ValidatorDescriptorAllCellsMachine.queryRelationArity order s.node slot =
        ValidatorDescriptorAllCellsMachine.relationArityOf order s.node := by
      generalize hd : s.node = d
      cases d <;> simp [hd, ValidatorDescriptorAllCells.arity,
        ValidatorDescriptorAllCellsMachine.queryRelationArity,
        ValidatorDescriptorAllCellsMachine.relationArityOf] at h ⊢ <;> omega
    have ht := evaluate_totalNextRecord_invalid order s.node slot hle (allCellsDropIndex i)
    fin_cases i <;> try { simpa [W, allCellsStepLegacy, allCellsStepped,
      allCellsDropSlotWitness, allCellsDropSlot, allCellsDropIndex, allCellsFields,
      ValidatorDescriptorAllCellsMachine.queryOf,
      ValidatorDescriptorAllCellsMachine.values, hq] using ht }




def allCellsPowerMachine (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (d : Nat) :
    WordLinearWitness (nodeEncoding (allCellsFields (n := n) order))
      Computability.encodeNat
      (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) := by
  let P := (RecordProjection.witness (0 : Fin 10)).reindex
    (nodeEncoding (allCellsFields (n := n) order)) (allCellsFields order)
    (by intro s; rfl)
  let e := (ValidatorQueryDescriptor.sizeBounds σ n).exponent
  let b := ValidatorQueryNumeric.exponentOffset σ n
  let A := P.outputCongr (fun k => Computability.encodeNat (2^k))
    (fun s : AllCellsState σ n => s.level) (by
      intro s
      change Computability.encodeNat (allCellsFields order s 0) = _
      simp [allCellsFields])
  let PW : WordLinearWitness (fun k => Computability.encodeNat (2^k))
      Computability.encodeNat (fun k => 2^(d*e*k+d*b)) := by
    simpa using (Machines.PowerAffine.witness 0 0 (d*e) (d*b))
  exact (A.comp PW).outputCongr Computability.encodeNat
    (fun s => 2^(ValidatorQueryDescriptor.radixExponent σ n s.level*d)) (by
      intro s
      apply congrArg Computability.encodeNat
      apply congrArg (fun x => 2^x)
      dsimp [e,b]
      unfold ValidatorQueryNumeric.exponentOffset ValidatorQueryDescriptor.radixExponent
      ring)

def allCellsDescriptor (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    Descriptor (AllCellsState σ n) 10 where
  fields := allCellsFields order
  tag s := ValidatorDescriptorAllCellsMachine.kindTagNode s.node
  arity s := ValidatorDescriptorAllCells.arity s.node
  cutoff s := ValidatorDescriptorAllCells.cutoff s.node
  inputIndex s := ValidatorDescriptorAllCellsMachine.inputIndexNode order s.node
  constantBit s := ValidatorDescriptorAllCellsMachine.environment.evaluate
    ValidatorDescriptorAllCellsMachine.constBitExpr
    (ValidatorDescriptorAllCellsMachine.queryOf order s.node 0)
  child := allCellsChild order
  exponent s := ValidatorQueryDescriptor.radixExponent σ n s.level
  tagMachine := ((allCellsNodeQueryMachine (n := n) order).comp
    ValidatorDescriptorAllCellsMachine.tagWitness).outputCongr Computability.encodeNat
      (fun s => ValidatorDescriptorAllCellsMachine.kindTagNode s.node) (by intro s; simp)
  arityMachine := ((allCellsNodeQueryMachine (n := n) order).comp
    (ValidatorDescriptorAllCellsMachine.arityWitness (Fintype.card σ.Rel) n
      (Layout.argumentSlots σ))).outputCongr Computability.encodeNat
      (fun s => ValidatorDescriptorAllCells.arity s.node) (by intro s; simp)
  cutoffMachine := ((allCellsNodeQueryMachine (n := n) order).comp
    (ValidatorDescriptorAllCellsMachine.cutoffWitness (Fintype.card σ.Rel) n
      (Layout.argumentSlots σ))).outputCongr Computability.encodeNat
      (fun s => ValidatorDescriptorAllCells.cutoff s.node) (by intro s; simp)
  inputMachine := ((allCellsNodeQueryMachine (n := n) order).comp
    (ValidatorDescriptorAllCellsMachine.inputIndexWitness
      (Layout.relationSlots σ) (Layout.argumentSlots σ)
      (Layout.variableSlots n))).outputCongr Computability.encodeNat
      (fun s => ValidatorDescriptorAllCellsMachine.inputIndexNode order s.node) (by
        intro s
        change Computability.encodeNat
          (ValidatorDescriptorAllCellsMachine.environment.evaluate _
            (ValidatorDescriptorAllCellsMachine.queryOf order s.node 0)) = _
        rw [ValidatorDescriptorAllCellsMachine.evaluate_inputIndexExpr])
  constantMachine := ((allCellsNodeQueryMachine (n := n) order).comp
    ValidatorDescriptorAllCellsMachine.constBitWitness).outputCongr
      Computability.encodeNat
      (fun s => ValidatorDescriptorAllCellsMachine.environment.evaluate
        ValidatorDescriptorAllCellsMachine.constBitExpr
        (ValidatorDescriptorAllCellsMachine.queryOf order s.node 0)) (by intro s; rfl)
  childMachine := allCellsChildMachine order
  powerMachine := allCellsPowerMachine order



@[simp] theorem allCells_arity_realize
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (d : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k)) :
    Arithmetic.ArithmeticSourceDescriptor.arity
      (ValidatorDescriptorAllCells.realize order d) = ValidatorDescriptorAllCells.arity d := by
  cases d <;> rfl




def allCellsRelated (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (C : ThresholdCircuit (Layout.width σ n k)) (s : AllCellsState σ n) : Prop :=
  ∃ node : ValidatorDescriptorAllCells.Node σ n (Layout.capacity k),
    s = ⟨k,node⟩ ∧ C = ValidatorDescriptorAllCells.realize order node

set_option maxHeartbeats 3000000 in
def allCellsContract (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    SourceContract (allCellsDescriptor (n := n) order) (Layout.width σ n k) where
  Related := allCellsRelated order k
  tag := by
    rintro C s ⟨node,rfl,rfl⟩
    cases node <;> rfl
  arity := by
    rintro C s ⟨node,rfl,rfl⟩
    exact allCells_arity_realize order node |>.symm
  cutoff := by
    rintro C s ⟨node,rfl,rfl⟩
    cases node <;> rfl
  input := by
    rintro i s ⟨node,rfl,h⟩
    rw [ValidatorDescriptorAllCells.transition_correct] at h
    cases node <;> simp [ValidatorDescriptorAllCells.transition,
      allCellsDescriptor, ValidatorDescriptorAllCellsMachine.inputIndexNode,
      ValidatorExplicit.inputWire,
      ValidatorDescriptorAllCellsMachine.environment,
      ValidatorDescriptorAllCellsMachine.constBitExpr,
      ValidatorDescriptorAllCellsMachine.onTag, ValidatorDescriptorAllCellsMachine.tag,
      ValidatorDescriptorAllCellsMachine.field, ValidatorDescriptorAllCellsMachine.values,
      ValidatorDescriptorAllCellsMachine.queryOf,
      ValidatorDescriptorAllCellsMachine.queryRelationArity,
      ValidatorDescriptorAllCellsMachine.relationArityOf,
      ValidatorDescriptorAllCellsMachine.code,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval] at h ⊢
    all_goals omega
  constant := by
    rintro b s ⟨node,rfl,h⟩
    rw [ValidatorDescriptorAllCells.transition_correct] at h
    cases node <;> simp_all [ValidatorDescriptorAllCells.transition, allCellsDescriptor,
      ValidatorExplicit.inputWire,
      ValidatorDescriptorAllCellsMachine.environment,
      ValidatorDescriptorAllCellsMachine.constBitExpr,
      ValidatorDescriptorAllCellsMachine.onTag, ValidatorDescriptorAllCellsMachine.tag,
      ValidatorDescriptorAllCellsMachine.field, ValidatorDescriptorAllCellsMachine.values,
      ValidatorDescriptorAllCellsMachine.queryOf,
      ValidatorDescriptorAllCellsMachine.queryRelationArity,
      ValidatorDescriptorAllCellsMachine.relationArityOf,
      ValidatorDescriptorAllCellsMachine.code,
      NumericExpression.Environment.evaluate, NumericExpression.Expr.eval]
  child := by
    rintro C s ⟨node,rfl,rfl⟩ i
    have hj : i.val < ValidatorDescriptorAllCells.arity node := by
      rw [← allCells_arity_realize order node]
      exact i.isLt
    let j : Fin (ValidatorDescriptorAllCells.arity node) := ⟨i.val,hj⟩
    have hc : allCellsChild order ⟨k,node⟩ i.val =
        ⟨k, ValidatorDescriptorAllCells.children order node j⟩ := by
      unfold allCellsChild
      rw [dif_pos hj]
    rw [show (allCellsDescriptor (n := n) order).child ⟨k,node⟩ i.val =
      allCellsChild order ⟨k,node⟩ i.val by rfl, hc]
    refine ⟨ValidatorDescriptorAllCells.children order node j, rfl, ?_⟩
    let ip := Fin.cast (congrArg Arithmetic.ArithmeticSourceDescriptor.arity
      (ValidatorDescriptorAllCells.transition_correct order node)) i
    calc
      Arithmetic.ArithmeticSourceDescriptor.child
          (ValidatorDescriptorAllCells.realize order node) i =
        Arithmetic.ArithmeticSourceDescriptor.child
          (ValidatorDescriptorAllCells.transition order node) ip :=
            sourceChild_eq_of_eq
              (ValidatorDescriptorAllCells.transition_correct order node) i
      _ = ValidatorDescriptorAllCells.realize order
          (ValidatorDescriptorAllCells.children order node j) := by
        cases node <;> simp [ip, ValidatorDescriptorAllCells.transition,
          ValidatorDescriptorAllCells.children] at i j ⊢
        case relationArg ri ii jj =>
          have hip : ip = j := Fin.ext (by rfl)
          subst j
          rfl
        all_goals try { fin_cases i <;> rfl }
        all_goals try { congr 5 <;> apply Fin.ext <;> rfl }
  exponent_child := by
    rintro C s ⟨node,rfl,rfl⟩ i
    have hj : i.val < ValidatorDescriptorAllCells.arity node := by
      rw [← allCells_arity_realize order node]
      exact i.isLt
    let j : Fin (ValidatorDescriptorAllCells.arity node) := ⟨i.val,hj⟩
    simp [allCellsDescriptor, allCellsChild, hj]

theorem allCellsContract_root
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (allCellsContract (n := n) order k).Related
      (ValidatorExplicit.allCellsCanonical order) ⟨k,.root⟩ := ⟨.root,rfl,rfl⟩



end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorDescriptorQuery
