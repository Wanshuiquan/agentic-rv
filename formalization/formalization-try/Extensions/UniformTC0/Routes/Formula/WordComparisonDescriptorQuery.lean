module

public import Extensions.UniformTC0.Routes.Arithmetic.WordComparisonMachine
public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect
public import Extensions.UniformTC0.Routes.Machines.PowerAffineRun

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.WordComparisonDescriptorQuery

open RV.Extensions
open Machines Machines.NumericExpression
open Formula.DescriptorQueryMachine
open WordComparisonDescriptor WordComparisonMachine
open ArithmeticSourceDescriptor
noncomputable section

/-- A comparison node with its input width and a dyadic radix exponent.  The
numeric constructor coordinates are intentionally raw so the child operation
is total on every serialized word; `Related` identifies the canonical states. -/
@[ext] structure State where
  exponent : Nat
  width : Nat
  tagCode : Nat
  side : Nat
  index : Nat
  deriving DecidableEq

def fields (s : State) : Fin 5 → Nat :=
  ![2^s.exponent, s.width, s.tagCode, s.side, s.index]

def ofNode (exponent : Nat) (d : Node w) : State :=
  ⟨exponent, w, code d 0, code d 1, code d 2⟩

@[simp] theorem fields_ofNode (exponent : Nat) (d : Node w) :
    fields (ofNode exponent d) = ![2^exponent, w, code d 0, code d 1, code d 2] := rfl

/-- The old transition machine consumes width, three constructor coordinates,
and a slot. -/
def machineRecord (s : State) (slot : Nat) : Fin 5 → Nat :=
  ![s.width,s.tagCode,s.side,s.index,slot]

@[simp] theorem machineRecord_ofNode (exponent : Nat) (d : Node w) (slot : Nat) :
    machineRecord (ofNode exponent d) slot = record d slot := rfl

abbrev nodeEncoding := Formula.DescriptorQueryMachine.nodeEncoding fields
abbrev childEncoding := Formula.DescriptorQueryMachine.childEncoding fields

def nodeField (i : Fin 5) :
    WordLinearWitness nodeEncoding Computability.encodeNat (fun s => fields s i) :=
  (RecordProjection.witness i).reindex nodeEncoding fields (by intro s; rfl)

def childField (i : Fin 6) :
    WordLinearWitness childEncoding Computability.encodeNat
      (fun q => Fin.append (fields q.1) ![q.2] i) :=
  (RecordProjection.witness i).reindex childEncoding
    (fun q => Fin.append (fields q.1) ![q.2]) (by intro q; rfl)

def numericLiteral {X : Type} (ix : X → List Bool) (n : Nat) :
    WordLinearWitness ix Computability.encodeNat (fun _ => n) :=
  (WordConstant.witness ix (Computability.encodeNat n)).outputCongr
    Computability.encodeNat (fun _ => n) (by intro x; rfl)

/-- Actual projection from descriptor fields to the existing comparison node
machine, with a canonical zero slot. -/
def nodeMachineRecord :
    WordLinearWitness nodeEncoding RecordProjection.encodeRecord
      (fun s => machineRecord s 0) := by
  let f : Fin 5 → State → Nat :=
    ![State.width,State.tagCode,State.side,State.index,fun _ => 0]
  have W : ∀ i, WordLinearWitness nodeEncoding Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases (nodeField 1) (Fin.cases (nodeField 2)
      (Fin.cases (nodeField 3) (Fin.cases (nodeField 4)
        (Fin.cases (numericLiteral nodeEncoding 0) (fun j => Fin.elim0 j))))) i
  exact (WordLinearWitness.record 5 f W).outputCongr
    RecordProjection.encodeRecord (fun s => machineRecord s 0) (by intro s; rfl)

/-- Actual projection from the descriptor child input to the existing five
field comparison transition input. -/
def childMachineRecord :
    WordLinearWitness childEncoding RecordProjection.encodeRecord
      (fun q => machineRecord q.1 q.2) := by
  let f : Fin 5 → (State × Nat) → Nat :=
    ![fun q => q.1.width, fun q => q.1.tagCode, fun q => q.1.side,
      fun q => q.1.index, Prod.snd]
  have W : ∀ i, WordLinearWitness childEncoding Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases (childField 1) (Fin.cases (childField 2)
      (Fin.cases (childField 3) (Fin.cases (childField 4)
        (Fin.cases (childField 5) (fun j => Fin.elim0 j))))) i
  exact (WordLinearWitness.record 5 f W).outputCongr
    RecordProjection.encodeRecord (fun q => machineRecord q.1 q.2) (by intro q; rfl)

/-- Total numeric child transition. Valid semantic slots produce the exact
canonical child; arbitrary slots remain a well-formed raw descriptor state. -/
def child (s : State) (slot : Nat) : State :=
  let r := fun i => environment.evaluate (childRecord i) (machineRecord s slot)
  ⟨s.exponent, r 0, r 1, r 2, r 3⟩

@[simp] theorem child_ofNode (exponent : Nat) (d : Node w)
    (slot : Fin (arity d)) :
    child (ofNode exponent d) slot.val = ofNode exponent (children d slot) := by
  have h := evaluate_childRecord d slot
  apply State.ext <;> simp [child, ofNode]
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

/-- The actual comparison transition followed by a charged reconstruction of
all descriptor fields, including the preserved dyadic radix. -/
def childMachine :
    WordLinearWitness childEncoding nodeEncoding (fun q => child q.1 q.2) := by
  let T := childMachineRecord.comp stepWitness
  let f : Fin 5 → (State × Nat) → Nat := fun i q => fields (child q.1 q.2) i
  have W : ∀ i, WordLinearWitness childEncoding Computability.encodeNat (f i) := by
    intro i
    refine Fin.cases (childField 0) (Fin.cases (T.comp (RecordProjection.witness 0))
      (Fin.cases (T.comp (RecordProjection.witness 1))
        (Fin.cases (T.comp (RecordProjection.witness 2))
          (Fin.cases (T.comp (RecordProjection.witness 3)) (fun j => Fin.elim0 j))))) i
  exact (WordLinearWitness.record 5 f W).outputCongr nodeEncoding
    (fun q => child q.1 q.2) (by intro q; rfl)


def tag (s : State) : Nat := environment.evaluate kindExpr (machineRecord s 0)
def nodeArity (s : State) : Nat := environment.evaluate arityExpr (machineRecord s 0)
def nodeCutoff (s : State) : Nat := environment.evaluate cutoffExpr (machineRecord s 0)
def nodeInput (s : State) : Nat := environment.evaluate inputIndexExpr (machineRecord s 0)
def constantBit (s : State) : Nat := if s.tagCode = 10 then 1 else 0

def tagMachine : WordLinearWitness nodeEncoding Computability.encodeNat tag :=
  nodeMachineRecord.comp kindWitness

def arityMachine : WordLinearWitness nodeEncoding Computability.encodeNat nodeArity :=
  nodeMachineRecord.comp arityWitness

def cutoffMachine : WordLinearWitness nodeEncoding Computability.encodeNat nodeCutoff :=
  nodeMachineRecord.comp cutoffWitness

def inputMachine : WordLinearWitness nodeEncoding Computability.encodeNat nodeInput :=
  nodeMachineRecord.comp inputIndexWitness

abbrev NE := Expr 5 0

def nodeEnvironment : Environment nodeEncoding 5 0 where
  value := fun i s => fields s i
  exponent := Fin.elim0
  valueMachine := nodeField
  powerMachine := fun i => Fin.elim0 i

def constantMachine : WordLinearWitness nodeEncoding Computability.encodeNat constantBit :=
  (nodeEnvironment.compile (.ifEqual (.field 2) (.literal 10) (.literal 1) (.literal 0))).outputCongr
    Computability.encodeNat constantBit (by intro s; rfl)

/-- Since field zero is already the canonical word `2^exponent`, a fixed
PowerAffine transducer computes every required radix power. -/
def powerMachine (d : Nat) :
    WordLinearWitness nodeEncoding Computability.encodeNat
      (fun s => 2^(s.exponent*d)) := by
  let P := (nodeField 0).outputCongr (fun k => Computability.encodeNat (2^k))
    State.exponent (by intro s; simp [fields])
  let A := (PowerAffine.witness 0 0 d 0).reindex
    (fun k => Computability.encodeNat (2^k)) id (by intro k; simp)
  exact (P.comp A).outputCongr Computability.encodeNat
    (fun s => 2^(s.exponent*d)) (by intro s; simp [Nat.mul_comm])

/-- Complete generic descriptor backed only by the concrete numeric machines. -/
def descriptor : Formula.DescriptorQueryMachine.Descriptor State 5 where
  fields := fields
  tag := tag
  arity := nodeArity
  cutoff := nodeCutoff
  inputIndex := nodeInput
  constantBit := constantBit
  child := child
  exponent := State.exponent
  tagMachine := tagMachine
  arityMachine := arityMachine
  cutoffMachine := cutoffMachine
  inputMachine := inputMachine
  constantMachine := constantMachine
  childMachine := childMachine
  powerMachine := powerMachine

@[simp] theorem tag_ofNode (exponent : Nat) (d : Node w) :
    tag (ofNode exponent d) = sourceTag (realize d) := by
  cases d <;> rfl

@[simp] theorem arity_ofNode (exponent : Nat) (d : Node w) :
    nodeArity (ofNode exponent d) = arity d := evaluate_arity d 0

@[simp] theorem cutoff_ofNode (exponent : Nat) (d : Node w) :
    nodeCutoff (ofNode exponent d) = cutoff d := evaluate_cutoff d 0

@[simp] theorem input_ofNode (exponent : Nat) (side : Bool) (i : Fin w) :
    nodeInput (ofNode exponent (.input side i)) =
      (WordComparisonDescriptor.inputIndex side i).val := by
  cases side <;> simp [nodeInput, machineRecord, ofNode, Environment.evaluate,
    WordComparisonMachine.environment, Expr.eval, inputIndexExpr, record,
    WordComparisonMachine.code, WordComparisonDescriptor.inputIndex] <;> omega

@[simp] theorem constant_ofNode (exponent : Nat) :
    constantBit (ofNode exponent (Node.truth : Node w)) = 1 := by
  rfl

/-- Semantic contract for one fixed operand width and radix exponent. -/
def related (w exponent : Nat) (C : ThresholdCircuit (w+w)) (s : State) : Prop :=
  ∃ d : Node w, C = realize d ∧ s = ofNode exponent d

def contract (w exponent : Nat) :
    Formula.DescriptorQueryMachine.SourceContract descriptor (w+w) where
  Related := related w exponent
  tag := by
    rintro C s ⟨d,rfl,rfl⟩
    simpa [descriptor, sourceTag, WordComparisonDescriptor.tag] using tag_ofNode exponent d
  arity := by
    rintro C s ⟨d,rfl,rfl⟩
    simpa [descriptor] using (arity_realize d).symm
  cutoff := by
    rintro C s ⟨d,rfl,rfl⟩
    simpa [descriptor] using (cutoff_realize d).symm
  input := by
    rintro i s ⟨d,hd,rfl⟩
    rw [transition_correct] at hd
    cases d <;> simp [transition, descriptor] at hd ⊢
    all_goals omega
  constant := by
    rintro b s ⟨d,hd,rfl⟩
    rw [transition_correct] at hd
    cases d <;> simp [transition, descriptor, constantBit, ofNode,
      WordComparisonMachine.code] at hd ⊢
    all_goals assumption
  child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    let j : Fin (arity d) := Fin.cast (arity_realize d) i
    refine ⟨children d j, ?_, ?_⟩
    · have hi : i = ⟨j.val, by rw [arity_realize]; exact j.isLt⟩ := by
        apply Fin.ext
        rfl
      rw [hi]
      exact child_realize d j
    · have hv : j.val = i.val := rfl
      simpa [descriptor, hv] using child_ofNode exponent d j
  exponent_child := by
    rintro C s ⟨d,rfl,rfl⟩ i
    rfl

@[simp] theorem related_equal_root (w exponent : Nat) :
    (contract w exponent).Related (realize (.equal : Node w)) (ofNode exponent (.equal : Node w)) :=
  ⟨(.equal : Node w),rfl,rfl⟩

@[simp] theorem related_less_root (w exponent : Nat) :
    (contract w exponent).Related (realize (.less : Node w)) (ofNode exponent (.less : Node w)) :=
  ⟨(.less : Node w),rfl,rfl⟩

/-- The comparison arity is bounded by `max width 2`; the extra binary bound
covers internal pair nodes even at widths zero and one. -/
theorem contract_arity_lt (hw : max w 2 < 2^exponent)
    {C : ThresholdCircuit (w+w)} {s : State}
    (h : (contract w exponent).Related C s) :
    ArithmeticSourceDescriptor.arity C < 2^descriptor.exponent s := by
  rcases h with ⟨d,rfl,rfl⟩
  rw [arity_realize]
  change WordComparisonDescriptor.arity d < 2^exponent
  have hw' : w < 2^exponent := lt_of_le_of_lt (Nat.le_max_left w 2) hw
  have htwo : 2 < 2^exponent := lt_of_le_of_lt (Nat.le_max_right w 2) hw
  have hexp : exponent ≠ 0 := by intro hz; subst exponent; simp at htwo
  cases d <;> simp [WordComparisonDescriptor.arity, hw', htwo, hexp]


inductive Root where | equal | less
  deriving DecidableEq

def rootNode (r : Root) (w : Nat) : Node w :=
  match r with | .equal => .equal | .less => .less

def rootState (r : Root) (exponent width : Nat) : State :=
  ofNode exponent (rootNode r width)

def equalRoot (exponent width : Nat) : State := rootState .equal exponent width
def lessRoot (exponent width : Nat) : State := rootState .less exponent width

def terminalState (exponent width : Nat) (side : Bool) (i : Fin width) : State :=
  ofNode exponent (.input side i)

@[simp] theorem terminal_inputIndex (exponent width : Nat) (side : Bool) (i : Fin width) :
    descriptor.inputIndex (terminalState exponent width side i) = (inputIndex side i).val := by
  simp [descriptor, terminalState]

@[simp] theorem related_terminal (exponent width : Nat) (side : Bool) (i : Fin width) :
    (contract width exponent).Related (realize (.input side i))
      (terminalState exponent width side i) := ⟨.input side i,rfl,rfl⟩

/-- Build either comparison root from separately computed radix and width
fields. The radix witness emits the canonical word `2^exponent`. -/
def rootWitness {X : Type} {ix : X → List Bool} (r : Root)
    (exponent width : X → Nat)
    (P : WordLinearWitness ix Computability.encodeNat (fun x => 2^(exponent x)))
    (W : WordLinearWitness ix Computability.encodeNat width) :
    WordLinearWitness ix nodeEncoding (fun x => rootState r (exponent x) (width x)) := by
  let f : Fin 5 → X → Nat := fun i x => fields (rootState r (exponent x) (width x)) i
  have F : ∀ i, WordLinearWitness ix Computability.encodeNat (f i) := by
    intro i
    cases r with
    | equal =>
      refine Fin.cases P (Fin.cases W
        (Fin.cases (numericLiteral ix 0)
          (Fin.cases (numericLiteral ix 0)
            (Fin.cases (numericLiteral ix 0) (fun j => Fin.elim0 j))))) i
    | less =>
      refine Fin.cases P (Fin.cases W
        (Fin.cases (numericLiteral ix 1)
          (Fin.cases (numericLiteral ix 0)
            (Fin.cases (numericLiteral ix 0) (fun j => Fin.elim0 j))))) i
  exact (WordLinearWitness.record 5 f F).outputCongr nodeEncoding
    (fun x => rootState r (exponent x) (width x)) (by intro x; rfl)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.WordComparisonDescriptorQuery
