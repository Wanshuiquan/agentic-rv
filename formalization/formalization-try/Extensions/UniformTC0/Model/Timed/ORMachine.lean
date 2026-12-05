module

public import Extensions.UniformTC0.Model.Timed.LocalCompare
public import Extensions.UniformTC0.Model.Timed.ORFamily

@[expose] public section

namespace RV.Extensions.UniformTC0.Model.Timed

open RV.Extensions.UniformTC0.Model

/-- The unbounded-OR family satisfies the structural circuit conditions. -/
theorem orFamily_wellFormed (n : Nat) : (orFamily n).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gate index hkind child
    by_cases hg : gate.val < n
    · have hne : gate.val ≠ n := by omega
      simp [orFamily, hne]
    · simp [orFamily, hg] at hkind
  · intro gate value hkind child
    by_cases hg : gate.val < n <;> simp [orFamily, hg] at hkind
  · intro gate hkind
    by_cases hg : gate.val < n <;> simp [orFamily, hg] at hkind
  · intro gate cutoff hkind
    by_cases hg : gate.val < n
    · simp [orFamily, hg] at hkind
    · have hgate : gate.val = n := by
        have hlt := gate.isLt
        simp [orFamily] at hlt
        omega
      simp [orFamily, hgate] at hkind
      subst cutoff
      omega

/-- Every edge goes from the output to an input, so depth is at most one. -/
theorem orFamily_depthOne (n : Nat) : (orFamily n).DepthAtMost 1 := by
  intro parent child path
  cases path with
  | cons hedge tail =>
      cases tail with
      | cons hedge' tail' =>
          simp [orFamily] at hedge hedge'
          omega

/-- The output of the unbounded-OR circuit is true exactly when some input is
true. -/
theorem orFamily_accepts (n : Nat) (input : Fin n → Bool) :
    (orFamily n).Accepts input ↔ ∃ index, input index = true := by
  constructor
  · rintro ⟨valuation, heval, hout⟩
    have heq := heval (orFamily n).output
    rw [IndexedCircuit.GateEquation, orFamily_kind_output] at heq
    simp only at heq
    have hfan : 0 < (orFamily n).trueFanIn valuation (orFamily n).output := by
      have hcut : 1 ≤ (orFamily n).trueFanIn valuation (orFamily n).output := by
        have : decide (1 ≤ (orFamily n).trueFanIn valuation (orFamily n).output) = true := by
          rw [← heq]
          exact hout
        exact of_decide_eq_true this
      omega
    rw [IndexedCircuit.trueFanIn, Finset.sum_pos_iff] at hfan
    rcases hfan with ⟨child, _, hchild⟩
    have hc : (orFamily n).edge (orFamily n).output child = true ∧
        valuation child = true := by
      split at hchild <;> simp_all
    have hlt : child.val < n := by
      have := of_decide_eq_true hc.1
      exact this.2
    have hgate := heval child
    rw [IndexedCircuit.GateEquation, orFamily_kind_input n child hlt] at hgate
    simp only at hgate
    exact ⟨⟨child.val, hlt⟩, by rw [← hgate]; exact hc.2⟩
  · rintro ⟨index, hinput⟩
    let valuation := (orFamily n).evaluation input
    refine ⟨valuation, (orFamily n).evaluation_isEvaluation input, ?_⟩
    change (orFamily n).evaluation input (orFamily n).output = true
    rw [(orFamily n).evaluation_eq input (orFamily n).output,
      orFamily_kind_output]
    simp only
    rw [(orFamily n).trueFanIn_evaluation_eq input (orFamily n).output]
    rw [decide_eq_true]
    have hpos : 0 < (orFamily n).trueFanIn valuation (orFamily n).output := by
      rw [IndexedCircuit.trueFanIn, Finset.sum_pos_iff]
      let child : Fin (orFamily n).gateCount :=
        ⟨index.val, by simp [orFamily]⟩
      refine ⟨child, Finset.mem_univ _, ?_⟩
      have heval : valuation child = true := by
        change (orFamily n).evaluation input child = true
        rw [(orFamily n).evaluation_eq input child]
        simp [orFamily, child, index.isLt, hinput]
      have hedge : (orFamily n).edge (orFamily n).output child = true := by
        simp [orFamily, child, index.isLt]
      simp [hedge, heval]
    exact hpos

/-- The language recognized by the unbounded-OR family. -/
def orLanguage (word : List Bool) : Prop := true ∈ word

theorem orLanguage_ofFn (n : Nat) (input : Fin n → Bool) :
    orLanguage (List.ofFn input) ↔ ∃ index, input index = true := by
  simp [orLanguage, List.mem_ofFn', Set.mem_range]

end RV.Extensions.UniformTC0.Model.Timed

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing
open RV.Extensions.UniformTC0.Model

inductive Stack where
  | input | markers | nPrimary | nSecondary | gatePrimary | gateSecondary | argument | output
deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.input, .markers, .nPrimary, .nSecondary, .gatePrimary, .gateSecondary, .argument, .output]
  (by intro s; cases s <;> simp)

inductive Label where
  | tag0 | tag1 | tag2 | constValue | unary | payloadN | payloadGate | payloadArg
  | comparePrimary | compareInput | compareEdge | cleanup
deriving DecidableEq

instance : Fintype Label := Fintype.ofList
  [.tag0, .tag1, .tag2, .constValue, .unary, .payloadN, .payloadGate, .payloadArg,
    .comparePrimary, .compareInput, .compareEdge, .cleanup]
  (by intro l; cases l <;> simp)

inductive FieldPos where | first | second | third
deriving DecidableEq

instance : Fintype FieldPos :=
  Fintype.ofList [.first, .second, .third] (by intro p; cases p <;> simp)

inductive ArgClass where | empty | one | bad
deriving DecidableEq

instance : Fintype ArgClass :=
  Fintype.ofList [.empty, .one, .bad] (by intro a; cases a <;> simp)

structure TagBits where
  tag0 : Bool := false
  tag1 : Bool := false
  tag2 : Bool := false
deriving DecidableEq, Fintype

structure PrimaryData where
  heads : Option Bool × Option Bool := (none, none)
  relation : LocalCompare.Relation := .equal
deriving DecidableEq, Fintype

structure SecondaryData where
  heads : Option Bool × Option Bool := (none, none)
  relation : LocalCompare.Relation := .equal
  cleanupEmpty : Bool := true
deriving DecidableEq, Fintype

structure State where
  remembered : Option Bool := none
  tags : TagBits := {}
  pos : FieldPos := .first
  primaryData : PrimaryData := {}
  secondaryData : SecondaryData := {}
  argClass : ArgClass := .empty
deriving DecidableEq, Fintype

def initialState : State := {}

def remember (s : State) (bit : Option Bool) := { s with remembered := bit }
def rememberedTrue (s : State) := s.remembered.getD false

def setTag0 (s : State) (bit : Option Bool) := { s with tags := { s.tags with tag0 := bit.getD false } }
def setTag1 (s : State) (bit : Option Bool) := { s with tags := { s.tags with tag1 := bit.getD false } }
def setTag2 (s : State) (bit : Option Bool) := { s with tags := { s.tags with tag2 := bit.getD false } }
def ignoreBit (s : State) (_ : Option Bool) := s

def isConstTag (s : State) := !s.tags.tag0 && s.tags.tag1 && s.tags.tag2

def hasThird (s : State) :=
  (!s.tags.tag0 && s.tags.tag1 && !s.tags.tag2) || (s.tags.tag0 && !s.tags.tag1 && s.tags.tag2) ||
    (s.tags.tag0 && s.tags.tag1 && !s.tags.tag2)

def markerEmpty (s : State) := s.remembered.isNone

def payloadLabel (s : State) := match s.pos with
  | .first => Label.payloadN
  | .second => Label.payloadGate
  | .third => Label.payloadArg

def nextField (s : State) := match s.pos with
  | .first => { s with pos := .second, remembered := none }
  | .second => { s with pos := .third, remembered := none }
  | .third => s

def finalField (s : State) := match s.pos with
  | .first => false
  | .second => !hasThird s
  | .third => true

def immediateFalse (s : State) :=
  (!s.tags.tag0 && s.tags.tag1 && s.tags.tag2) || (s.tags.tag0 && !s.tags.tag1 && !s.tags.tag2)

def updateArgClass (s : State) (bit : Bool) : State :=
  let cls := match s.argClass with
    | .empty => if bit then .one else .bad
    | .one | .bad => .bad
  { s with argClass := cls }

def rememberedBit (s : State) := s.remembered.getD false

def rememberPrimaryLeft (s : State) (bit : Option Bool) :=
  { s with primaryData := { s.primaryData with heads := (bit, s.primaryData.heads.2) } }

def updateRelation (old : LocalCompare.Relation) (left right : Option Bool) :=
  match left, right with
  | none, none => old
  | some l, some r => LocalCompare.refine old l r
  | some _, none => LocalCompare.Relation.greater
  | none, some _ => LocalCompare.Relation.less

def rememberPrimaryRight (s : State) (bit : Option Bool) :=
  { s with primaryData :=
      { heads := (s.primaryData.heads.1, bit)
        relation := updateRelation s.primaryData.relation s.primaryData.heads.1 bit } }

def rememberSecondaryLeft (s : State) (bit : Option Bool) :=
  { s with secondaryData :=
      { s.secondaryData with heads := (bit, s.secondaryData.heads.2) } }

def rememberSecondaryRight (s : State) (bit : Option Bool) :=
  { s with secondaryData :=
      { heads := (s.secondaryData.heads.1, bit)
        relation := updateRelation s.secondaryData.relation s.secondaryData.heads.1 bit
        cleanupEmpty := s.secondaryData.cleanupEmpty } }

def primaryEmpty (s : State) := s.primaryData.heads.1.isNone && s.primaryData.heads.2.isNone
def secondaryEmpty (s : State) := s.secondaryData.heads.1.isNone && s.secondaryData.heads.2.isNone

def isGateExists (s : State) := !s.tags.tag0 && !s.tags.tag1 && !s.tags.tag2
def isOutput (s : State) := !s.tags.tag0 && !s.tags.tag1 && s.tags.tag2
def isInput (s : State) := !s.tags.tag0 && s.tags.tag1 && !s.tags.tag2
def isThreshold (s : State) := s.tags.tag0 && !s.tags.tag1 && s.tags.tag2

def primaryAnswer (s : State) : Bool :=
  if isGateExists s then decide (s.primaryData.relation ≠ .greater)
  else if isOutput s then decide (s.primaryData.relation = .equal)
  else if isThreshold s then decide (s.primaryData.relation = .equal ∧ s.argClass = .one)
  else false

def secondaryAnswer (s : State) : Bool :=
  if isInput s then decide (s.primaryData.relation = .less ∧ s.secondaryData.relation = .equal)
  else decide (s.primaryData.relation = .equal ∧ s.secondaryData.relation = .less)

def needsInputCompare (s : State) := isInput s
def needsEdgeCompare (s : State) := s.tags.tag0 && s.tags.tag1 && !s.tags.tag2

def cleanupState : State := { initialState with secondaryData.cleanupEmpty := true }

def noteCleanup (s : State) (symbol : Option Bool) : State :=
  { s with secondaryData.cleanupEmpty := s.secondaryData.cleanupEmpty && symbol.isNone }

def resetCleanup (s : State) : State := { s with secondaryData.cleanupEmpty := true }

def emit (answer : State → Bool) : TM2.Stmt (fun _ : Stack => Bool) Label State :=
  TM2.Stmt.push .output answer <| TM2.Stmt.load (fun _ => cleanupState) <|
    TM2.Stmt.goto (fun _ => .cleanup)

def afterFinal : TM2.Stmt (fun _ : Stack => Bool) Label State :=
  TM2.Stmt.branch immediateFalse (emit (fun _ => false)) <|
    TM2.Stmt.goto (fun _ => .comparePrimary)

def afterPayload : TM2.Stmt (fun _ : Stack => Bool) Label State :=
  TM2.Stmt.branch finalField afterFinal <|
    TM2.Stmt.load nextField <| TM2.Stmt.goto (fun _ => .unary)

def afterPrimary : TM2.Stmt (fun _ : Stack => Bool) Label State :=
  TM2.Stmt.branch needsInputCompare (TM2.Stmt.goto (fun _ => .compareInput)) <|
    TM2.Stmt.branch needsEdgeCompare (TM2.Stmt.goto (fun _ => .compareEdge)) <|
      emit primaryAnswer

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .tag0
  σ := State
  initialState := ORQueryMachine.initialState
  m
    | .tag0 => TM2.Stmt.pop .input setTag0 <| TM2.Stmt.goto (fun _ => .tag1)
    | .tag1 => TM2.Stmt.pop .input setTag1 <| TM2.Stmt.goto (fun _ => .tag2)
    | .tag2 => TM2.Stmt.pop .input setTag2 <| TM2.Stmt.branch isConstTag
        (TM2.Stmt.goto (fun _ => .constValue)) (TM2.Stmt.goto (fun _ => .unary))
    | .constValue => TM2.Stmt.pop .input ignoreBit <| TM2.Stmt.goto (fun _ => .unary)
    | .unary => TM2.Stmt.pop .input remember <| TM2.Stmt.branch rememberedTrue
        (TM2.Stmt.push .markers (fun _ => true) <| TM2.Stmt.goto (fun _ => .unary))
        (TM2.Stmt.peek .markers remember <| TM2.Stmt.branch markerEmpty
          (TM2.Stmt.branch finalField afterFinal <|
            TM2.Stmt.load nextField <| TM2.Stmt.goto (fun _ => .unary))
          (TM2.Stmt.goto payloadLabel))
    | .payloadN => TM2.Stmt.pop .markers ignoreBit <| TM2.Stmt.pop .input remember <|
        TM2.Stmt.push .nPrimary rememberedBit <| TM2.Stmt.push .nSecondary rememberedBit <|
          TM2.Stmt.peek .markers remember <| TM2.Stmt.branch markerEmpty afterPayload <|
            TM2.Stmt.goto (fun _ => .payloadN)
    | .payloadGate => TM2.Stmt.pop .markers ignoreBit <| TM2.Stmt.pop .input remember <|
        TM2.Stmt.push .gatePrimary rememberedBit <| TM2.Stmt.push .gateSecondary rememberedBit <|
          TM2.Stmt.peek .markers remember <| TM2.Stmt.branch markerEmpty afterPayload <|
            TM2.Stmt.goto (fun _ => .payloadGate)
    | .payloadArg => TM2.Stmt.pop .markers ignoreBit <| TM2.Stmt.pop .input remember <|
        TM2.Stmt.load (fun s => updateArgClass s (rememberedBit s)) <|
          TM2.Stmt.push .argument rememberedBit <| TM2.Stmt.peek .markers remember <|
            TM2.Stmt.branch markerEmpty afterPayload <| TM2.Stmt.goto (fun _ => .payloadArg)
    | .comparePrimary => TM2.Stmt.pop .gatePrimary rememberPrimaryLeft <|
        TM2.Stmt.pop .nPrimary rememberPrimaryRight <| TM2.Stmt.branch primaryEmpty afterPrimary <|
          TM2.Stmt.goto (fun _ => .comparePrimary)
    | .compareInput => TM2.Stmt.pop .argument rememberSecondaryLeft <|
        TM2.Stmt.pop .gateSecondary rememberSecondaryRight <|
          TM2.Stmt.branch secondaryEmpty (emit secondaryAnswer) <|
            TM2.Stmt.goto (fun _ => .compareInput)
    | .compareEdge => TM2.Stmt.pop .argument rememberSecondaryLeft <|
        TM2.Stmt.pop .nSecondary rememberSecondaryRight <|
          TM2.Stmt.branch secondaryEmpty (emit secondaryAnswer) <|
            TM2.Stmt.goto (fun _ => .compareEdge)
    | .cleanup => TM2.Stmt.pop .input noteCleanup <| TM2.Stmt.pop .markers noteCleanup <|
        TM2.Stmt.pop .nPrimary noteCleanup <| TM2.Stmt.pop .nSecondary noteCleanup <|
        TM2.Stmt.pop .gatePrimary noteCleanup <| TM2.Stmt.pop .gateSecondary noteCleanup <|
        TM2.Stmt.pop .argument noteCleanup <| TM2.Stmt.branch (fun s => s.secondaryData.cleanupEmpty)
          (TM2.Stmt.load (fun _ => initialState) TM2.Stmt.halt)
          (TM2.Stmt.load resetCleanup <| TM2.Stmt.goto (fun _ => .cleanup))

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing

def alphabetEquiv (stack : Stack) : machine.Γ stack ≃ Bool where
  toFun bit := bit
  invFun bit := bit
  left_inv _ := rfl
  right_inv _ := rfl

def cfg (label : Option Label) (state : State)
    (input markers nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.Cfg where
  l := label
  var := state
  stk
    | .input => input
    | .markers => markers
    | .nPrimary => nPrimary
    | .nSecondary => nSecondary
    | .gatePrimary => gatePrimary
    | .gateSecondary => gateSecondary
    | .argument => argument
    | .output => output

@[simp] theorem step_payloadN_more (s : State) (bit : Bool)
    (input markerTail nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .payloadN) s (bit :: input) (true :: true :: markerTail)
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (cfg (some .payloadN) (remember s (some true)) input (true :: markerTail)
        (bit :: nPrimary) (bit :: nSecondary) gatePrimary gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, remember,
    rememberedBit, markerEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_payloadGate_more (s : State) (bit : Bool)
    (input markerTail nPrimary nSecondary gatePrimary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .payloadGate) s (bit :: input) (true :: true :: markerTail)
      nPrimary nSecondary gatePrimary gateSecondary argument output) =
      some (cfg (some .payloadGate) (remember s (some true)) input (true :: markerTail)
        nPrimary nSecondary (bit :: gatePrimary) (bit :: gateSecondary) argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, remember,
    rememberedBit, markerEmpty, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine


namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing

@[simp] theorem step_comparePrimary_pair (s : State) (nBit gateBit : Bool)
    (input markers nTail nSecondary gateTail gateSecondary argument output : List Bool) :
    machine.step (cfg (some .comparePrimary) s input markers (nBit :: nTail) nSecondary
      (gateBit :: gateTail) gateSecondary argument output) =
      some (cfg (some .comparePrimary)
        (rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) (some nBit))
        input markers nTail nSecondary gateTail gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberPrimaryLeft,
    rememberPrimaryRight, primaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_comparePrimary_left (s : State) (gateBit : Bool)
    (input markers nSecondary gateTail gateSecondary argument output : List Bool) :
    machine.step (cfg (some .comparePrimary) s input markers [] nSecondary
      (gateBit :: gateTail) gateSecondary argument output) =
      some (cfg (some .comparePrimary)
        (rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) none)
        input markers [] nSecondary gateTail gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberPrimaryLeft,
    rememberPrimaryRight, primaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_comparePrimary_right (s : State) (nBit : Bool)
    (input markers nTail nSecondary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .comparePrimary) s input markers (nBit :: nTail) nSecondary
      [] gateSecondary argument output) =
      some (cfg (some .comparePrimary)
        (rememberPrimaryRight (rememberPrimaryLeft s none) (some nBit))
        input markers nTail nSecondary [] gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberPrimaryLeft,
    rememberPrimaryRight, primaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The state expected after the primary scanner has exhausted both operands. -/
def primaryResult (s : State) (gate n : List Bool) : State :=
  { s with primaryData :=
      { heads := (none, none)
        relation := LocalCompare.resultFrom s.primaryData.relation gate n } }

@[simp] theorem primaryResult_relation (s : State) (gate n : List Bool) :
    (primaryResult s gate n).primaryData.relation =
      LocalCompare.resultFrom s.primaryData.relation gate n := rfl

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing

/-- State obtained by repeatedly applying the primary scanner's two pop updates. -/
def primaryScanState : State → List Bool → List Bool → State
  | s, [], [] => rememberPrimaryRight (rememberPrimaryLeft s none) none
  | s, gateBit :: gate, [] =>
      primaryScanState (rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) none) gate []
  | s, [], nBit :: n =>
      primaryScanState (rememberPrimaryRight (rememberPrimaryLeft s none) (some nBit)) [] n
  | s, gateBit :: gate, nBit :: n =>
      primaryScanState
        (rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) (some nBit)) gate n
termination_by _ gate n => gate.length + n.length

/-- The exact configuration selected by `afterPrimary`. -/
def afterPrimaryCfg (s : State)
    (input markers nSecondary gateSecondary argument output : List Bool) : machine.Cfg :=
  if needsInputCompare s then
    cfg (some .compareInput) s input markers [] nSecondary [] gateSecondary argument output
  else if needsEdgeCompare s then
    cfg (some .compareEdge) s input markers [] nSecondary [] gateSecondary argument output
  else
    cfg (some .cleanup) cleanupState input markers [] nSecondary [] gateSecondary argument
      (primaryAnswer s :: output)

@[simp] theorem primaryEmpty_cleared (s : State) :
    primaryEmpty (rememberPrimaryRight (rememberPrimaryLeft s none) none) = true := rfl

@[simp] theorem needsInputCompare_cleared (s : State) :
    needsInputCompare (rememberPrimaryRight (rememberPrimaryLeft s none) none) =
      needsInputCompare s := rfl

@[simp] theorem needsEdgeCompare_cleared (s : State) :
    needsEdgeCompare (rememberPrimaryRight (rememberPrimaryLeft s none) none) =
      needsEdgeCompare s := rfl

@[simp] theorem step_comparePrimary_empty (s : State)
    (input markers nSecondary gateSecondary argument output : List Bool) :
    machine.step (cfg (some .comparePrimary) s input markers [] nSecondary [] gateSecondary
      argument output) =
      some (afterPrimaryCfg (rememberPrimaryRight (rememberPrimaryLeft s none) none)
        input markers nSecondary gateSecondary argument output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, afterPrimary, afterPrimaryCfg,
    emit, Function.update]
  by_cases hi : needsInputCompare s = true
  · simp [hi]
    congr 2
    funext stack
    cases stack <;> rfl
  · by_cases he : needsEdgeCompare s = true
    · simp [hi, he]
      congr 2
      funext stack
      cases stack <;> rfl
    · simp [hi, he]
      congr 2
      funext stack
      cases stack <;> rfl

/-- Exact run of the primary arbitrary-width comparison inside the OR query machine. -/
def comparePrimaryFrom (s : State) (gate n : List Bool)
    (input markers nSecondary gateSecondary argument output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .comparePrimary) s input markers n nSecondary gate gateSecondary argument output)
      (some (afterPrimaryCfg (primaryScanState s gate n)
        input markers nSecondary gateSecondary argument output))
      (max gate.length n.length + 1) :=
  match gate, n with
  | [], [] => by
      simpa [primaryScanState] using (show EvalsToInTime machine.step
        (cfg (some .comparePrimary) s input markers [] nSecondary [] gateSecondary argument output)
        (some (afterPrimaryCfg (rememberPrimaryRight (rememberPrimaryLeft s none) none)
          input markers nSecondary gateSecondary argument output)) 1 from
        { steps := 1
          evals_in_steps := step_comparePrimary_empty s input markers nSecondary gateSecondary
            argument output
          steps_le_m := le_rfl })
  | gateBit :: gate, [] => by
      let s' := rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) none
      have hStep : EvalsToInTime machine.step
          (cfg (some .comparePrimary) s input markers [] nSecondary (gateBit :: gate)
            gateSecondary argument output)
          (some (cfg (some .comparePrimary) s' input markers [] nSecondary gate
            gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := step_comparePrimary_left s gateBit input markers nSecondary gate
            gateSecondary argument output
          steps_le_m := le_rfl }
      have hRest := comparePrimaryFrom s' gate [] input markers nSecondary gateSecondary
        argument output
      have h := EvalsToInTime.trans machine.step 1 (max gate.length 0 + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [primaryScanState, s']
  | [], nBit :: n => by
      let s' := rememberPrimaryRight (rememberPrimaryLeft s none) (some nBit)
      have hStep : EvalsToInTime machine.step
          (cfg (some .comparePrimary) s input markers (nBit :: n) nSecondary []
            gateSecondary argument output)
          (some (cfg (some .comparePrimary) s' input markers n nSecondary []
            gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := step_comparePrimary_right s nBit input markers n nSecondary
            gateSecondary argument output
          steps_le_m := le_rfl }
      have hRest := comparePrimaryFrom s' [] n input markers nSecondary gateSecondary argument output
      have h := EvalsToInTime.trans machine.step 1 (max 0 n.length + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [primaryScanState, s']
  | gateBit :: gate, nBit :: n => by
      let s' := rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) (some nBit)
      have hStep : EvalsToInTime machine.step
          (cfg (some .comparePrimary) s input markers (nBit :: n) nSecondary (gateBit :: gate)
            gateSecondary argument output)
          (some (cfg (some .comparePrimary) s' input markers n nSecondary gate
            gateSecondary argument output)) 1 :=
        { steps := 1
          evals_in_steps := step_comparePrimary_pair s nBit gateBit input markers n nSecondary gate
            gateSecondary argument output
          steps_le_m := le_rfl }
      have hRest := comparePrimaryFrom s' gate n input markers nSecondary gateSecondary argument output
      have h := EvalsToInTime.trans machine.step 1 (max gate.length n.length + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [primaryScanState, s']
termination_by gate.length + n.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing

@[simp] theorem step_compareInput_pair (s : State) (leftBit rightBit : Bool)
    (input markers nSecondary left right output : List Bool) :
    machine.step (cfg (some .compareInput) s input markers [] nSecondary []
      (rightBit :: right) (leftBit :: left) output) =
      some (cfg (some .compareInput)
        (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) (some rightBit))
        input markers [] nSecondary [] right left output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_compareInput_left (s : State) (leftBit : Bool)
    (input markers nSecondary left output : List Bool) :
    machine.step (cfg (some .compareInput) s input markers [] nSecondary [] []
      (leftBit :: left) output) =
      some (cfg (some .compareInput)
        (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) none)
        input markers [] nSecondary [] [] left output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_compareInput_right (s : State) (rightBit : Bool)
    (input markers nSecondary right output : List Bool) :
    machine.step (cfg (some .compareInput) s input markers [] nSecondary []
      (rightBit :: right) [] output) =
      some (cfg (some .compareInput)
        (rememberSecondaryRight (rememberSecondaryLeft s none) (some rightBit))
        input markers [] nSecondary [] right [] output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_compareInput_empty (s : State)
    (input markers nSecondary output : List Bool) :
    machine.step (cfg (some .compareInput) s input markers [] nSecondary [] [] [] output) =
      some (cfg (some .cleanup) cleanupState input markers [] nSecondary [] [] []
        (secondaryAnswer (rememberSecondaryRight (rememberSecondaryLeft s none) none) :: output)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, emit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- State obtained by the secondary scanner on two arbitrary-width words. -/
def secondaryScanState : State → List Bool → List Bool → State
  | s, [], [] => rememberSecondaryRight (rememberSecondaryLeft s none) none
  | s, leftBit :: left, [] =>
      secondaryScanState (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) none) left []
  | s, [], rightBit :: right =>
      secondaryScanState (rememberSecondaryRight (rememberSecondaryLeft s none) (some rightBit)) [] right
  | s, leftBit :: left, rightBit :: right =>
      secondaryScanState
        (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) (some rightBit)) left right
termination_by _ left right => left.length + right.length

/-- Exact execution of the input-query secondary equality comparison. -/
def compareInputFrom (s : State) (left right : List Bool)
    (input markers nSecondary output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .compareInput) s input markers [] nSecondary [] right left output)
      (some (cfg (some .cleanup) cleanupState input markers [] nSecondary [] [] []
        (secondaryAnswer (secondaryScanState s left right) :: output)))
      (max left.length right.length + 1) :=
  match left, right with
  | [], [] => by
      simpa [secondaryScanState] using (show EvalsToInTime machine.step
        (cfg (some .compareInput) s input markers [] nSecondary [] [] [] output)
        (some (cfg (some .cleanup) cleanupState input markers [] nSecondary [] [] []
          (secondaryAnswer (rememberSecondaryRight (rememberSecondaryLeft s none) none) :: output))) 1 from
        { steps := 1
          evals_in_steps := step_compareInput_empty s input markers nSecondary output
          steps_le_m := le_rfl })
  | leftBit :: left, [] => by
      let s' := rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) none
      have hStep : EvalsToInTime machine.step
          (cfg (some .compareInput) s input markers [] nSecondary [] [] (leftBit :: left) output)
          (some (cfg (some .compareInput) s' input markers [] nSecondary [] [] left output)) 1 :=
        { steps := 1
          evals_in_steps := step_compareInput_left s leftBit input markers nSecondary left output
          steps_le_m := le_rfl }
      have hRest := compareInputFrom s' left [] input markers nSecondary output
      have h := EvalsToInTime.trans machine.step 1 (max left.length 0 + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [secondaryScanState, s']
  | [], rightBit :: right => by
      let s' := rememberSecondaryRight (rememberSecondaryLeft s none) (some rightBit)
      have hStep : EvalsToInTime machine.step
          (cfg (some .compareInput) s input markers [] nSecondary [] (rightBit :: right) [] output)
          (some (cfg (some .compareInput) s' input markers [] nSecondary [] right [] output)) 1 :=
        { steps := 1
          evals_in_steps := step_compareInput_right s rightBit input markers nSecondary right output
          steps_le_m := le_rfl }
      have hRest := compareInputFrom s' [] right input markers nSecondary output
      have h := EvalsToInTime.trans machine.step 1 (max 0 right.length + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [secondaryScanState, s']
  | leftBit :: left, rightBit :: right => by
      let s' := rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) (some rightBit)
      have hStep : EvalsToInTime machine.step
          (cfg (some .compareInput) s input markers [] nSecondary [] (rightBit :: right)
            (leftBit :: left) output)
          (some (cfg (some .compareInput) s' input markers [] nSecondary [] right left output)) 1 :=
        { steps := 1
          evals_in_steps := step_compareInput_pair s leftBit rightBit input markers nSecondary left right output
          steps_le_m := le_rfl }
      have hRest := compareInputFrom s' left right input markers nSecondary output
      have h := EvalsToInTime.trans machine.step 1 (max left.length right.length + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [secondaryScanState, s']
termination_by left.length + right.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

/-- The primary operational state carries the reusable comparator's result. -/
def primaryScanState_relation (s : State) (gate n : List Bool) :
    (primaryScanState s gate n).primaryData.relation =
      LocalCompare.resultFrom s.primaryData.relation gate n :=
  match gate, n with
  | [], [] => by simp [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight,
      updateRelation, LocalCompare.resultFrom]
  | gateBit :: gate, [] => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight, updateRelation,
        LocalCompare.resultFrom] using
        primaryScanState_relation
          (rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) none) gate []
  | [], nBit :: n => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight, updateRelation,
        LocalCompare.resultFrom] using
        primaryScanState_relation
          (rememberPrimaryRight (rememberPrimaryLeft s none) (some nBit)) [] n
  | gateBit :: gate, nBit :: n => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight, updateRelation,
        LocalCompare.resultFrom] using
        primaryScanState_relation
          (rememberPrimaryRight (rememberPrimaryLeft s (some gateBit)) (some nBit)) gate n
termination_by gate.length + n.length

/-- The secondary operational state carries the reusable comparator's result. -/
def secondaryScanState_relation (s : State) (left right : List Bool) :
    (secondaryScanState s left right).secondaryData.relation =
      LocalCompare.resultFrom s.secondaryData.relation left right :=
  match left, right with
  | [], [] => by simp [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight,
      updateRelation, LocalCompare.resultFrom]
  | leftBit :: left, [] => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight, updateRelation,
        LocalCompare.resultFrom] using
        secondaryScanState_relation
          (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) none) left []
  | [], rightBit :: right => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight, updateRelation,
        LocalCompare.resultFrom] using
        secondaryScanState_relation
          (rememberSecondaryRight (rememberSecondaryLeft s none) (some rightBit)) [] right
  | leftBit :: left, rightBit :: right => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight, updateRelation,
        LocalCompare.resultFrom] using
        secondaryScanState_relation
          (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) (some rightBit)) left right
termination_by left.length + right.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing

@[simp] theorem step_compareEdge_pair (s : State) (leftBit rightBit : Bool)
    (input markers left right gateSecondary output : List Bool) :
    machine.step (cfg (some .compareEdge) s input markers [] (rightBit :: right) []
      gateSecondary (leftBit :: left) output) =
      some (cfg (some .compareEdge)
        (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) (some rightBit))
        input markers [] right [] gateSecondary left output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_compareEdge_left (s : State) (leftBit : Bool)
    (input markers left gateSecondary output : List Bool) :
    machine.step (cfg (some .compareEdge) s input markers [] [] [] gateSecondary
      (leftBit :: left) output) =
      some (cfg (some .compareEdge)
        (rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) none)
        input markers [] [] [] gateSecondary left output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_compareEdge_right (s : State) (rightBit : Bool)
    (input markers right gateSecondary output : List Bool) :
    machine.step (cfg (some .compareEdge) s input markers [] (rightBit :: right) []
      gateSecondary [] output) =
      some (cfg (some .compareEdge)
        (rememberSecondaryRight (rememberSecondaryLeft s none) (some rightBit))
        input markers [] right [] gateSecondary [] output) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_compareEdge_empty (s : State)
    (input markers gateSecondary output : List Bool) :
    machine.step (cfg (some .compareEdge) s input markers [] [] [] gateSecondary [] output) =
      some (cfg (some .cleanup) cleanupState input markers [] [] [] gateSecondary []
        (secondaryAnswer (rememberSecondaryRight (rememberSecondaryLeft s none) none) :: output)) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, rememberSecondaryLeft,
    rememberSecondaryRight, secondaryEmpty, updateRelation, emit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Exact execution of the edge-query secondary strict comparison. -/
def compareEdgeFrom (s : State) (left right : List Bool)
    (input markers gateSecondary output : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .compareEdge) s input markers [] right [] gateSecondary left output)
      (some (cfg (some .cleanup) cleanupState input markers [] [] [] gateSecondary []
        (secondaryAnswer (secondaryScanState s left right) :: output)))
      (max left.length right.length + 1) :=
  match left, right with
  | [], [] => by
      simpa [secondaryScanState] using (show EvalsToInTime machine.step
        (cfg (some .compareEdge) s input markers [] [] [] gateSecondary [] output)
        (some (cfg (some .cleanup) cleanupState input markers [] [] [] gateSecondary []
          (secondaryAnswer (rememberSecondaryRight (rememberSecondaryLeft s none) none) :: output))) 1 from
        { steps := 1
          evals_in_steps := step_compareEdge_empty s input markers gateSecondary output
          steps_le_m := le_rfl })
  | leftBit :: left, [] => by
      let s' := rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) none
      have hStep : EvalsToInTime machine.step
          (cfg (some .compareEdge) s input markers [] [] [] gateSecondary (leftBit :: left) output)
          (some (cfg (some .compareEdge) s' input markers [] [] [] gateSecondary left output)) 1 :=
        { steps := 1
          evals_in_steps := step_compareEdge_left s leftBit input markers left gateSecondary output
          steps_le_m := le_rfl }
      have hRest := compareEdgeFrom s' left [] input markers gateSecondary output
      have h := EvalsToInTime.trans machine.step 1 (max left.length 0 + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [secondaryScanState, s']
  | [], rightBit :: right => by
      let s' := rememberSecondaryRight (rememberSecondaryLeft s none) (some rightBit)
      have hStep : EvalsToInTime machine.step
          (cfg (some .compareEdge) s input markers [] (rightBit :: right) [] gateSecondary [] output)
          (some (cfg (some .compareEdge) s' input markers [] right [] gateSecondary [] output)) 1 :=
        { steps := 1
          evals_in_steps := step_compareEdge_right s rightBit input markers right gateSecondary output
          steps_le_m := le_rfl }
      have hRest := compareEdgeFrom s' [] right input markers gateSecondary output
      have h := EvalsToInTime.trans machine.step 1 (max 0 right.length + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [secondaryScanState, s']
  | leftBit :: left, rightBit :: right => by
      let s' := rememberSecondaryRight (rememberSecondaryLeft s (some leftBit)) (some rightBit)
      have hStep : EvalsToInTime machine.step
          (cfg (some .compareEdge) s input markers [] (rightBit :: right) [] gateSecondary
            (leftBit :: left) output)
          (some (cfg (some .compareEdge) s' input markers [] right [] gateSecondary left output)) 1 :=
        { steps := 1
          evals_in_steps := step_compareEdge_pair s leftBit rightBit input markers left right
            gateSecondary output
          steps_le_m := le_rfl }
      have hRest := compareEdgeFrom s' left right input markers gateSecondary output
      have h := EvalsToInTime.trans machine.step 1 (max left.length right.length + 1) _ _ _ hStep hRest
      convert h using 1 <;> simp [secondaryScanState, s']
termination_by left.length + right.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open Computability StateTransition Turing

@[simp] theorem step_tag0 (s : State) (bit : Bool)
    (rest markers np ns gp gs arg out : List Bool) :
    machine.step (cfg (some .tag0) s (bit :: rest) markers np ns gp gs arg out) =
      some (cfg (some .tag1) (setTag0 s (some bit)) rest markers np ns gp gs arg out) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, setTag0, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_tag1 (s : State) (bit : Bool)
    (rest markers np ns gp gs arg out : List Bool) :
    machine.step (cfg (some .tag1) s (bit :: rest) markers np ns gp gs arg out) =
      some (cfg (some .tag2) (setTag1 s (some bit)) rest markers np ns gp gs arg out) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, setTag1, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

@[simp] theorem step_tag2 (s : State) (bit : Bool)
    (rest markers np ns gp gs arg out : List Bool) :
    machine.step (cfg (some .tag2) s (bit :: rest) markers np ns gp gs arg out) =
      let s' := setTag2 s (some bit)
      some (cfg (some (if isConstTag s' then .constValue else .unary)) s'
        rest markers np ns gp gs arg out) := by
  by_cases h : isConstTag (setTag2 s (some bit)) <;>
    simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, h, Function.update]
  all_goals congr 2; funext stack; cases stack <;> rfl

@[simp] theorem step_constValue (s : State) (bit : Bool)
    (rest markers np ns gp gs arg out : List Bool) :
    machine.step (cfg (some .constValue) s (bit :: rest) markers np ns gp gs arg out) =
      some (cfg (some .unary) s rest markers np ns gp gs arg out) := by
  simp [FinTM2.step, machine, cfg, TM2.step, TM2.stepAux, ignoreBit, Function.update]
  congr 2
  funext stack
  cases stack <;> rfl

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

@[simp] def primaryScanState_tags (s : State) (left right : List Bool) :
    (primaryScanState s left right).tags = s.tags :=
  match left, right with
  | [], [] => by simp [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight]
  | bit :: left, [] => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_tags
          (rememberPrimaryRight (rememberPrimaryLeft s (some bit)) none) left []
  | [], bit :: right => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_tags
          (rememberPrimaryRight (rememberPrimaryLeft s none) (some bit)) [] right
  | l :: left, r :: right => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_tags
          (rememberPrimaryRight (rememberPrimaryLeft s (some l)) (some r)) left right
termination_by left.length + right.length

@[simp] def primaryScanState_secondaryData (s : State) (left right : List Bool) :
    (primaryScanState s left right).secondaryData = s.secondaryData :=
  match left, right with
  | [], [] => by simp [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight]
  | bit :: left, [] => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_secondaryData
          (rememberPrimaryRight (rememberPrimaryLeft s (some bit)) none) left []
  | [], bit :: right => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_secondaryData
          (rememberPrimaryRight (rememberPrimaryLeft s none) (some bit)) [] right
  | l :: left, r :: right => by
      simpa [primaryScanState, rememberPrimaryLeft, rememberPrimaryRight] using
        primaryScanState_secondaryData
          (rememberPrimaryRight (rememberPrimaryLeft s (some l)) (some r)) left right
termination_by left.length + right.length

@[simp] def secondaryScanState_tags (s : State) (left right : List Bool) :
    (secondaryScanState s left right).tags = s.tags :=
  match left, right with
  | [], [] => by simp [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight]
  | bit :: left, [] => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight] using
        secondaryScanState_tags
          (rememberSecondaryRight (rememberSecondaryLeft s (some bit)) none) left []
  | [], bit :: right => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight] using
        secondaryScanState_tags
          (rememberSecondaryRight (rememberSecondaryLeft s none) (some bit)) [] right
  | l :: left, r :: right => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight] using
        secondaryScanState_tags
          (rememberSecondaryRight (rememberSecondaryLeft s (some l)) (some r)) left right
termination_by left.length + right.length

@[simp] def secondaryScanState_primaryData (s : State) (left right : List Bool) :
    (secondaryScanState s left right).primaryData = s.primaryData :=
  match left, right with
  | [], [] => by simp [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight]
  | bit :: left, [] => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight] using
        secondaryScanState_primaryData
          (rememberSecondaryRight (rememberSecondaryLeft s (some bit)) none) left []
  | [], bit :: right => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight] using
        secondaryScanState_primaryData
          (rememberSecondaryRight (rememberSecondaryLeft s none) (some bit)) [] right
  | l :: left, r :: right => by
      simpa [secondaryScanState, rememberSecondaryLeft, rememberSecondaryRight] using
        secondaryScanState_primaryData
          (rememberSecondaryRight (rememberSecondaryLeft s (some l)) (some r)) left right
termination_by left.length + right.length

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine
