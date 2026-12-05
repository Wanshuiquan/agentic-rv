module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryEncoding

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric
open ArithmeticSourceDescriptor

/-- Numeric information needed by the fixed-depth compiler at one source node. -/
structure Head where
  tag : ArithmeticSourceDescriptor.Tag
  arity : Nat
  cutoff : Nat
  input : Nat
  value : Bool
  deriving DecidableEq, Repr

/-- Pure finite dispatch on a decoded node. Fields irrelevant to the reported
`tag` are canonically zero/false. -/
def head {k : Nat} (node : Node k) : Head :=
  { tag := nodeTag node
    arity := DyadicMultiplicationNumeric.arity node
    cutoff := DyadicMultiplicationNumeric.cutoff node
    input := match node with | .rawInput index => index | _ => 0
    value := match node with | .constant value => value | _ => false }

/-- Root decoding uses only quotient/remainder by the dyadic output radix. -/
def rootNode? (k output : Nat) : Option (Node k) :=
  if h : output < outputWidth k then some (root k ⟨output, h⟩) else none

/-- Every slot below the reported arity has a concrete numeric child. -/
theorem child?_exists_of_lt {k : Nat} (node : Node k) {slot : Nat}
    (h : slot < DyadicMultiplicationNumeric.arity node) :
    ∃ child, child? node slot = some child := by
  cases node with
  | select column bit =>
      have hb : slot < 2 := by simpa only [DyadicMultiplicationNumeric.arity] using h
      by_cases h0 : slot = 0
      · exact ⟨.selectBranch column bit false, by simp [child?, h0]⟩
      · have h1 : slot = 1 := by omega
        exact ⟨.selectBranch column bit true, by simp [child?, h0, h1]⟩
  | selectBranch column bit carry =>
      have hb : slot < 2 := by simpa only [DyadicMultiplicationNumeric.arity] using h
      by_cases h0 : slot = 0
      · exact ⟨if carry then .carry column else .negCarry column, by simp [child?, h0]⟩
      · have h1 : slot = 1 := by omega
        exact ⟨.truth2 (.output column bit carry), by simp [child?, h0, h1]⟩
  | negCarry column =>
      have h0 : slot = 0 := by
        simp only [DyadicMultiplicationNumeric.arity] at h
        omega
      exact ⟨.carry column, by simp [child?, h0]⟩
  | carry column =>
      have hs : slot < column := by simpa only [DyadicMultiplicationNumeric.arity] using h
      exact ⟨.carryTerm column slot, by simp [child?, hs]⟩
  | carryTerm column witness =>
      simp only [DyadicMultiplicationNumeric.arity] at h
      by_cases hw : witness < column
      · rw [if_pos hw] at h
        have hs : slot < column + 1 := h
        simp only [child?]
        rw [if_pos ⟨hw, hs⟩]
        split
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩
      · rw [if_neg hw] at h
        omega
  | truth1 table =>
      have hs : slot < small k + 1 := by
        simpa only [DyadicMultiplicationNumeric.arity] using h
      simp only [child?]
      rw [if_pos hs]
      split <;> exact ⟨_, rfl⟩
  | truth2 table =>
      have hs : slot < small k + 1 := by
        simpa only [DyadicMultiplicationNumeric.arity] using h
      exact ⟨.truth2Inner table slot, by simp [child?, hs]⟩
  | truth2Inner table first =>
      have hs : slot < small k + 1 := by
        simpa only [DyadicMultiplicationNumeric.arity] using h
      simp only [child?]
      rw [if_pos hs]
      split <;> exact ⟨_, rfl⟩
  | pair table first second =>
      simp only [DyadicMultiplicationNumeric.arity] at h
      by_cases ht : tableValue (base k) table first second = true
      · rw [if_pos ht] at h
        have hb : slot < 2 := h
        by_cases h0 : slot = 0
        · refine ⟨.eq (firstColumn table) first, ?_⟩
          simp only [child?]
          rw [if_pos ht, if_pos h0]
        · have h1 : slot = 1 := by omega
          refine ⟨.eq (secondColumn table) second, ?_⟩
          simp only [child?]
          rw [if_pos ht, if_neg h0, if_pos h1]
      · rw [if_neg ht] at h
        omega
  | eq column value =>
      have hb : slot < 2 := by simpa only [DyadicMultiplicationNumeric.arity] using h
      by_cases h0 : slot = 0
      · exact ⟨.weighted column value, by simp [child?, h0]⟩
      · have h1 : slot = 1 := by omega
        exact ⟨.negUpper column value, by simp [child?, h0, h1]⟩
  | negUpper column value =>
      have h0 : slot = 0 := by
        simp only [DyadicMultiplicationNumeric.arity] at h
        omega
      exact ⟨.weighted column (value + 1), by simp [child?, h0]⟩
  | weighted column cutoff =>
      have hs : slot < sourceWidth k * base k := by
        simpa only [DyadicMultiplicationNumeric.arity] using h
      simp only [child?]
      rw [dif_pos hs]
      split <;> exact ⟨_, rfl⟩
  | feed source =>
      simp only [DyadicMultiplicationNumeric.arity] at h
      by_cases hg : source < sourceWidth k ∧ feedSelected k source = true
      · rw [if_pos hg] at h
        have hb : slot < 2 := h
        by_cases h0 : slot = 0
        · refine ⟨.rawInput (leftInput k source), ?_⟩
          simp only [child?]
          rw [if_pos hg, if_pos h0]
        · have h1 : slot = 1 := by omega
          refine ⟨.rawInput (rightInput k source), ?_⟩
          simp only [child?]
          rw [if_pos hg, if_neg h0, if_pos h1]
      · rw [if_neg hg] at h
        omega
  | rawInput index =>
      simp only [DyadicMultiplicationNumeric.arity] at h
      omega
  | constant value =>
      simp only [DyadicMultiplicationNumeric.arity] at h
      omega

/-- Total form used by the fixed-depth dispatcher. The default is unreachable
at every active child address by `child?_exists_of_lt`. -/
def childTotal {k : Nat} (node : Node k) (slot : Nat) : Node k :=
  (child? node slot).getD (.constant false)

theorem childTotal_realize {k : Nat} (node : Node k) {slot : Nat}
    (h : slot < DyadicMultiplicationNumeric.arity node) :
    ArithmeticSourceDescriptor.child (realize node)
      ⟨slot, by rw [arity_realize]; exact h⟩ = realize (childTotal node slot) := by
  obtain ⟨child, hc⟩ := child?_exists_of_lt node h
  have heq : childTotal node slot = child := by simp [childTotal, hc]
  rw [heq]
  convert child?_realize hc

/-- One actual code-level transition. `child?` is the explicit arithmetic
case table from the numeric descriptor; no realized circuit is inspected. -/
def nextCode? (k : Nat) (code : NodeCode) (slot : Nat) : Option NodeCode :=
  (child? (decodeNode k code) slot).map encodeNode

@[simp] theorem nextCode?_encodeNode {k : Nat} (node : Node k) (slot : Nat) :
    nextCode? k (encodeNode node) slot = (child? node slot).map encodeNode := by
  simp [nextCode?]

/-- Iterating the finite transition table over an ordinary path word. -/
def followCode? (k : Nat) : NodeCode → List Nat → Option NodeCode
  | code, [] => some code
  | code, slot :: rest => nextCode? k code slot >>= fun next => followCode? k next rest

@[simp] theorem followCode?_encodeNode {k : Nat} (node : Node k) (path : List Nat) :
    followCode? k (encodeNode node) path = (descendant? node path).map encodeNode := by
  induction path generalizing node with
  | nil => rfl
  | cons slot rest ih =>
      simp only [followCode?, descendant?, nextCode?_encodeNode]
      cases h : child? node slot with
      | none => simp [h]
      | some next => simp [h, ih next]

/-- The encoded transition result realizes exactly the actual source subtree. -/
theorem followCode?_realize {k : Nat} {node : Node k} {path : List Nat}
    {code : NodeCode} (h : followCode? k (encodeNode node) path = some code) :
    ArithmeticSourceDescriptor.subtree (realize node) path =
      some (realize (decodeNode k code)) := by
  rw [followCode?_encodeNode] at h
  cases hd : descendant? node path with
  | none => simp [hd] at h
  | some result =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst code
      simpa using descendant?_realize hd

/-- Successful root-plus-path execution is the source subtree used by the
multiplication port. -/
theorem rootFollowCode_realize {k output : Nat} {path : List Nat} {code : NodeCode}
    (ho : output < outputWidth k)
    (h : followCode? k (encodeNode (root k ⟨output, ho⟩)) path = some code) :
    ArithmeticSourceDescriptor.subtree (uniformBit k ⟨output, ho⟩) path =
      some (realize (decodeNode k code)) := by
  rw [← realize_root]
  exact followCode?_realize h

@[simp] theorem head_tag {k : Nat} (node : Node k) :
    (head node).tag = nodeTag node := rfl

@[simp] theorem head_arity {k : Nat} (node : Node k) :
    (head node).arity = DyadicMultiplicationNumeric.arity node := rfl

@[simp] theorem head_cutoff {k : Nat} (node : Node k) :
    (head node).cutoff = DyadicMultiplicationNumeric.cutoff node := rfl

/-- The three generic head fields agree with the interpreted source node. -/
theorem head_realize {k : Nat} (node : Node k) :
    (head node).tag = ArithmeticSourceDescriptor.tag (realize node) ∧
    (head node).arity = ArithmeticSourceDescriptor.arity (realize node) ∧
    (head node).cutoff = ArithmeticSourceDescriptor.cutoff (realize node) := by
  constructor
  · exact (tag_realize node).symm
  constructor
  · exact (arity_realize node).symm
  · exact (cutoff_realize node).symm

end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery
