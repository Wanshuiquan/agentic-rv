module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryDispatch
public import Extensions.UniformTC0.Routes.Formula.FastLocalTable

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery

open RV.Extensions
open RV.Extensions.ThresholdCircuit
open RV.Extensions.UniformTC0.Model
open RV.Extensions.UniformTC0.Routes.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication
open RV.Extensions.UniformTC0.Routes.Formula
open ArithmeticSourceDescriptor

/-- Output address computed from the finite node descriptor. -/
def numericOutput (radix : Nat) : Nat → Node k → Nat
  | 0, _ => 0
  | d + 1, node =>
      match nodeTag node with
      | .negation => FixedDyadicCompiler.budget radix d
      | .threshold => arity node * FixedDyadicCompiler.budget radix d
      | _ => 0

theorem numericOutput_realize (radix depth : Nat) (node : Node k) :
    numericOutput radix depth node =
      FixedDyadicCompiler.localOutput radix depth (realize node) := by
  cases depth with
  | zero => cases h : realize node <;> simp [numericOutput, FixedDyadicCompiler.localOutput]
  | succ d =>
      have ht := tag_realize node
      have ha := arity_realize node
      cases h : realize node with
      | input i =>
          simp [h, ArithmeticSourceDescriptor.tag] at ht
          simp [numericOutput, FixedDyadicCompiler.localOutput, ← ht]
      | const value =>
          simp [h, ArithmeticSourceDescriptor.tag] at ht
          simp [numericOutput, FixedDyadicCompiler.localOutput, ← ht]
      | neg child =>
          simp [h, ArithmeticSourceDescriptor.tag] at ht
          simp [numericOutput, FixedDyadicCompiler.localOutput, ← ht]
      | threshold count cutoff children =>
          simp [h, ArithmeticSourceDescriptor.tag] at ht
          simp [h, ArithmeticSourceDescriptor.arity] at ha
          simp [numericOutput, FixedDyadicCompiler.localOutput, ← ht, ← ha]

/-- Input index when the finite node really denotes an input leaf. -/
def nodeInput? (node : Node k) : Option (Fin (columnSlots k)) :=
  match node with
  | .rawInput index => if h : index < columnSlots k then some ⟨index, h⟩ else none
  | _ => none

/-- Value carried by a genuine constant node; invalid dynamic states are false. -/
def nodeValue (node : Node k) : Bool :=
  match node with
  | .constant value => value
  | _ => false

def nodeConstant? (node : Node k) : Option Bool :=
  if nodeTag node = .constant then some (nodeValue node) else none

/-- Gate kind computed by bounded-depth descent through the finite child table. -/
def numericKind (radix : Nat) (hr : 0 < radix)
    (depth : Nat) (node : Node k) (q : Nat) : GateKind (columnSlots k) :=
  match nodeInput? node, nodeConstant? node with
  | Option.some ix, _ => if q = 0 then .input ix else .const false
  | _, Option.some value => if q = 0 then .const value else .const false
  | none, none =>
      match depth with
      | 0 => .const false
      | d + 1 =>
          let slot := FixedDyadicCompiler.budget radix d
          match nodeTag node with
          | .negation =>
              if q < slot then numericKind radix hr d (childTotal node 0) q
              else if q = slot then .neg else .const false
          | .threshold =>
              if hq : q < arity node * slot then
                numericKind radix hr d (childTotal node (q / slot)) (q % slot)
              else if q = arity node * slot then
                .threshold (TreeCompiler.effectiveCutoff (arity node) (cutoff node))
              else .const false
          | _ => .const false
termination_by depth



/-- Edge predicate computed by one bounded branch per remaining depth. -/
def numericEdge (radix : Nat) (hr : 0 < radix) :
    Nat → Node k → Nat → Nat → Bool
  | 0, _, _, _ => false
  | d + 1, node, parent, child =>
      let slot := FixedDyadicCompiler.budget radix d
      match nodeTag node with
      | .negation =>
          if parent < slot then
            if child < slot then numericEdge radix hr d (childTotal node 0) parent child
            else false
          else if parent = slot then decide (child = numericOutput radix d (childTotal node 0))
          else false
      | .threshold =>
          if hp : parent < arity node * slot then
            if child < arity node * slot then
              if parent / slot = child / slot then
                numericEdge radix hr d (childTotal node (parent / slot))
                  (parent % slot) (child % slot)
              else false
            else false
          else if parent = arity node * slot then
            if hc : child / slot < arity node then
              decide (child % slot =
                numericOutput radix d (childTotal node (child / slot)))
            else false
          else false
      | _ => false




end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery
