module

public import Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQueryCompiler

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery

open RV.Extensions
open RV.Extensions.Structured.Arithmetic
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicMultiplicationNumeric
open RV.Extensions.UniformTC0.Routes.Arithmetic.DyadicExplicitMultiplication

def stepCode? (k : Nat) (code : NodeCode) (slot : Nat) : Option NodeCode :=
  match code.tag with
  | .select =>
      if slot = 0 then some (encodeNode (.selectBranch code.first code.second false : Node k))
      else if slot = 1 then some (encodeNode (.selectBranch code.first code.second true : Node k))
      else none
  | .selectBranch =>
      if slot = 0 then
        some (encodeNode (if code.flag then .carry code.first else .negCarry code.first : Node k))
      else if slot = 1 then
        some (encodeNode (.truth2 (.output code.first code.second code.flag) : Node k))
      else none
  | .negCarry =>
      if slot = 0 then some (encodeNode (.carry code.first : Node k)) else none
  | .carry =>
      if slot < code.first then some (encodeNode (.carryTerm code.first slot : Node k)) else none
  | .carryTerm =>
      if code.second < code.first ∧ slot < code.first + 1 then
        if slot = 0 then some (encodeNode (.truth2 (.generate (code.second + 1)) : Node k))
        else if code.second + 1 < slot then some (encodeNode (.truth2 (.propagate slot) : Node k))
        else some (encodeNode (.constant true : Node k))
      else none
  | .truth1 =>
      if slot < small k + 1 then
        if tableValue (base k) (codedTable code) slot 0 then
          some (encodeNode (.eq (firstColumn (codedTable code)) slot : Node k))
        else some (encodeNode (.constant false : Node k))
      else none
  | .truth2 =>
      if slot < small k + 1 then some (encodeNode (.truth2Inner (codedTable code) slot : Node k))
      else none
  | .truth2Inner =>
      if slot < small k + 1 then
        if tableValue (base k) (codedTable code) code.third slot then
          some (encodeNode (.pair (codedTable code) code.third slot : Node k))
        else some (encodeNode (.constant false : Node k))
      else none
  | .pair =>
      if tableValue (base k) (codedTable code) code.third code.fourth then
        if slot = 0 then some (encodeNode (.eq (firstColumn (codedTable code)) code.third : Node k))
        else if slot = 1 then some (encodeNode (.eq (secondColumn (codedTable code)) code.fourth : Node k))
        else none
      else none
  | .eq =>
      if slot = 0 then some (encodeNode (.weighted code.first code.second : Node k))
      else if slot = 1 then some (encodeNode (.negUpper code.first code.second : Node k))
      else none
  | .negUpper =>
      if slot = 0 then some (encodeNode (.weighted code.first (code.second + 1) : Node k)) else none
  | .weighted =>
      if hs : slot < sourceWidth k * base k then
        let p : Fin (sourceWidth k) × Fin (base k) := finProdFinEquiv.symm ⟨slot, hs⟩
        if p.2.val < weight k code.first p.1 then some (encodeNode (.feed p.1.val : Node k))
        else some (encodeNode (.constant false : Node k))
      else none
  | .feed =>
      if code.first < sourceWidth k ∧ feedSelected k code.first then
        if slot = 0 then some (encodeNode (.rawInput (leftInput k code.first) : Node k))
        else if slot = 1 then some (encodeNode (.rawInput (rightInput k code.first) : Node k))
        else none
      else none
  | .rawInput => none
  | .constant => none

theorem stepCode?_eq (k : Nat) (code : NodeCode) (slot : Nat) :
    stepCode? k code slot = nextCode? k code slot := by
  cases code with
  | mk tag tableTag first second third fourth flag =>
      cases tag <;>
        simp only [stepCode?, nextCode?, decodeNode, child?, codedTable, Option.map]
      all_goals repeat' split
      all_goals simp_all
      all_goals by_cases h0 : slot = 0 <;> simp [h0]
      all_goals by_cases h1 : slot = 1 <;> simp [h1]


def runCode12 (k : Nat) (root : NodeCode) (path : PathCode) : Option NodeCode :=
  let step (state : Option NodeCode) (i : Fin 12) :=
    if i.val < path.length.val then state >>= fun code => stepCode? k code (path.slot i)
    else state
  (List.ofFn fun i : Fin 12 => i).foldl step (some root)

end RV.Extensions.UniformTC0.Routes.Arithmetic.MultiplicationQuery
