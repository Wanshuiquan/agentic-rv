import LeanToLambdaBox
import CrvBlock4.SinceQueue

-- Exercise the original definitions, including Rat arithmetic and List storage.
#erase CrvBlock4.SingleAnchor.step to "singleStep.ast"
#erase CrvBlock4.SinceQueue.step to "queueStep.ast"

-- Small diagnostics to separate control flow, list syntax and arithmetic.
def boolIf (x : Bool) : Bool := if x then false else true
def appendTime (xs : List ℚ) (x : ℚ) := xs ++ [x]
def subtractTime (x y : ℚ) : ℚ := x - y

#erase boolIf to "boolIf.ast"
#erase appendTime to "appendTime.ast"
#erase subtractTime to "subtractTime.ast"
#erase CRV.upperOkQ to "upperOk.ast"
