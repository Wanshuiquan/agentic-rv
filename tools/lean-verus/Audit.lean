import Emit
import NumericSignSplitModel
import TraceMembershipModel
import FrontendBoundsModel
import FrontendRepresentation
import PlansModel
import LiaProofModels
import LiaPhillyModels
import LraRuntimeModel
import PresburgerModel
import PresburgerEnvModel
import PresburgerEvalModel

/-! Reject nonstandard proof dependencies in the shared representation models.
    The code printer and the correspondence of Rust views remain trusted. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if (`LeanVerus).isPrefixOf (privateToUserName name) && info.isTheorem then
      let deps ← Lean.collectAxioms name
      let unexpected := deps.filter fun d => !([``propext, ``Classical.choice, ``Quot.sound].contains d)
      unless unexpected.isEmpty do
        throwError "unexpected axioms in {name}: {unexpected}"
      checked := checked + 1
  if checked == 0 then throwError "no LeanVerus model theorems found"
