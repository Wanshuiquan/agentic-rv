module

public import Extensions.Results
import Lean.Util.CollectAxioms

/-!
# Proof dependency audit

This checks all theorem declarations in the project's `RV` namespace,
including transitive dependencies. Only Lean's ordinary classical/quotient
foundations are allowed. An admitted proof, custom axiom, or native-evaluation
axiom therefore fails this build target.

Open target propositions are not proofs and do not count as completed goals.
-/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (`RV).isPrefixOf name then
      match info with
      | .thmInfo _ =>
          count := count + 1
          let axioms ← Lean.collectAxioms name
          let extra := axioms.filter fun a => !allowed.contains a
          unless extra.isEmpty do
            throwError "Unexpected proof dependencies in {name}: {extra}"
      | _ => pure ()
  logInfo m!"Axiom audit passed for {count} theorem declarations in RV (including generated declarations)."
