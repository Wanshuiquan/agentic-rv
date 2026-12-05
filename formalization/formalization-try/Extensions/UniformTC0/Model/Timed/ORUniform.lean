module

public import Extensions.UniformTC0.Model.Timed.ORRun
public import Extensions.UniformTC0.Model.Timed.ORImmediate
public import Extensions.UniformTC0.Model.Timed.ORInputEdgeRun
public import Extensions.UniformTC0.Model.Timed.ORThresholdRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

open RV.Extensions.UniformTC0.Model

/-- Every local-query constructor is handled by the same fixed finite machine. -/
def runQuery (query : LocalQuery) :
    EvalsToInTime machine.step (initList machine query.encode)
      (some (haltList machine [orLocalAnswer query]))
      (8 * (query.encode.length + 1)) := by
  cases query with
  | gateExists n gate => exact runGateExistsQuery n gate
  | isOutput n gate => exact runOutputQuery n gate
  | isInput n gate index => exact runInputQuery n gate index
  | isConst n gate value => simpa [orLocalAnswer] using runConstQuery n gate value
  | isNeg n gate => simpa [orLocalAnswer] using runNegQuery n gate
  | isThreshold n gate cutoff => exact runThresholdQuery n gate cutoff
  | edge n parent child => exact runEdgeQuery n parent child

def inputEquiv : machine.Γ machine.k₀ ≃ Bool := alphabetEquiv .input
def outputEquiv : machine.Γ machine.k₁ ≃ Bool := alphabetEquiv .output

@[simp] theorem inputEquiv_invFun (bit : Bool) : inputEquiv.invFun bit = bit := rfl
@[simp] theorem outputEquiv_invFun (bit : Bool) : outputEquiv.invFun bit = bit := rfl
@[simp] theorem map_inputInvFun (bits : List Bool) :
    List.map inputEquiv.invFun bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map, inputEquiv_invFun, ih]; rfl
@[simp] theorem map_outputInvFun (bits : List Bool) :
    List.map outputEquiv.invFun bits = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.map, outputEquiv_invFun, ih]; rfl

/-- The actual finite multitape machine computing the OR family's local table. -/
def computableInTime :
    TM2ComputableInTime LocalQuery.encode Computability.encodeBool orLocalAnswer where
  tm := machine
  inputAlphabet := inputEquiv
  outputAlphabet := outputEquiv
  time length := 8 * (length + 1)
  outputsFun query := by
    simp only [TM2OutputsInTime, Computability.encodeBool, map_inputInvFun,
      map_outputInvFun, Option.map_some]
    exact runQuery query

/-- Timed binary direct-connection uniformity of the unbounded-OR family. -/
theorem orFamily_uniform : IsBinaryDirectConnectionUniform orFamily := by
  unfold IsBinaryDirectConnectionUniform ComputableInLinearQueryTime
  let witness : TM2ComputableInTime LocalQuery.encode Computability.encodeBool
      (localAnswer orFamily) :=
    { computableInTime with
      outputsFun := by
        intro query
        simpa [localAnswer_orFamily] using computableInTime.outputsFun query }
  refine ⟨witness, 8, by decide, ?_⟩
  intro length
  rfl

end RV.Extensions.UniformTC0.Model.Timed.ORQueryMachine

namespace RV.Extensions.UniformTC0.Model.Timed

open RV.Extensions.UniformTC0.Model
open ORQueryMachine

/-- A genuine unbounded-fanin, nontrivial timed-uniform TC0 example. -/
theorem orLanguage_inBinaryDirectConnectionUniformTC0 :
    InBinaryDirectConnectionUniformTC0 orLanguage := by
  refine ⟨orFamily, orFamily_uniform, 1, 1, 1, by decide,
    orFamily_wellFormed, orFamily_depthOne, ?_, ?_⟩
  · intro n
    simp [orFamily]
  · intro n input
    rw [orFamily_accepts, orLanguage_ofFn]

end RV.Extensions.UniformTC0.Model.Timed
