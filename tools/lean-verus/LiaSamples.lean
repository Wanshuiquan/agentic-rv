import CrvBlock5.LiaCutSampling
import Emit
import NumericLower

/-! Compile the proved sample-vector properties. The cap for `usize` capacity
is an explicit Rust interface policy. It bounds output length under the Lean
size theorem, including the empty-cut case. -/

namespace LeanVerus.LiaSamples

open Lean Meta
open LeanVerus.Numeric

def capacityOk (numCuts period cap : Int) : Prop :=
  (numCuts + 1) * (period + 1) ≤ cap

theorem sample_contract (cuts : List Int) (period : Nat) (hpos : (period : Int) ≥ 1) :
    ((CRV.buildLiaSamples cuts period).length : Int) > 0 ∧
    ((CRV.buildLiaSamples cuts period).length : Int) ≤
      (cuts.length : Int) * ((period : Int) + 1) + (period : Int) ∧
    (CRV.buildLiaSamples cuts period).Pairwise (· < ·) ∧
    (∀ x ∈ cuts, x ∈ CRV.buildLiaSamples cuts period) := by
  have hp : 0 < period := by omega
  have hnonempty := (List.length_pos_iff.mpr (CRV.buildLiaSamples_nonempty (cuts := cuts) hp))
  have hlen := CRV.buildLiaSamples_length_le cuts period
  refine ⟨?_, ?_, CRV.buildLiaSamples_strictMono cuts hp, ?_⟩
  · exact_mod_cast hnonempty
  · exact_mod_cast hlen
  · exact fun _ hx => CRV.mem_buildLiaSamples_of_mem hp hx

theorem cap_bounds_sample_size (cuts : List Int) (period : Nat) (cap : Int)
    (hpos : (period : Int) ≥ 1) (hcap : capacityOk cuts.length period cap) :
    ((CRV.buildLiaSamples cuts period).length : Int) < cap := by
  have h := (sample_contract cuts period hpos).2.1
  unfold capacityOk at hcap
  linarith only [h, hcap, show ((cuts.length : Int) + 1) * ((period : Int) + 1) =
    (cuts.length : Int) * ((period : Int) + 1) + (period : Int) + 1 by ring]

theorem pairwise_iff_indexed (xs : List Int) :
    xs.Pairwise (· < ·) ↔ ∀ (i j : Fin xs.length), i < j → xs.get i < xs.get j :=
  List.pairwise_iff_get

private def intType : Expr := mkConst ``Int
private def natType : Expr := mkConst ``Nat
private def listInt : Expr := mkApp (mkConst ``List [.zero]) intType

private def listMember (e : Expr) : MetaM (Expr × Expr) := do
  unless e.isAppOfArity ``Membership.mem 5 do throwError "expected sample list membership: {e}"
  let args := e.getAppArgs
  let xs := args[3]!
  let x := args[4]!
  requireType xs listInt
  requireType x intType
  let canonical ← mkAppM ``Membership.mem #[xs, x]
  unless ← isDefEq e canonical do throwError "unexpected sample list membership instance: {e}"
  return (xs, x)

private def lowerList (inputs : Array Expr) : Extension := fun _ emit e => do
  let args := e.getAppArgs
  if e.isAppOfArity ``CRV.buildLiaSamples 2 then
    unless args == inputs do throwError "expected output for the declared sample inputs: {e}"
    return some ⟨"samples@", 100⟩
  if e.isAppOfArity ``List.length 2 then
    requireType args[1]! listInt
    return some ⟨(← emit args[1]!).code ++ ".len()", 100⟩
  if e.isAppOfArity ``Nat.cast 3 then
    requireType e intType
    let x := args[2]!
    requireType x natType
    -- Nat.cast leaves its target implicit. Comparing to the fixed Int
    -- instance ensures ghost integer arithmetic has the expected meaning.
    let actual := mkApp3 (mkConst ``Nat.cast [.zero]) intType (mkConst ``instNatCastInt) x
    unless ← isDefEq e actual do throwError "unexpected sample length cast: {e}"
    return some (← emit x)
  return none

private partial def splitConjunctions (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then
    let args := e.getAppArgs
    #[args[0]!] ++ splitConjunctions args[1]!
  else #[e]

private def emitSampleInterface : MetaM Unit := do
  forallTelescope (← getConstInfo ``sample_contract).type fun xs body => do
    unless xs.size == 3 do throwError "unexpected sample contract: {body}"
    let cuts := xs[0]!
    let period := xs[1]!
    let validity := xs[2]!
    let inputs := #[cuts, period]
    requireType cuts listInt
    requireType period natType
    let scope : Scope := [(cuts.fvarId!, "cuts@"), (period.fvarId!, "period as int")]
    let render := translateWith (lowerList inputs)
    let positive ← render [(period.fvarId!, "period")] (← inferType validity)
    let cap ← withBody ``capacityOk ["cuts@.len()", "period as int", "usize::MAX as int"] translate
    let conjuncts := splitConjunctions body
    unless conjuncts.size == 4 do throwError "unsupported sample output assertions: {body}"
    let nonempty ← render scope conjuncts[0]!
    let lengthLe ← render scope conjuncts[1]!
    let order := conjuncts[2]!
    unless order.isAppOfArity ``List.Pairwise 3 do throwError "expected sample pairwise assertion"
    let orderArgs := order.getAppArgs
    let orderRel := orderArgs[1]!
    let samples := orderArgs[2]!
    unless samples.isAppOfArity ``CRV.buildLiaSamples 2 && samples.getAppArgs == inputs do
      throwError "pairwise assertion is not for declared samples"
    let relation ← lambdaTelescope orderRel fun pair expr => do
      unless pair.size == 2 do throwError "unsupported sample order relation: {orderRel}"
      pair.forM fun x => requireType x intType
      let bind := (pair.toList.map Expr.fvarId!).zip ["(#[trigger] xs[i]).view_int()", "(#[trigger] xs[j]).view_int()"]
      translate bind expr
    let cover ← forallTelescope conjuncts[3]! fun args post => do
      unless args.size == 2 do throwError "expected sample coverage assertion"
      let x := args[0]!
      let (inList, inVal) ← listMember (← inferType args[1]!)
      let (outList, outVal) ← listMember post
      unless inList == cuts && inVal == x && outList == samples && outVal == x do
        throwError "unexpected sample membership inputs: {post}"
      return "forall|i: int| 0 <= i < cuts@.len() ==> contains_int_elem(samples@, (#[trigger] cuts@[i]).view_int())"
    LeanVerus.emit "lia_rqc" "" "strictly_increasing_int_spec" "spec" (``CRV.buildLiaSamples_strictMono).toString
      ("pub open spec fn strictly_increasing_int_spec(xs: Seq<ExactInt>) -> bool {\n" ++
        "    forall|i: int, j: int|\n        0 <= i < j < xs.len() ==> " ++ relation.code ++ "\n}")
    LeanVerus.emit "lia_rqc" "" "build_lia_sample_points" "exec" (``sample_contract).toString
      ("pub fn build_lia_sample_points(cuts: &[ExactInt], period: usize) -> (samples: Vec<ExactInt>)" ++
        contract "requires" #[positive.code, cap.code] ++ contract "ensures" #[
          nonempty.code, lengthLe.code, "strictly_increasing_int_spec(" ++ (← render scope samples).code ++ ")", cover])

run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``sample_contract, ``cap_bounds_sample_size, ``pairwise_iff_indexed] do
    let unexpected := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do throwError "unexpected axioms in {decl}: {unexpected}"
  emitSampleInterface

end LeanVerus.LiaSamples
