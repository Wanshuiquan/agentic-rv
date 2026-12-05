module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceDepth
public import Extensions.UniformTC0.Model.BinaryDirectConnection

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Arithmetic

open RV.Extensions.UniformTC0.Model
open IndexedCircuit

noncomputable section

/-- The all-length family for one fixed positive modulus and residue. -/
def fixedCongruenceFamily (modulus residue n : Nat) : IndexedCircuit n :=
  IndexedCongruence.circuit n modulus residue

/-- Unsigned low-to-high binary words whose value has the prescribed residue. -/
def fixedCongruenceLanguage (modulus residue : Nat) (bits : List Bool) : Prop :=
  RV.Extensions.UniformTC0.LIA.binaryValue
      (fun i : Fin bits.length => bits.get i) % modulus = residue % modulus

@[simp] theorem fixedCongruenceFamily_wellFormed (modulus residue n : Nat) :
    (fixedCongruenceFamily modulus residue n).WellFormed :=
  IndexedCongruence.circuit_wellFormed n modulus residue

@[simp] theorem fixedCongruenceFamily_depthAtMost (modulus residue n : Nat) :
    (fixedCongruenceFamily modulus residue n).DepthAtMost 5 :=
  IndexedCongruence.circuit_depthAtMost n modulus residue

/-- For a formula-fixed modulus, the concrete DAG has linear size. -/
theorem fixedCongruenceFamily_gateCount_le (modulus residue n : Nat) :
    (fixedCongruenceFamily modulus residue n).gateCount ≤
      (5 * modulus + 6) * (n + 1) := by
  change IndexedCongruence.gateCount n modulus ≤ _
  have hsub : modulus - 1 ≤ modulus := Nat.sub_le _ _
  have hbound : IndexedCongruence.bound n modulus ≤ n * modulus := by
    exact Nat.mul_le_mul_left n hsub
  simp only [IndexedCongruence.gateCount]
  nlinarith

/-- Exact semantics at every input length. -/
theorem fixedCongruenceFamily_accepts (hm : 0 < modulus) (n : Nat)
    (input : Fin n → Bool) :
    (fixedCongruenceFamily modulus residue n).Accepts input ↔
      fixedCongruenceLanguage modulus residue (List.ofFn input) := by
  rw [accepts_iff_evaluation_output]
  change (IndexedCongruence.circuit n modulus residue).evaluation input
      (IndexedCongruence.outputIndex n modulus) = true ↔ _
  rw [IndexedCongruence.eval_output_true_iff hm]
  unfold fixedCongruenceLanguage
  have hlen : n = (List.ofFn input).length := by simp
  have hvalue :
      RV.Extensions.UniformTC0.LIA.binaryValue
          (fun i : Fin (List.ofFn input).length => (List.ofFn input).get i) =
        RV.Extensions.UniformTC0.LIA.binaryValue input := by
    simpa only [List.get_ofFn] using
      RV.Extensions.UniformTC0.LIA.binaryValue_cast hlen input
  rw [hvalue]

/-- A genuine all-length nonuniform indexed-TC0 realization of fixed positive
modulus congruence.  The modulus and residue are formula constants. -/
theorem fixedCongruence_inIndexedNonuniformTC0 (hm : 0 < modulus) :
    InIndexedNonuniformTC0 (fixedCongruenceLanguage modulus residue) := by
  refine ⟨fixedCongruenceFamily modulus residue, 5, 1,
    5 * modulus + 6, by omega, ?_, ?_, ?_, ?_⟩
  · exact fixedCongruenceFamily_wellFormed modulus residue
  · exact fixedCongruenceFamily_depthAtMost modulus residue
  · intro n
    simpa using fixedCongruenceFamily_gateCount_le modulus residue n
  · exact fixedCongruenceFamily_accepts hm

/-- The seven-way direct-connection answer table of the concrete family. -/
def fixedCongruenceLocalAnswer (modulus residue : Nat) :
    Model.LocalQuery → Bool :=
  Model.localAnswer (fixedCongruenceFamily modulus residue)

end
end RV.Extensions.UniformTC0.Routes.Arithmetic
