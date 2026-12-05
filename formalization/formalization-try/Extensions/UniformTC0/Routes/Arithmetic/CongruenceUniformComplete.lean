module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniformCorrect
public import Extensions.UniformTC0.Model.RandomAccess.StandardTC0

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
open Model Machines

/-- One finite, linear-time serialized machine answers every local query.
Modulus and residue are language constants, never part of the query input. -/
noncomputable def congruenceWitness (m residue : Nat) (hm : 0 < m) :
    BoolLinearWitness LocalQuery.encode (localAnswer (fixedCongruenceFamily m residue)) :=
  (localMachine m residue hm).congr (table_correct m residue hm)

theorem fixedCongruenceFamily_uniform (m residue : Nat) (hm : 0 < m) :
    IsBinaryDirectConnectionUniform (fixedCongruenceFamily m residue) :=
  (congruenceWitness m residue hm).computableInLinearQueryTime

/-- Complete all-length, arbitrary-bit-width, fixed-modulus congruence.
No arithmetic leaf, machine, or local-table obligation is assumed. -/
theorem fixedCongruence_inBinaryUniformTC0 (m residue : Nat) (hm : 0 < m) :
    InBinaryDirectConnectionUniformTC0 (fixedCongruenceLanguage m residue) := by
  refine ⟨fixedCongruenceFamily m residue,fixedCongruenceFamily_uniform m residue hm,
    5,1,5*m+6,by omega,fixedCongruenceFamily_wellFormed m residue,
    fixedCongruenceFamily_depthAtMost m residue,?_,fixedCongruenceFamily_accepts hm⟩
  intro n
  simpa using fixedCongruenceFamily_gateCount_le m residue n

/-- Standard random-access machine endpoint under the canonical binary local
query convention formalized in `RandomAccess.StandardTC0`. -/
theorem fixedCongruence_inStandardDLogTimeUniformTC0 (m residue : Nat) (hm : 0 < m) :
    RandomAccess.InStandardDLogTimeUniformTC0 (fixedCongruenceLanguage m residue) := by
  apply RandomAccess.BoolLinearWitness.inStandardDLogTimeUniformTC0
    (fixedCongruenceFamily m residue) 5 1 (5*m+6) (by omega)
    (fixedCongruenceFamily_wellFormed m residue)
    (fixedCongruenceFamily_depthAtMost m residue)
    (fun n => by simpa using fixedCongruenceFamily_gateCount_le m residue n)
    (fixedCongruenceFamily_accepts hm) (congruenceWitness m residue hm)

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
