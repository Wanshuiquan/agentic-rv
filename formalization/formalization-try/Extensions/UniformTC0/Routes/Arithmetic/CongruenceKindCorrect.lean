module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceAddresses

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
open Model Machines Machines.PresburgerPredicates IndexedCongruence

private theorem affine_eq (a n g c h : Nat) (t : Int) :
    AffineQueries.form (-(a : Int)) 1 (-(c : Int)) (n,g,h)=t ↔
      (g : Int)=(a*n : Nat)+(c*h : Nat)+t := by
  simp only [AffineQueries.form,neg_mul,one_mul,Nat.cast_mul]
  omega

private theorem affine_lt (a n g : Nat) (t : Int) :
    AffineQueries.form (-(a : Int)) 1 0 (n,g,0)<t ↔
      (g : Int)<(a*n : Nat)+t := by
  simp only [AffineQueries.form,neg_mul,one_mul,zero_mul,add_zero,Nat.cast_mul]
  omega

set_option maxHeartbeats 1600000 in
 theorem table_gateExists (m residue : Nat) (hm : 0 < m) (n g : Nat) :
    (table m residue hm).answers.answer (.gateExists n g)=
      localAnswer (fixedCongruenceFamily m residue) (.gateExists n g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [table,Table.answers,LocalCases.Answers.answer,Predicate.evalPair,
    Predicate.eval,L,localAnswer,fixedCongruenceFamily,circuit,decide_eq_true_eq,
    affine_lt,gateCount_eq]
  omega

set_option maxHeartbeats 1600000 in
 theorem table_isOutput (m residue : Nat) (hm : 0 < m) (n g : Nat) :
    (table m residue hm).answers.answer (.isOutput n g)=
      localAnswer (fixedCongruenceFamily m residue) (.isOutput n g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [table,Table.answers,LocalCases.Answers.answer,Predicate.evalPair,
    Predicate.eval,E,localAnswer,fixedCongruenceFamily,circuit,decide_eq_true_eq,
    outputIndex, Fin.ext_iff, gateCount_eq]
  simp only [AffineQueries.form,neg_mul,one_mul,zero_mul,add_zero]
  have he : (outputScale m : Int)*n=(outputScale m*n : Nat) := by push_cast; rfl
  rw [he]
  simp only [exists_prop]
  omega

set_option maxHeartbeats 1600000 in
 theorem table_isInput (m residue : Nat) (hm : 0 < m) (n g h : Nat) :
    (table m residue hm).answers.answer (.isInput n g h)=
      localAnswer (fixedCongruenceFamily m residue) (.isInput n g h) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp [table,Table.answers,LocalCases.Answers.answer,Predicate.evalPair,
    Predicate.eval,E,L,localAnswer,fixedCongruenceFamily,circuit,
    AffineQueries.form,Fin.ext_iff]
  by_cases hg : g<n
  · simp [kind,hg,Fin.ext_iff,gateCount]; omega
  · simp only [kind,hg,dite_false]
    split_ifs <;> simp_all
    split <;> simp_all

set_option maxHeartbeats 1600000 in
 theorem table_isConst (m residue : Nat) (hm : 0 < m) (n g : Nat) (b : Bool) :
    (table m residue hm).answers.answer (.isConst n g b)=
      localAnswer (fixedCongruenceFamily m residue) (.isConst n g b) := by
  classical
  cases b <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [table,Table.answers,LocalCases.Answers.answer,Predicate.evalPair,
      Predicate.eval,E,localAnswer,fixedCongruenceFamily,circuit,decide_eq_true_eq]
  all_goals simp only [AffineQueries.form,zero_mul,zero_add]
  all_goals simp only [kind]
  all_goals split_ifs <;> simp_all
  all_goals split <;> simp_all

set_option maxHeartbeats 1600000 in
 theorem table_isNeg (m residue : Nat) (hm : 0 < m) (n g : Nat) :
    (table m residue hm).answers.answer (.isNeg n g)=
      localAnswer (fixedCongruenceFamily m residue) (.isNeg n g) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [table,Table.answers,LocalCases.Answers.answer,Predicate.evalPair,
    Predicate.eval,Bool.and_eq_true,inValues_eval,gateResidue_eval,
    localAnswer,fixedCongruenceFamily,circuit,decide_eq_true_eq]
  simp only [kind]
  split_ifs
  · simp [gateCount] at *; omega
  · simp [gateCount] at *; omega
  · simp [gateCount] at *; omega
  · rename_i hi hr ho
    have hv : (g-(n+n*m))%4<4 := Nat.mod_lt _ (by decide)
    generalize hmod : (g-(n+n*m))%4 = r at *
    interval_cases r <;> simp [gateCount] at * <;> omega

set_option maxHeartbeats 1600000 in
 theorem table_isThreshold (m residue : Nat) (hm : 0 < m) (n g t : Nat) :
    (table m residue hm).answers.answer (.isThreshold n g t)=
      localAnswer (fixedCongruenceFamily m residue) (.isThreshold n g t) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [table,Table.answers,LocalCases.Answers.answer,Predicate.evalPair,
    Predicate.eval,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true_eq_eq_false,
    decide_eq_false_iff_not,decide_eq_true_eq,not_lt,inValues_eval,gateResidue_eval,
    localAnswer,fixedCongruenceFamily,circuit,E,L]
  simp only [AffineQueries.form,neg_one_mul,one_mul,zero_mul,zero_add,add_zero,neg_mul]
  have hb' : (baseScale m : Int)*n=(n+n*m : Nat) := by exact_mod_cast baseScale_mul m n
  have ho' : (outputScale m : Int)*n=(n+n*m+4*bound n m : Nat) := by
    exact_mod_cast outputScale_mul m n
  simp only [hb',ho']
  have hnm : 0 ≤ (n : Int)*m := mul_nonneg (by omega) (by omega)
  simp only [kind]
  split_ifs
  · simp [gateCount] at *; omega
  · simp [gateCount] at *; omega
  · simp [gateCount] at *; omega
  · rename_i hi hr ho
    have hv : (g-(n+n*m))%4<4 := Nat.mod_lt _ (by decide)
    generalize hmod : (g-(n+n*m))%4 = r at *
    interval_cases r <;> simp [gateCount] at * <;> omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
