module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceKindCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
open Model Machines Machines.PresburgerPredicates IndexedCongruence

private theorem valueGate_query (m n r g h : Nat) (hr : r < 4) :
    ((inValues m).eval (n,g,h)=true ∧ (gateResidue m r).eval (n,g,h)=true) ↔
      ∃ v : Fin (bound n m+1), g=valueBase n m v.val+r := by
  simpa only [inValues_eval,gateResidue_eval] using valueGate_iff m n r g hr

theorem thresholdParent_iff (m n g h : Nat) :
    ((inValues m).eval (n,g,h)=true ∧
      ((gateResidue m 0).eval (n,g,h)=true ∨ (gateResidue m 1).eval (n,g,h)=true)) ↔
    ∃ v : Fin (bound n m+1), g=(lowerIndex n m v).val ∨ g=(upperIndex n m v).val := by
  rw [and_or_left,valueGate_query m n 0 g h (by omega),
    valueGate_query m n 1 g h (by omega)]
  simp only [lowerIndex,upperIndex,Nat.add_zero]
  exact exists_or.symm

theorem thresholdReplica_iff (m n g h : Nat) (hm : 0 < m) :
    ((inValues m).eval (n,g,h)=true ∧
      ((gateResidue m 0).eval (n,g,h)=true ∨ (gateResidue m 1).eval (n,g,h)=true) ∧
      (CongruenceReplicaPredicates.usedReplicaPredicate m hm).eval (n,g,h)=true) ↔
    ∃ (v : Fin (bound n m+1)) (i : Fin n) (copy : Fin m),
      copy.val<weight m i.val ∧
      (g=(lowerIndex n m v).val ∨ g=(upperIndex n m v).val) ∧
      h=(replicaIndex n m i copy).val := by
  rw [← and_assoc,thresholdParent_iff,CongruenceReplicaPredicates.usedReplicaPredicate_correct]
  constructor
  · rintro ⟨⟨v,hv⟩,i,copy,hg,hc⟩
    exact ⟨v,i,copy,hc,hv,by simpa [replicaIndex,Nat.mul_comm] using hg⟩
  · rintro ⟨v,i,copy,hc,hv,hg⟩
    exact ⟨⟨v,hv⟩,i,copy,by simpa [replicaIndex,Nat.mul_comm] using hg,hc⟩

private theorem difference_eval (n g h d : Nat) :
    (E 0 1 (-1) d).eval (n,g,h)=true ↔ g=h+d := by
  simp only [E,Predicate.eval,decide_eq_true_eq,AffineQueries.form,
    zero_mul,one_mul,zero_add,neg_one_mul]
  omega

theorem negUpper_edge_iff (m n g h : Nat) :
    ((inValues m).eval (n,g,h)=true ∧ (gateResidue m 2).eval (n,g,h)=true ∧
      (E 0 1 (-1) 1).eval (n,g,h)=true) ↔
    ∃ v : Fin (bound n m+1), g=(negUpperIndex n m v).val ∧ h=(upperIndex n m v).val := by
  rw [← and_assoc,valueGate_query m n 2 g h (by omega)]
  have hd := difference_eval n g h 1
  norm_num only [Nat.cast_one] at hd
  rw [hd]
  constructor
  · rintro ⟨⟨v,hv⟩,hg⟩
    refine ⟨v,hv,?_⟩
    simp only [upperIndex]; omega
  · rintro ⟨v,hg,hh⟩
    refine ⟨⟨v,hg⟩,?_⟩
    simp only [negUpperIndex] at hg
    simp only [upperIndex] at hh
    omega

theorem equal_edge_iff (m n g h : Nat) :
    ((inValues m).eval (n,g,h)=true ∧ (gateResidue m 3).eval (n,g,h)=true ∧
      ((E 0 1 (-1) 3).eval (n,g,h)=true ∨ (E 0 1 (-1) 1).eval (n,g,h)=true)) ↔
    ∃ v : Fin (bound n m+1), g=(equalIndex n m v).val ∧
      (h=(lowerIndex n m v).val ∨ h=(negUpperIndex n m v).val) := by
  rw [← and_assoc,valueGate_query m n 3 g h (by omega)]
  have hd3 := difference_eval n g h 3
  have hd1 := difference_eval n g h 1
  norm_num only [Nat.cast_ofNat] at hd3 hd1
  rw [hd3,hd1]
  constructor
  · rintro ⟨⟨v,hv⟩,hg⟩
    refine ⟨v,hv,?_⟩
    simp only [lowerIndex,negUpperIndex]; omega
  · rintro ⟨v,hg,hh⟩
    refine ⟨⟨v,hg⟩,?_⟩
    simp only [equalIndex] at hg
    simp only [lowerIndex,negUpperIndex] at hh
    omega

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
