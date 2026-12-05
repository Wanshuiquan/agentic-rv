module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceOutputResidue

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
open Model Machines Machines.PresburgerPredicates IndexedCongruence

private theorem outputAddress_eval (m n g h : Nat) :
    (E (-(outputScale m : Int)) 1 0 4).eval (n,g,h)=true ↔
      g=(outputIndex n m).val := by
  simp only [E,Predicate.eval,decide_eq_true_eq,AffineQueries.form,neg_mul,
    one_mul,zero_mul,add_zero,outputIndex,gateCount_eq]
  have hs : (outputScale m : Int)*n=(outputScale m*n : Nat) := by push_cast; rfl
  rw [hs]
  omega

theorem outputEdge_iff (m residue n g h : Nat) (hm : 0 < m) :
    ((E (-(outputScale m : Int)) 1 0 4).eval (n,g,h)=true ∧
      (inValues m).swapLast.eval (n,g,h)=true ∧
      (Predicate.differenceResidue (4*m) (by omega) (baseScale m)
        (4*(residue%m)+3)).eval (n,g,h)=true) ↔
      ∃ v : Fin (bound n m+1), v.val%m=residue%m ∧
        g=(outputIndex n m).val ∧ h=(equalIndex n m v).val := by
  rw [outputAddress_eval,Predicate.eval_swapLast,inValues_eval,
    Predicate.eval_differenceResidue,baseScale_mul]
  rw [and_assoc]
  have hr := output_residue_iff (n+n*m) (bound n m) m residue h hm
  simp only [Nat.add_assoc] at hr ⊢
  rw [hr]
  simp only [equalIndex,valueBase]
  constructor
  · rintro ⟨hg,v,hv,hh⟩
    exact ⟨v,hv,hg,by simpa [Nat.add_assoc] using hh⟩
  · rintro ⟨v,hv,hg,hh⟩
    exact ⟨hg,v,hv,by simpa [Nat.add_assoc] using hh⟩

/-- All five kinds of edge have a fixed finite query implementation. -/
theorem edgePredicate_correct (m residue n g h : Nat) (hm : 0 < m) :
    (table m residue hm).edge.eval (n,g,h)=true ↔ connected n m residue g h := by
  simp only [table,Predicate.eval,Bool.or_eq_true,Bool.and_eq_true]
  have hn := negUpper_edge_iff m n g h
  have he := equal_edge_iff m n g h
  have ho := outputEdge_iff m residue n g h hm
  simp only [E,Predicate.eval] at hn he ho
  rw [replicaInput_eval,thresholdReplica_iff,hn,he,ho]
  rfl

theorem connected_ranges {n m residue g h : Nat} (hc : connected n m residue g h) :
    g<gateCount n m ∧ h<gateCount n m := by
  rcases hc with hc | hc | hc | hc | hc
  · rcases hc with ⟨i,copy,_,rfl,rfl⟩
    exact ⟨(replicaIndex n m i copy).isLt,(inputIndex n m i).isLt⟩
  · rcases hc with ⟨v,i,copy,_,hg,rfl⟩
    rcases hg with rfl | rfl
    · exact ⟨(lowerIndex n m v).isLt,(replicaIndex n m i copy).isLt⟩
    · exact ⟨(upperIndex n m v).isLt,(replicaIndex n m i copy).isLt⟩
  · rcases hc with ⟨v,rfl,rfl⟩
    exact ⟨(negUpperIndex n m v).isLt,(upperIndex n m v).isLt⟩
  · rcases hc with ⟨v,rfl,hh⟩
    rcases hh with rfl | rfl
    · exact ⟨(equalIndex n m v).isLt,(lowerIndex n m v).isLt⟩
    · exact ⟨(equalIndex n m v).isLt,(negUpperIndex n m v).isLt⟩
  · rcases hc with ⟨v,_,rfl,rfl⟩
    exact ⟨(outputIndex n m).isLt,(equalIndex n m v).isLt⟩

theorem table_edge (m residue : Nat) (hm : 0 < m) (n g h : Nat) :
    (table m residue hm).answers.answer (.edge n g h)=
      localAnswer (fixedCongruenceFamily m residue) (.edge n g h) := by
  classical
  apply Bool.eq_iff_iff.mpr
  change (table m residue hm).edge.eval (n,g,h)=true ↔ _
  rw [edgePredicate_correct]
  simp only [localAnswer,fixedCongruenceFamily,circuit,decide_eq_true_eq]
  constructor
  · intro hc
    exact ⟨(connected_ranges hc).1,(connected_ranges hc).2,hc⟩
  · rintro ⟨_,_,hc⟩; exact hc

/-- Exact all-tag query table for the actual all-length congruence family. -/
theorem table_correct (m residue : Nat) (hm : 0 < m) (q : LocalQuery) :
    (table m residue hm).answers.answer q = localAnswer (fixedCongruenceFamily m residue) q := by
  cases q with
  | gateExists n g => exact table_gateExists m residue hm n g
  | isOutput n g => exact table_isOutput m residue hm n g
  | isInput n g h => exact table_isInput m residue hm n g h
  | isConst n g b => exact table_isConst m residue hm n g b
  | isNeg n g => exact table_isNeg m residue hm n g
  | isThreshold n g t => exact table_isThreshold m residue hm n g t
  | edge n g h => exact table_edge m residue hm n g h

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
