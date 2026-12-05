module

public import Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
open Model Machines Machines.PresburgerPredicates IndexedCongruence

theorem baseScale_mul (m n : Nat) : baseScale m*n=n+n*m := by
  unfold baseScale; ring

theorem outputScale_mul (m n : Nat) :
    outputScale m*n=n+n*m+4*bound n m := by
  unfold outputScale baseScale bound; ring

theorem gateCount_eq (m n : Nat) :
    gateCount n m=outputScale m*n+5 := by
  rw [outputScale_mul]; unfold gateCount; omega

@[simp] theorem inValues_eval (m n g h : Nat) :
    (inValues m).eval (n,g,h)=true ↔
      n+n*m ≤ g ∧ g<n+n*m+4*(bound n m+1) := by
  simp only [inValues, Predicate.eval, Bool.and_eq_true,
    Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, L, AffineQueries.form,
    one_mul, zero_mul, add_zero, neg_mul]
  have hb := baseScale_mul m n
  have ho := outputScale_mul m n
  have hb' : (baseScale m : Int)*n=(n : Int)+n*m := by exact_mod_cast hb
  have ho' : (outputScale m : Int)*n=(n : Int)+n*m+4*(bound n m : Int) := by
    exact_mod_cast ho
  rw [hb',ho']
  omega

@[simp] theorem gateResidue_eval (m r n g h : Nat) :
    (gateResidue m r).eval (n,g,h)=true ↔ g%4=(n+n*m+r)%4 := by
  rw [gateResidue, Predicate.eval_swapLast, Predicate.eval_differenceResidue]
  rw [baseScale_mul]

theorem value_address_iff (base bound offset g : Nat) (hr : offset < 4) :
    (base≤g ∧ g<base+4*(bound+1) ∧ g%4=(base+offset)%4) ↔
      ∃ v : Fin (bound+1), g=base+4*v.val+offset := by
  constructor
  · rintro ⟨hb,hg,hm⟩
    refine ⟨⟨(g-base)/4,by omega⟩,?_⟩
    change g=base+4*((g-base)/4)+offset
    omega
  · rintro ⟨v,hg⟩
    have := v.isLt
    omega

theorem valueGate_iff (m n r g : Nat) (hr : r < 4) :
    ((inValues m).eval (n,g,0)=true ∧ (gateResidue m r).eval (n,g,0)=true) ↔
      ∃ v : Fin (bound n m+1), g=valueBase n m v.val+r := by
  rw [inValues_eval,gateResidue_eval]
  simpa [valueBase, and_assoc] using value_address_iff (n+n*m) (bound n m) r g hr

@[simp] theorem replicaInput_eval (m n g h : Nat) (hm : 0 < m) :
    (replicaInput m hm).eval (n,g,h)=true ↔
      ∃ (i : Fin n) (copy : Fin m),
        copy.val<weight m i.val ∧ g=(replicaIndex n m i copy).val ∧ h=i.val := by
  have hlt : (-(n : Int)+(h : Int)<0) ↔ h < n := by omega
  have heq (copy : Fin m) :
      (-(n : Int)+(g : Int) + -(m : Int)*h = (copy.val : Int)) ↔
        g=n+m*h+copy.val := by
    have hc : (n+m*h+copy.val : Nat) = n+h*m+copy.val := by ring
    constructor <;> intro he
    · have hi : (g : Int)=(n+m*h+copy.val : Nat) := by push_cast; nlinarith
      exact_mod_cast hi
    · rw [he]; push_cast; ring
  simp only [replicaInput, Predicate.eval, Bool.and_eq_true,
    decide_eq_true_eq, Predicate.eval_anyFin, PowerWeightPredicates.weightPredicate_correct,
    E,L,AffineQueries.form, neg_one_mul, zero_mul, one_mul, add_zero, zero_add,
    hlt, heq]
  constructor
  · rintro ⟨hh,copy,hg,hc⟩
    exact ⟨⟨h,hh⟩,copy,hc,by simpa [replicaIndex,Nat.mul_comm] using hg,rfl⟩
  · rintro ⟨i,copy,hc,hg,rfl⟩
    exact ⟨i.isLt,copy,by simpa [replicaIndex,Nat.mul_comm] using hg,hc⟩

end RV.Extensions.UniformTC0.Routes.Arithmetic.CongruenceUniform
