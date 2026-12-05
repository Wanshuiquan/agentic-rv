module

public import Extensions.Structured.Arithmetic.BinaryRows
public import Extensions.Route3.BitEquality

@[expose] public section

namespace RV.Extensions.Structured.Arithmetic

open ThresholdCircuit

-- Assumes the upstream theorem `binaryValue_lt` is in scope.

private lemma binaryValue_last_split (b : Nat) (x : Fin (b + 1) → Bool) :
    binaryValue x =
      binaryValue (fun i : Fin b => x (Fin.castSucc i)) +
        (if x (Fin.last b) then 2 ^ b else 0) := by
  unfold binaryValue
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, Fin.val_last]

private lemma split_last_bit_witness_iff (b : Nat) (x y : Fin (b + 1) → Bool) :
    (∃ i : Fin (b + 1),
        x i = false ∧ y i = true ∧
          ∀ j : Fin (b + 1), i.val < j.val → x j = y j) ↔
      (x (Fin.last b) = false ∧ y (Fin.last b) = true) ∨
        (x (Fin.last b) = y (Fin.last b) ∧
          ∃ i : Fin b,
            x (Fin.castSucc i) = false ∧
              y (Fin.castSucc i) = true ∧
                ∀ j : Fin b, i.val < j.val →
                  x (Fin.castSucc j) = y (Fin.castSucc j)) := by
  constructor
  · rintro ⟨i, hxi, hyi, hmono⟩
    by_cases hi : i = Fin.last b
    · left
      exact ⟨by simpa [hi] using hxi, by simpa [hi] using hyi⟩
    · right
      have hilt : i.val < b := by
        have hne : i.val ≠ b := by
          intro hv
          apply hi
          ext
          simpa [Fin.val_last] using hv
        exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      let k : Fin b := ⟨i.val, hilt⟩
      have hik : Fin.castSucc k = i := by
        ext
        simp [k, Fin.val_castSucc]
      have hlast : x (Fin.last b) = y (Fin.last b) :=
        hmono (Fin.last b) (by simpa [Fin.val_last] using hilt)
      refine ⟨hlast, ?_⟩
      refine ⟨k, ?_, ?_, ?_⟩
      · simpa [hik] using hxi
      · simpa [hik] using hyi
      · intro j hij
        apply hmono (Fin.castSucc j)
        simpa [hik.symm, Fin.val_castSucc] using hij
  · rintro (⟨hxlast, hylast⟩ | ⟨hlasteq, i, hxi, hyi, hmono⟩)
    · refine ⟨Fin.last b, hxlast, hylast, ?_⟩
      intro j hj
      exfalso
      have hlt := j.isLt
      simp [Fin.val_last] at hj
      omega
    · refine ⟨Fin.castSucc i, hxi, hyi, ?_⟩
      intro j hj
      by_cases hjlast : j.val = b
      · have hjeq : j = Fin.last b := by
          ext
          simpa [Fin.val_last] using hjlast
        rw [hjeq]
        exact hlasteq
      · have hjlt : j.val < b :=
          lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjlast
        let l : Fin b := ⟨j.val, hjlt⟩
        have hjeq : Fin.castSucc l = j := by
          ext
          simp [l, Fin.val_castSucc]
        have hkl : i.val < l.val := by
          have htmp := hj
          rw [← hjeq] at htmp
          simpa [Fin.val_castSucc] using htmp
        have hcond := hmono l hkl
        simpa [hjeq] using hcond

private theorem value_lt_iff_aux (b : Nat) :
    ∀ (x y : Fin b → Bool),
      binaryValue x < binaryValue y ↔
        ∃ i : Fin b, x i = false ∧ y i = true ∧
          ∀ j : Fin b, i.val < j.val → x j = y j := by
  induction b with
  | zero =>
      intro x y
      constructor
      · intro h
        have hx0 : binaryValue x = 0 := by simp [binaryValue]
        have hy0 : binaryValue y = 0 := by simp [binaryValue]
        exfalso
        rw [hx0, hy0] at h
        omega
      · rintro ⟨i, _⟩
        exact Fin.elim0 i
  | succ b ih =>
      intro x y
      let xl : Fin b → Bool := fun i => x (Fin.castSucc i)
      let yl : Fin b → Bool := fun i => y (Fin.castSucc i)
      have hxdec := binaryValue_last_split b x
      have hydec := binaryValue_last_split b y
      rw [split_last_bit_witness_iff b x y]
      cases hx : x (Fin.last b) <;> cases hy : y (Fin.last b)
      · have hxdec' : binaryValue x = binaryValue xl := by
          simpa [xl, hx] using hxdec
        have hydec' : binaryValue y = binaryValue yl := by
          simpa [yl, hy] using hydec
        rw [hxdec', hydec', ih xl yl]
        simp [xl, yl, hx, hy]
      · have hxdec' : binaryValue x = binaryValue xl := by
          simpa [xl, hx] using hxdec
        have hydec' : binaryValue y = binaryValue yl + 2 ^ b := by
          simpa [yl, hy] using hydec
        rw [hxdec', hydec']
        simp [hx, hy]
        have hxlt : binaryValue xl < 2 ^ b := binaryValue_lt xl
        omega
      · have hxdec' : binaryValue x = binaryValue xl + 2 ^ b := by
          simpa [xl, hx] using hxdec
        have hydec' : binaryValue y = binaryValue yl := by
          simpa [yl, hy] using hydec
        rw [hxdec', hydec']
        simp [hx, hy]
        have hylt : binaryValue yl < 2 ^ b := binaryValue_lt yl
        omega
      · have hxdec' : binaryValue x = binaryValue xl + 2 ^ b := by
          simpa [xl, hx] using hxdec
        have hydec' : binaryValue y = binaryValue yl + 2 ^ b := by
          simpa [yl, hy] using hydec
        have hcancel :
            binaryValue xl + 2 ^ b < binaryValue yl + 2 ^ b ↔
              binaryValue xl < binaryValue yl := by
          constructor <;> intro h <;> omega
        rw [hxdec', hydec', hcancel, ih xl yl]
        simp [xl, yl, hx, hy]

theorem value_lt_iff {b : Nat} (x y : Fin b → Bool) :
    binaryValue x < binaryValue y ↔
      ∃ i : Fin b, x i = false ∧ y i = true ∧
        ∀ j : Fin b, i.val < j.val → x j = y j :=
  value_lt_iff_aux b x y

/-- The most significant differing bit decides unsigned binary order. -/
def unsignedLT {n w : Nat} (left right : Fin w → Fin n) : ThresholdCircuit n :=
  orMany (fun i => and2
    (and2 (.neg (.input (left i))) (.input (right i)))
    (andMany (fun j => if i.val < j.val then bitEq (left j) (right j) else .const true)))

@[simp] theorem eval_unsignedLT {n w : Nat} (left right : Fin w → Fin n)
    (x : Fin n → Bool) :
    (unsignedLT left right).eval x = true ↔
      binaryValue (fun i => x (left i)) < binaryValue (fun i => x (right i)) := by
  rw [value_lt_iff]
  simp only [unsignedLT, eval_orMany, eval_and2]
  apply exists_congr
  intro i
  have hg : (andMany (fun j : Fin w =>
      if i.val < j.val then bitEq (left j) (right j) else .const true)).eval x = true ↔
      ∀ j : Fin w, i.val < j.val → x (left j) = x (right j) := by
    rw [eval_andMany]
    apply forall_congr'
    intro j
    split <;> simp_all [ThresholdCircuit.eval]
  rw [hg]
  simp [ThresholdCircuit.eval, and_assoc]

theorem depth_unsignedLT_le {n w : Nat} (left right : Fin w → Fin n) :
    (unsignedLT left right).depth ≤ 6 := by
  rw [unsignedLT, depth_orMany]
  have hs : ∀ i : Fin w,
      (and2 (and2 (.neg (.input (left i))) (.input (right i)))
        (andMany (fun j => if i.val < j.val then bitEq (left j) (right j)
          else .const true))).depth ≤ 5 := by
    intro i
    have hlocal : (and2 (.neg (.input (left i))) (.input (right i))).depth ≤ 2 :=
      (depth_and2_le _ _).trans (by simp [ThresholdCircuit.depth])
    have htail : (andMany (fun j => if i.val < j.val then
        bitEq (left j) (right j) else .const true)).depth ≤ 4 := by
      rw [depth_andMany]
      have hh : ∀ j : Fin w,
          (if i.val < j.val then bitEq (left j) (right j)
            else (.const true : ThresholdCircuit n)).depth ≤ 3 := by
        intro j
        split
        · exact depth_bitEq_le _ _
        · simp [ThresholdCircuit.depth]
      have := Finset.sup_le (s := Finset.univ) (fun j _ => hh j)
      omega
    exact (depth_and2_le _ _).trans (by omega)
  have := Finset.sup_le (s := Finset.univ) (fun i _ => hs i)
  omega

theorem size_unsignedLT_le {n w : Nat} (left right : Fin w → Fin n) :
    (unsignedLT left right).size ≤ 1 + w * (6 + 9*w) := by
  rw [unsignedLT, size_orMany]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin w, (6 + 9*w) := by
      apply Finset.sum_le_sum
      intro i _
      have htail : (∑ j : Fin w,
          (if i.val < j.val then bitEq (left j) (right j)
            else (.const true : ThresholdCircuit n)).size) ≤ 9*w := by
        calc
          _ ≤ ∑ _j : Fin w, 9 := by
            apply Finset.sum_le_sum
            intro j _
            split <;> simp [ThresholdCircuit.size]
          _ = 9*w := by simp [Nat.mul_comm]
      simp only [size_and2, size_andMany, ThresholdCircuit.size]
      omega
    _ = _ := by simp

@[simp] theorem eval_equalBits_binaryValue {n w : Nat} (left right : Fin w → Fin n)
    (x : Fin n → Bool) :
    (equalBits left right).eval x = true ↔
      binaryValue (fun i => x (left i)) = binaryValue (fun i => x (right i)) := by
  rw [eval_equalBits]
  constructor
  · intro h
    congr 1
    exact funext h
  · intro h i
    exact congrFun (binaryValue_injective w h) i

end RV.Extensions.Structured.Arithmetic
