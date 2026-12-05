module

public import Extensions.Structured.Arithmetic.BlockCarry
public import Extensions.Structured.Arithmetic.SmallRange
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Ordinary binary rows, grouped into short blocks without changing their value. -/

namespace RV.Extensions.Structured.Arithmetic

/-- Logarithmic block width; its base is polynomial in the number of rows. -/
def binaryBlockWidth (m : Nat) : Nat := (m+1).log2+1

def binaryBlockBase (m : Nat) : Nat := 2 ^ binaryBlockWidth m

theorem binaryBlockBase_bounds (m : Nat) :
    m < binaryBlockBase m ∧ binaryBlockBase m ≤ 2*(m+1) := by
  have hlo := Nat.lt_log2_self (n := m+1)
  have hhi := Nat.log2_self_le (n := m+1) (by omega)
  constructor
  · exact lt_trans (by omega) hlo
  · dsimp [binaryBlockBase,binaryBlockWidth]
    rw [pow_succ]
    omega

/-- The usual little-endian value of a finite binary word. -/
def binaryValue {b : Nat} (x : Fin b → Bool) : Nat :=
  ∑ k, if x k then 2^k.val else 0

theorem sum_binary_weights (b : Nat) :
    (∑ k : Fin b, 2^k.val) + 1 = 2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      rw [pow_succ]
      omega

theorem binaryValue_lt {b : Nat} (x : Fin b → Bool) : binaryValue x < 2^b := by
  have hle : binaryValue x ≤ ∑ k : Fin b, 2^k.val := by
    apply Finset.sum_le_sum
    intro k _
    cases x k <;> simp
  have hsum := sum_binary_weights b
  omega

theorem binaryValue_succ {b : Nat} (x : Fin (b+1) → Bool) :
    binaryValue x = (if x 0 then 1 else 0) +
      binaryValue (fun k : Fin b => x k.succ)*2 := by
  unfold binaryValue
  rw [Fin.sum_univ_succ,Finset.sum_mul]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  split <;> simp_all

/-- Ordinary fixed-width binary encoding is injective. -/
theorem binaryValue_injective (b : Nat) : Function.Injective (@binaryValue b) := by
  induction b with
  | zero =>
      intro x y _
      funext i
      exact Fin.elim0 i
  | succ b ih =>
      intro x y heq
      rw [binaryValue_succ,binaryValue_succ] at heq
      have hhead : x 0 = y 0 := by
        cases hx : x 0 <;> cases hy : y 0 <;> simp_all <;> omega
      have htail : binaryValue (fun k : Fin b => x k.succ) =
          binaryValue (fun k : Fin b => y k.succ) := by
        rw [hhead] at heq
        omega
      have ht := ih htail
      funext i
      exact Fin.cases hhead (fun k => congrFun ht k) i

/-- Every bounded natural number is recovered by its ordinary binary bits. -/
theorem binaryValue_testBit (b d : Nat) (hd : d < 2^b) :
    binaryValue (fun k : Fin b => d.testBit k.val) = d := by
  induction b generalizing d with
  | zero =>
      have hd0 : d = 0 := by simpa using hd
      subst d
      simp [binaryValue]
  | succ b ih =>
      have hhalf : d/2 < 2^b := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        simpa [pow_succ] using hd
      have hbit : (if d.testBit 0 then 1 else 0) = d%2 := by
        rw [Nat.testBit_zero]
        have hmod := Nat.mod_lt d (by decide : 0 < 2)
        split <;> simp_all <;> omega
      unfold binaryValue
      rw [Fin.sum_univ_succ]
      change (if d.testBit 0 then 1 else 0) +
        (∑ k : Fin b, if d.testBit (k.val+1) then 2^(k.val+1) else 0) = d
      rw [hbit]
      have hs : (∑ k : Fin b, if d.testBit (k.val+1) then 2^(k.val+1) else 0) =
          binaryValue (fun k : Fin b => (d/2).testBit k.val) * 2 := by
        rw [binaryValue,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.testBit_succ,pow_succ]
        cases (d/2).testBit k.val <;> simp
      rw [hs,ih _ hhalf]
      have hdiv := Nat.mod_add_div d 2
      omega

abbrev BinaryPosition (m t b : Nat) := Fin m × Fin t × Fin b

/-- Every input bit is a position in an ordinary row, block, and bit. -/
noncomputable def binaryPosition {m t b : Nat}
    (i : Fin (Fintype.card (BinaryPosition m t b))) : BinaryPosition m t b :=
  (Fintype.equivFin (BinaryPosition m t b)).symm i

noncomputable def binaryColumnWeight (m t b j : Nat)
    (i : Fin (Fintype.card (BinaryPosition m t b))) : Nat :=
  let p := binaryPosition i
  if p.2.1.val = j then 2^p.2.2.val else 0

noncomputable def binaryRowDigit {m t b : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t b)) → Bool)
    (r : Fin m) (j : Nat) : Nat :=
  if hj : j < t then
    binaryValue (fun k : Fin b => x ((Fintype.equivFin (BinaryPosition m t b)) (r,⟨j,hj⟩,k)))
  else 0

theorem binaryRowDigit_lt {m t b : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t b)) → Bool) (r : Fin m) (j : Nat) :
    binaryRowDigit x r j < 2^b := by
  unfold binaryRowDigit
  split
  · exact binaryValue_lt _
  · exact Nat.two_pow_pos _

/-- Grouping the flat input wires into columns recovers the sum of row digits. -/
theorem weightedSum_binaryColumnWeight {m t b : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t b)) → Bool) (j : Nat) :
    weightedSum (binaryColumnWeight m t b j) x = ∑ r, binaryRowDigit x r j := by
  unfold weightedSum
  rw [← Equiv.sum_comp (Fintype.equivFin (BinaryPosition m t b))]
  simp only [binaryColumnWeight,binaryPosition,Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  by_cases hj : j < t
  · let jj : Fin t := ⟨j,hj⟩
    simp only [binaryRowDigit,dif_pos hj,binaryValue]
    have hindex : ∀ c : Fin t, c.val = j ↔ c = jj := by
      intro c
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [Finset.sum_eq_single jj]
    · simp [jj]
    · intro c _ hc
      have hv : c.val ≠ j := fun h => hc ((hindex c).mp h)
      simp [hv]
    · simp
  · have hindex : ∀ c : Fin t, c.val ≠ j := by
      intro c h
      have := c.isLt
      omega
    simp [binaryRowDigit,hj,hindex]

/-- A block's replicated-wire budget is at most the row count times its base. -/
theorem binaryColumnWeight_sum_le (m t b j : Nat) :
    (∑ i, binaryColumnWeight m t b j i) ≤ m*(2^b-1) := by
  have h := weightedSum_binaryColumnWeight (m:=m) (t:=t) (b:=b) (fun _ => true) j
  simp only [weightedSum,ite_true] at h
  rw [h]
  exact matrix_column_le (2^b) (binaryRowDigit (fun _ => true))
    (binaryRowDigit_lt (fun _ => true)) j

/-- The column interface meets the carry construction's strict range bound. -/
theorem binaryColumnWeight_small {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool)
    (j : Nat) :
    weightedSum (binaryColumnWeight m t (binaryBlockWidth m) j) x <
      binaryBlockBase m * binaryBlockBase m := by
  rw [weightedSum_binaryColumnWeight]
  apply column_lt_square (binaryBlockBase m) m
    (fun k => ∑ r, binaryRowDigit x r k)
  · exact Nat.two_pow_pos _
  · exact (binaryBlockBase_bounds m).1.le
  · intro k
    exact matrix_column_le _ (binaryRowDigit x) (binaryRowDigit_lt x) k

/-- Carry digits reconstruct precisely the sum of the original binary rows. -/
theorem binaryRows_reconstruct {m t b : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t b)) → Bool) :
    (∑ r, ∑ j ∈ Finset.range t, binaryRowDigit x r j * (2^b)^j) =
      (∑ j ∈ Finset.range t,
        blockDigit (2^b) (fun k => weightedSum (binaryColumnWeight m t b k) x) j *
          (2^b)^j) +
        blockCarry (2^b) (fun k => weightedSum (binaryColumnWeight m t b k) x) t *
          (2^b)^t := by
  simp_rw [weightedSum_binaryColumnWeight]
  exact matrix_digits_reconstruct (2^b) t (binaryRowDigit x)

/-- A carry is at most the number of rows, also for an empty matrix. -/
theorem binaryRows_carry_le {m t b : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t b)) → Bool) (j : Nat) :
    blockCarry (2^b) (fun k => weightedSum (binaryColumnWeight m t b k) x) j ≤ m := by
  induction j with
  | zero => simp [blockCarry]
  | succ j ih =>
      rw [blockCarry]
      apply Nat.div_le_of_le_mul
      have hs := matrix_column_le (2^b) (binaryRowDigit x) (binaryRowDigit_lt x) j
      rw [← weightedSum_binaryColumnWeight] at hs
      have hp := Nat.two_pow_pos b
      have hb : 2^b-1+1 = 2^b := by omega
      nlinarith

/-- The first padding block outputs the final carry, with no exceptional zero-row case. -/
theorem binaryRows_final_digit {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool) :
    blockDigit (binaryBlockBase m)
        (fun k => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) k) x) t =
      blockCarry (binaryBlockBase m)
        (fun k => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) k) x) t := by
  have hz : weightedSum (binaryColumnWeight m t (binaryBlockWidth m) t) x = 0 := by
    rw [weightedSum_binaryColumnWeight]
    simp [binaryRowDigit]
  change (weightedSum (binaryColumnWeight m t (binaryBlockWidth m) t) x +
    blockCarry (binaryBlockBase m)
      (fun k => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) k) x) t) %
    binaryBlockBase m = _
  rw [hz,Nat.zero_add,Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (binaryRows_carry_le x t) (binaryBlockBase_bounds m).1

/-- All output bits, including one padding block, decode to the exact row sum. -/
theorem binaryRows_output_reconstruct {m t : Nat}
    (x : Fin (Fintype.card (BinaryPosition m t (binaryBlockWidth m))) → Bool) :
    (∑ r, ∑ j ∈ Finset.range t,
      binaryRowDigit x r j * (binaryBlockBase m)^j) =
    ∑ j ∈ Finset.range (t+1),
      binaryValue (fun k : Fin (binaryBlockWidth m) =>
        (blockDigit (binaryBlockBase m)
          (fun h => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) h) x) j).testBit k.val) * (binaryBlockBase m)^j := by
  have hdecode (j : Nat) :
      binaryValue (fun k : Fin (binaryBlockWidth m) =>
        (blockDigit (binaryBlockBase m)
          (fun h => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) h) x) j).testBit k.val) =
        blockDigit (binaryBlockBase m)
          (fun h => weightedSum (binaryColumnWeight m t (binaryBlockWidth m) h) x) j := by
    apply binaryValue_testBit
    exact blockDigit_lt _ _ (Nat.two_pow_pos _) _
  simp_rw [hdecode]
  rw [Finset.sum_range_succ,binaryRows_final_digit]
  exact binaryRows_reconstruct x

/-- Flat ordinary binary input has the same value after block grouping. -/
theorem binaryRow_value {t b : Nat} (x : Fin t → Fin b → Bool) :
    (∑ j, ∑ k, if x j k then 2^(j.val*b+k.val) else 0) =
      ∑ j, binaryValue (x j)*(2^b)^j.val := by
  apply Finset.sum_congr rfl
  intro j _
  rw [binaryValue,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  cases x j k <;> simp [pow_add,pow_mul,Nat.mul_comm]

/-- Blocking is a static permutation of an ordinary flat binary word. -/
theorem binaryValue_blockGrouping {t b : Nat} (x : Fin (t*b) → Bool) :
    binaryValue x = ∑ j : Fin t,
      binaryValue (fun k : Fin b => x (finProdFinEquiv (j,k))) * (2^b)^j.val := by
  unfold binaryValue
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hp : 2^(finProdFinEquiv (j,k)).val = 2^k.val*(2^b)^j.val := by
    simp [finProdFinEquiv,pow_add,pow_mul,Nat.mul_comm]
  rw [hp]
  split <;> simp_all

/-- The ordinary partial-product identity uses only ANDs of input bits. -/
theorem binaryValue_mul {a b : Nat} (x : Fin a → Bool) (y : Fin b → Bool) :
    binaryValue x * binaryValue y =
      ∑ i, ∑ j, if x i && y j then 2^(i.val+j.val) else 0 := by
  unfold binaryValue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases x i <;> cases y j <;> simp [pow_add]

/-- A row containing one selected bit has its familiar power-of-two value. -/
theorem binaryValue_single {w : Nat} (k : Fin w) (v : Bool) :
    binaryValue (fun h : Fin w => if h = k then v else false) =
      if v then 2^k.val else 0 := by
  unfold binaryValue
  rw [Finset.sum_eq_single k]
  · simp
  · intro h _ hne
    simp [hne]
  · simp

/-- One ordinary partial-product row; every bit is a constant or one input AND. -/
def binaryPartialRow {a b w : Nat} (hw : a+b ≤ w)
    (x : Fin a → Bool) (y : Fin b → Bool) (i : Fin a) (j : Fin b) : Fin w → Bool :=
  fun k => if k = (⟨i.val+j.val, by omega⟩ : Fin w) then x i && y j else false

/-- Multiplication reduces to a polynomial number of single-AND binary rows. -/
theorem binaryPartialRows_sum {a b w : Nat} (hw : a+b ≤ w)
    (x : Fin a → Bool) (y : Fin b → Bool) :
    (∑ i, ∑ j, binaryValue (binaryPartialRow hw x y i j)) =
      binaryValue x * binaryValue y := by
  rw [binaryValue_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact binaryValue_single (⟨i.val+j.val, by omega⟩ : Fin w) (x i && y j)

end RV.Extensions.Structured.Arithmetic
