module
public import Extensions.UniformTC0.Routes.Leaves.TimestampDistinctPairDiagonal
public import Extensions.UniformTC0.Routes.Arithmetic.PolynomialSourcePolyBound
public import Extensions.UniformTC0.Routes.Leaves.TimestampPolynomialSemantics

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RV.Extensions.UniformTC0.Routes.Leaves.TimestampRationalEqualityCorrect
open RV.Extensions Structured Layout ThresholdCircuit
open RV.Extensions.UniformTC0.Routes
open Arithmetic DyadicExplicitMultiplication DyadicExplicitUniformIndexed
noncomputable section
set_option maxHeartbeats 1000000
variable {σ : Vocabulary} {n k : Nat}

@[simp] theorem magnitudeZero_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampMagnitudeZero.source order .left i j).eval bits = true ↔
      TimestampPolynomialSemantics.magnitude order i bits = 0 := by
  rw [TimestampMagnitudeZero.eval_source,
    TimestampPolynomialSemantics.magnitude,NRA.binaryValue_eq_zero_iff]
  rfl

@[simp] theorem denominatorZero_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampDenominatorZero.source (n := n) order .right i j).eval bits = true ↔
      TimestampPolynomialSemantics.denominator order j bits = 0 := by
  rw [TimestampDenominatorZero.eval_source_iff_value_zero]
  rfl

/-- The actual sign/product/zero tree agrees with polynomial rational equality
on every rectangular bitstring, without canonicality or validity assumptions. -/
@[simp] theorem eval_source_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampRationalEquality.source order i j).eval bits = true ↔
      (PolynomialValidator.timestampEquality order i j).eval bits = true := by
  rw [TimestampPolynomialSemantics.timestampEquality_iff]
  change (and2 (TimestampProductEquality.source order i j)
    (or2 (TimestampSignEquality.source (n := n) order i j)
      (or2 (TimestampMagnitudeZero.source (n := n) order .left i j)
        (TimestampDenominatorZero.source (n := n) order .right i j)))).eval bits = true ↔ _
  simp only [eval_and2,eval_or2,TimestampPolynomialSemantics.productEquality_iff,
    TimestampSignEquality.eval_source,magnitudeZero_iff,denominatorZero_iff]
  rw [Nat.mul_eq_zero]
  tauto


/-- The concrete pair clause is exactly the polynomial distinctness implication,
on arbitrary input bits. -/
@[simp] theorem eval_distinct_source_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (i j : Fin (capacity k)) (bits : Fin (width σ n k) → Bool) :
    (TimestampDistinctPair.source order i j).eval bits = true ↔
      (PolynomialValidator.timestampDistinctAt order i j).eval bits = true := by
  by_cases h : i = j
  · subst j
    rw [PolynomialValidator.timestampDistinctAt,if_pos rfl]
    constructor
    · intro _
      rfl
    · intro _
      exact TimestampDistinctPairDiagonal.eval_diagonal order i bits
  · have he : (TimestampRationalEquality.source order i j).eval bits =
        (PolynomialValidator.timestampEquality order i j).eval bits :=
      Bool.eq_iff_iff.mpr (eval_source_iff order i j bits)
    rw [PolynomialValidator.timestampDistinctAt,if_neg h]
    have hs : TimestampDistinctPair.source (n := n) order i j =
        or2 (.const false) (or2 (TimestampActivityGuards.source order i j)
          (.neg (TimestampRationalEquality.source order i j))) := by
      simp only [TimestampDistinctPair.source,h,decide_false,or2,orMany]
    have ha : TimestampActivityGuards.source (n := n) order i j =
        or2 (.neg (ValidatorExplicit.inputWire order (.inl i)))
          (.neg (ValidatorExplicit.inputWire order (.inl j))) := rfl
    rw [hs,ha]
    simp only [eval_or2,eval_orMany,Fin.exists_fin_succ,Fin.exists_fin_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,ThresholdCircuit.eval]
    rw [he]
    generalize (ValidatorExplicit.inputWire order (.inl i)).eval bits = a
    generalize (ValidatorExplicit.inputWire order (.inl j)).eval bits = b
    generalize (PolynomialValidator.timestampEquality order i j).eval bits = e
    cases a <;> cases b <;> cases e <;> decide

def pairLeft {k : Nat} (s : Fin (capacity k * capacity k)) : Fin (capacity k) :=
  ⟨s.val / capacity k,(Nat.div_lt_iff_lt_mul (by simp [capacity])).2 (by
    simpa [Nat.mul_comm] using s.isLt)⟩

def pairRight {k : Nat} (s : Fin (capacity k * capacity k)) : Fin (capacity k) :=
  ⟨s.val % capacity k,Nat.mod_lt _ (by simp [capacity])⟩

def pairSource (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (s : Fin (capacity k * capacity k)) : ThresholdCircuit (width σ n k) :=
  TimestampDistinctPair.source order (pairLeft s) (pairRight s)

theorem pair_related (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (k : Nat) (s : Fin (capacity k * capacity k)) :
    (TimestampDistinctPair.contract (n := n) order k).Related (pairSource order k s)
      (TimestampDistinctPair.root (n := n) order
        (TimestampPairFanout.root σ n k,s.val)) := by
  have hs : (s.val / capacity k) * capacity k + s.val % capacity k = s.val := by
    calc
      _ = capacity k * (s.val / capacity k) + s.val % capacity k := by
        rw [Nat.mul_comm (s.val / capacity k) (capacity k)]
      _ = s.val := Nat.div_add_mod _ _
  simpa [pairSource,pairLeft,pairRight,hs] using
    TimestampDistinctPair.related (n := n) order (pairLeft s) (pairRight s)

theorem pair_eval_eq (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (k : Nat) (bits : Fin (width σ n k) → Bool) :
    (andMany (pairSource order k)).eval bits = true ↔
      (PolynomialValidator.timestampsDistinct order).eval bits = true := by
  simp only [eval_andMany,PolynomialValidator.timestampsDistinct,
    ValidatorExplicitLoops.timestampPairs,eval_distinct_source_iff,pairSource]
  constructor
  · intro h i j
    let s : Fin (capacity k * capacity k) :=
      ⟨i.val * capacity k + j.val,by
        have hi := i.isLt
        have hj := j.isLt
        nlinarith⟩
    have hs := h s
    have hdiv : s.val / capacity k = i.val := by
      change (i.val * capacity k + j.val) / capacity k = i.val
      rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_div_left,
        Nat.div_eq_of_lt j.isLt]
      all_goals simp [capacity]
    have hmod : s.val % capacity k = j.val := by
      change (i.val * capacity k + j.val) % capacity k = j.val
      rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt j.isLt]
    have hleft : pairLeft s = i := Fin.ext hdiv
    have hright : pairRight s = j := Fin.ext hmod
    rw [hleft,hright] at hs
    exact hs
  · intro h s
    exact h (pairLeft s) (pairRight s)


theorem productBit_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (i j : Fin (capacity k)) (q : Fin (Arithmetic.DyadicExplicitMultiplication.outputWidth k)) :
    (TimestampProductBitEquality.source (n := n) order i j q).depth ≤ 15 := by
  unfold TimestampProductBitEquality.source
  have hL := TimestampPolynomialSemantics.productSource_depth_le (n := n) order .left i j q
  have hR := TimestampPolynomialSemantics.productSource_depth_le (n := n) order .right i j q
  have hA : (and2 (TimestampProductRoot.source (n := n) order .left i j q)
      (TimestampProductRoot.source (n := n) order .right i j q)).depth ≤ 13 :=
    (depth_and2_le _ _).trans (by omega)
  have hN : (and2 (.neg (TimestampProductRoot.source (n := n) order .left i j q))
      (.neg (TimestampProductRoot.source (n := n) order .right i j q))).depth ≤ 14 :=
    (depth_and2_le _ _).trans (by simp only [ThresholdCircuit.depth]; omega)
  exact (depth_or2_le
    (and2 (TimestampProductRoot.source (n := n) order .left i j q)
      (TimestampProductRoot.source (n := n) order .right i j q))
    (and2 (.neg (TimestampProductRoot.source (n := n) order .left i j q))
      (.neg (TimestampProductRoot.source (n := n) order .right i j q)))).trans
      (Nat.add_le_add_left (max_le (hA.trans (by omega)) hN) 1)

theorem productEquality_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (i j : Fin (capacity k)) :
    (TimestampProductEquality.source (n := n) order i j).depth ≤ 16 := by
  rw [TimestampProductEquality.source,depth_andMany]
  exact Nat.add_le_add_left
    (Finset.sup_le fun q _ => productBit_depth_le order k i j q) 1

theorem magnitudeZero_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (side : TimestampWireRank.Side) (i j : Fin (capacity k)) :
    (TimestampMagnitudeZero.source (n := n) order side i j).depth ≤ 2 := by
  rw [TimestampMagnitudeZero.source,depth_andMany]
  have hs : (Finset.univ.sup fun b : Fin (capacity k) =>
      (ThresholdCircuit.neg (ThresholdCircuit.input (Layout.rank
        (Layout.wireAddress order (.inr (.inl
          ((.inl (TimestampMagnitudeZero.selected side i j) : RatCell σ n (capacity k)),
            .inr (.inl b)))))))).depth) ≤ 1 := by
    apply Finset.sup_le
    intro b _
    simp [ThresholdCircuit.depth]
  omega

theorem rational_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (i j : Fin (capacity k)) :
    (TimestampRationalEquality.source (n := n) order i j).depth ≤ 17 := by
  change (and2 (TimestampProductEquality.source order i j)
    (or2 (TimestampSignEquality.source (n := n) order i j)
      (or2 (TimestampMagnitudeZero.source (n := n) order .left i j)
        (TimestampDenominatorZero.source (n := n) order .right i j)))).depth ≤ 17
  have hp := productEquality_depth_le (n := n) order k i j
  have hs := TimestampSignEquality.depth_source_le (n := n) order i j
  have hm := magnitudeZero_depth_le (n := n) order k .left i j
  have hd := TimestampDenominatorZero.depth_source_le (n := n) order .right i j
  have hz := depth_or2_le (TimestampMagnitudeZero.source (n := n) order .left i j)
    (TimestampDenominatorZero.source (n := n) order .right i j)
  have hc := depth_or2_le (TimestampSignEquality.source (n := n) order i j)
    (or2 (TimestampMagnitudeZero.source (n := n) order .left i j)
      (TimestampDenominatorZero.source (n := n) order .right i j))
  have ht := depth_and2_le (TimestampProductEquality.source (n := n) order i j)
    (or2 (TimestampSignEquality.source (n := n) order i j)
      (or2 (TimestampMagnitudeZero.source (n := n) order .left i j)
        (TimestampDenominatorZero.source (n := n) order .right i j)))
  omega

theorem pairSource_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (s : Fin (capacity k * capacity k)) :
    (pairSource (n := n) order k s).depth ≤ 20 := by
  unfold pairSource TimestampDistinctPair.source
  have hr := rational_depth_le (n := n) order k (pairLeft s) (pairRight s)
  have ha : (TimestampActivityGuards.source (n := n) order
      (pairLeft s) (pairRight s)).depth ≤ 2 :=
    (depth_or2_le _ _).trans (by
      simp [ValidatorExplicit.inputWire,ThresholdCircuit.depth])
  have hi : (or2 (TimestampActivityGuards.source (n := n) order (pairLeft s) (pairRight s))
      (.neg (TimestampRationalEquality.source (n := n) order (pairLeft s) (pairRight s)))).depth ≤ 19 :=
    (depth_or2_le _ _).trans (by simp only [ThresholdCircuit.depth]; omega)
  exact (depth_or2_le
    (.const (decide (pairLeft s = pairRight s)))
    (or2 (TimestampActivityGuards.source (n := n) order (pairLeft s) (pairRight s))
      (.neg (TimestampRationalEquality.source (n := n) order (pairLeft s) (pairRight s))))).trans
        (Nat.add_le_add_left (max_le (by simp [ThresholdCircuit.depth]) hi) 1)

def productEqualityBudget (N : Nat) : Nat :=
  1 + ((2*N+1)*(4*N+4)) *
    (5 + 6 * Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial N)

theorem productEquality_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (i j : Fin (capacity k)) :
    (TimestampProductEquality.source (n := n) order i j).size ≤
      productEqualityBudget (capacity k) := by
  rw [TimestampProductEquality.source,size_andMany]
  have hb (q : Fin (Arithmetic.DyadicExplicitMultiplication.outputWidth k)) :
      (TimestampProductBitEquality.source (n := n) order i j q).size ≤
        5 + 6 * Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial (capacity k) := by
    apply Arithmetic.PolynomialSource.size_circuitEq_le
    · exact (TimestampPolynomialSemantics.productSource_size_le (n := n) order .left i j q).trans
        (by simpa [Arithmetic.DyadicExplicitMultiplication.operandWidth,capacity] using
          Arithmetic.DyadicExplicitUniformIndexed.uniformSourceBudget_le_polynomial k)
    · exact (TimestampPolynomialSemantics.productSource_size_le (n := n) order .right i j q).trans
        (by simpa [Arithmetic.DyadicExplicitMultiplication.operandWidth,capacity] using
          Arithmetic.DyadicExplicitUniformIndexed.uniformSourceBudget_le_polynomial k)
  have hsum : (∑ q, (TimestampProductBitEquality.source (n := n) order i j q).size) ≤
      Arithmetic.DyadicExplicitMultiplication.outputWidth k *
        (5 + 6 * Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial (capacity k)) := by
    calc
      _ ≤ ∑ _q : Fin (Arithmetic.DyadicExplicitMultiplication.outputWidth k),
          (5 + 6 * Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial (capacity k)) :=
        Finset.sum_le_sum fun q _ => hb q
      _ = _ := by simp
  have hw := Arithmetic.PolynomialSource.outputWidth_le_operandPolynomial k
  simp only [Arithmetic.DyadicExplicitMultiplication.operandWidth] at hw
  unfold productEqualityBudget
  calc
    1 + (∑ q, (TimestampProductBitEquality.source (n := n) order i j q).size) ≤
        1 + Arithmetic.DyadicExplicitMultiplication.outputWidth k *
          (5 + 6 * Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial (capacity k)) :=
      Nat.add_le_add_left hsum 1
    _ ≤ 1 + ((2 * capacity k + 1) * (4 * capacity k + 4)) *
          (5 + 6 * Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial (capacity k)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) 1

theorem magnitudeZero_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (side : TimestampWireRank.Side) (i j : Fin (capacity k)) :
    (TimestampMagnitudeZero.source (n := n) order side i j).size ≤ 1 + 2*capacity k := by
  rw [TimestampMagnitudeZero.source,size_andMany]
  simp [ThresholdCircuit.size,Nat.mul_comm]

def pairBudget (N : Nat) : Nat := productEqualityBudget N + 23 + 4*N

theorem pairSource_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (s : Fin (capacity k * capacity k)) :
    (pairSource (n := n) order k s).size ≤ pairBudget (capacity k) := by
  unfold pairSource TimestampDistinctPair.source
  have hp := productEquality_size_le (n := n) order k (pairLeft s) (pairRight s)
  have hs := TimestampSignEquality.size_source (n := n) order (pairLeft s) (pairRight s)
  have hm := magnitudeZero_size_le (n := n) order k .left (pairLeft s) (pairRight s)
  have hd := TimestampDenominatorZero.size_source_le (n := n) order .right
    (pairLeft s) (pairRight s)
  have ha : (TimestampActivityGuards.source (n := n) order
      (pairLeft s) (pairRight s)).size = 5 := by
    unfold TimestampActivityGuards.source
    simp [ValidatorExplicit.inputWire,ThresholdCircuit.size]
  have hrat : (TimestampRationalEquality.source (n := n) order
      (pairLeft s) (pairRight s)).size ≤ productEqualityBudget (capacity k) + 14 + 4*capacity k := by
    change (and2 (TimestampProductEquality.source order (pairLeft s) (pairRight s))
      (or2 (TimestampSignEquality.source order (pairLeft s) (pairRight s))
        (or2 (TimestampMagnitudeZero.source order .left (pairLeft s) (pairRight s))
          (TimestampDenominatorZero.source order .right (pairLeft s) (pairRight s))))).size ≤ _
    simp only [size_or2,size_and2]
    unfold TimestampDenominatorZero.sourceBudget at hd
    omega
  change (or2 (.const (decide (pairLeft s = pairRight s)))
    (or2 (TimestampActivityGuards.source order (pairLeft s) (pairRight s))
      (.neg (TimestampRationalEquality.source order (pairLeft s) (pairRight s))))).size ≤ _
  simp only [size_or2,ThresholdCircuit.size]
  unfold pairBudget
  omega

theorem pairBudget_poly : Arithmetic.PolyBound pairBudget := by
  have hN : Arithmetic.PolyBound (fun N => N) := Arithmetic.PolyBound.id
  have hP : Arithmetic.PolyBound
      Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial :=
    Arithmetic.PolynomialSource.PolyBound.uniformSourcePolynomial_comp hN
  have hW : Arithmetic.PolyBound (fun N => (2*N+1)*(4*N+4)) := by
    exact Arithmetic.PolyBound.mul
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.scale 2 hN)
        (Arithmetic.PolyBound.const 1))
      (Arithmetic.PolyBound.add (Arithmetic.PolyBound.scale 4 hN)
        (Arithmetic.PolyBound.const 4))
  have hE : Arithmetic.PolyBound (fun N => 5 + 6 *
      Arithmetic.DyadicExplicitUniformIndexed.uniformSourcePolynomial N) :=
    Arithmetic.PolyBound.add (Arithmetic.PolyBound.const 5)
      (Arithmetic.PolyBound.scale 6 hP)
  have hQ : Arithmetic.PolyBound productEqualityBudget := by
    unfold productEqualityBudget
    exact Arithmetic.PolyBound.one_add (Arithmetic.PolyBound.mul hW hE)
  unfold pairBudget
  exact Arithmetic.PolyBound.add
    (Arithmetic.PolyBound.add hQ (Arithmetic.PolyBound.const 23))
    (Arithmetic.PolyBound.scale 4 hN)

/-- Actual compiled pair leaf used by the timestamp validator. -/
def semanticPairLeaf (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) :
    TimestampPairFanout.SemanticPairLeaf (n := n) order where
  State := TimestampDistinctPair.State
  fieldCount := _
  descriptor := TimestampDistinctPair.descriptor σ n
  pairRoot := fun b s => TimestampDistinctPair.root order (b,s)
  pairRootMachine := TimestampDistinctPair.rootWitness order
  contract := TimestampDistinctPair.contract order
  source := pairSource order
  related := pair_related order
  eval_eq := pair_eval_eq order
  leafDepth := 20
  depth_le := pairSource_depth_le order
  leafBudget := pairBudget
  size_le := pairSource_size_le order
  polynomial := pairBudget_poly

end
end RV.Extensions.UniformTC0.Routes.Leaves.TimestampRationalEqualityCorrect
