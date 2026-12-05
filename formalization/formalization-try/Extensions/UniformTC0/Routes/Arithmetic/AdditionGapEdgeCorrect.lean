module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapCoordinates
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionConnectedCoordinates

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
open RV.Extensions Machines.NumericExpression AdditionGapDescriptor AdditionGapCoordinates
open RV.Extensions.UniformTC0.Layout.AdditionSpec
noncomputable section

noncomputable def connectedBit {a b : Nat} (parent child : Gate a b) : Nat := by
  classical
  exact if Connected ⟨parent,child⟩ then 1 else 0

@[simp] theorem evaluate_eqE {X : Type} {ix : X → List Bool} {m p : Nat}
    (E : Environment ix m p) (a b y n : Expr m p) (x : X) :
    E.evaluate (eqE a b y n) x =
      if E.evaluate a x = E.evaluate b x then E.evaluate y x else E.evaluate n x := rfl
@[simp] theorem evaluate_literal {X : Type} {ix : X → List Bool} {m p : Nat}
    (E : Environment ix m p) (n : Nat) (x : X) :
    E.evaluate (.literal n) x = n := rfl
@[simp] theorem evaluate_add {X : Type} {ix : X → List Bool} {m p : Nat}
    (E : Environment ix m p) (a b : Expr m p) (x : X) :
    E.evaluate (.add a b) x = E.evaluate a x + E.evaluate b x := rfl

@[simp] theorem evaluate_ltE {X : Type} {ix : X → List Bool} {m p : Nat}
    (E : Environment ix m p) (a b y n : Expr m p) (x : X) :
    E.evaluate (ltE a b y n) x =
      if E.evaluate a x < E.evaluate b x then E.evaluate y x else E.evaluate n x := rfl

@[simp] theorem evaluate_parent_leftWidth {a b cap level fuel : Nat}
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate (.field 1 : CE) (ofGate level fuel parent, (encode hcap child).val) = a := rfl
@[simp] theorem evaluate_parent_rightWidth {a b cap level fuel : Nat}
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate (.field 2 : CE) (ofGate level fuel parent, (encode hcap child).val) = b := rfl
@[simp] theorem evaluate_parent_tag {a b cap level fuel : Nat}
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate (.field 5 : CE) (ofGate level fuel parent, (encode hcap child).val) = parent.tag.val := rfl
@[simp] theorem evaluate_parent_column {a b cap level fuel : Nat}
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate (.field 6 : CE) (ofGate level fuel parent, (encode hcap child).val) = parent.column.val := rfl
@[simp] theorem evaluate_parent_source {a b cap level fuel : Nat}
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate (.field 7 : CE) (ofGate level fuel parent, (encode hcap child).val) = parent.source.val := rfl
@[simp] theorem evaluate_parent_variant {a b cap level fuel : Nat}
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate (.field 8 : CE) (ofGate level fuel parent, (encode hcap child).val) = parent.variant.val := rfl

set_option maxHeartbeats 1000000 in
private theorem edge_tag_0 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 0) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 0 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_1 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 1) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 1 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_2 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 2) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 2 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_3 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 3) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 3 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_4 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 4) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 4 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_5 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 5) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 5 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_6 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 6) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 6 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_7 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 7) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 7 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_8 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 8) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 8 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_9 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 9) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 9 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_10 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 10) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 10 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_11 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 11) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 11 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_12 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 12) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 12 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_13 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 13) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 13 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_14 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 14) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 14 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
private theorem edge_tag_15 {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) (ht : parent.tag.val = 15) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  classical
  simp [edgeBit, parentSourceZero, parentVariantZero, parentCanonical, edge23, edge4, edge5, edgeNeg, edge9, edge10, parityFor,
    parityAllowed, canonicalChild, sameColumn,
    evaluate_eqE, evaluate_ltE, evaluate_parent_tag hcap,
    evaluate_parent_column hcap, evaluate_parent_source hcap,
    evaluate_parent_variant hcap, evaluate_cTag hpow hcap,
    evaluate_cColumn hpow hcap, evaluate_cSource hpow hcap,
    evaluate_cVariant hpow hcap]
  unfold connectedBit
  clear hpow hcap cap level fuel
  rcases parent with ⟨⟨pt,hptlt⟩,⟨pc,hpclt⟩,⟨ps,hpslt⟩,⟨pv,hpvlt⟩⟩
  rcases child with ⟨⟨ct,hctlt⟩,⟨cc,hcclt⟩,⟨cs,hcslt⟩,⟨cv,hcvlt⟩⟩
  have hpt : pt = 15 := by omega
  subst pt
  interval_cases hct : ct <;>
    interval_cases hpv : pv <;>
      simp [connected_coordinates, gate_eq_mkGate, generateGate, propagateGate, intervalGate, carryGate,
        leftGate, rightGate, negLeftGate, negRightGate, negCarryGate,
        parityGate, outputGate, literalGate, mkGate, oddMask, zeroColumn, zeroVariant,
        Fin.mk.injEq, Fin.exists_fin_succ, ht, hct, hpv] <;>
      (try simp only [Fin.ext_iff]) <;> (try split_ifs) <;> norm_num [Nat.testBit] at * <;> simp_all <;> omega
theorem evaluate_edgeBit_encode {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate edgeBit (ofGate level fuel parent, (encode hcap child).val) =
      connectedBit parent child := by
  have hp := parent.tag.isLt
  interval_cases hpt : parent.tag.val <;>
    first
    | exact edge_tag_0 hpow hcap parent child (by omega)
    | exact edge_tag_1 hpow hcap parent child (by omega)
    | exact edge_tag_2 hpow hcap parent child (by omega)
    | exact edge_tag_3 hpow hcap parent child (by omega)
    | exact edge_tag_4 hpow hcap parent child (by omega)
    | exact edge_tag_5 hpow hcap parent child (by omega)
    | exact edge_tag_6 hpow hcap parent child (by omega)
    | exact edge_tag_7 hpow hcap parent child (by omega)
    | exact edge_tag_8 hpow hcap parent child (by omega)
    | exact edge_tag_9 hpow hcap parent child (by omega)
    | exact edge_tag_10 hpow hcap parent child (by omega)
    | exact edge_tag_11 hpow hcap parent child (by omega)
    | exact edge_tag_12 hpow hcap parent child (by omega)
    | exact edge_tag_13 hpow hcap parent child (by omega)
    | exact edge_tag_14 hpow hcap parent child (by omega)
    | exact edge_tag_15 hpow hcap parent child (by omega)

@[simp] theorem evaluate_cColumns_encode {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cColumns (ofGate level fuel parent, (encode hcap child).val) = columns a b := by
  by_cases h : a < b <;> simp [cColumns, columns, h, max_eq_right, max_eq_left] <;> omega

@[simp] theorem evaluate_cValid_encode {a b cap level fuel : Nat} (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) (parent child : Gate a b) :
    childEnv.evaluate cValid (ofGate level fuel parent, (encode hcap child).val) = 1 := by
  simp [cValid, cValidGap, evaluate_eqE, evaluate_ltE,
    evaluate_cTag hpow hcap, evaluate_cColumn hpow hcap,
    evaluate_cSource hpow hcap, evaluate_cGap hpow hcap,
    evaluate_cColumns_encode hpow hcap, truncatedGap,
    child.tag.isLt, child.column.isLt, child.source.isLt]
  by_cases h : child.source.val < child.column.val
  · simp [h, Nat.add_sub_of_le (Nat.le_of_lt h)] <;> omega
  · simp [h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)] <;> omega

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
