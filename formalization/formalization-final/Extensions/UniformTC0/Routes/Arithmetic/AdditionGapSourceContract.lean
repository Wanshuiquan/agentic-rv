module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMetadataCorrect
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapChildCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
open RV.Extensions Machines.NumericExpression AdditionGapDescriptor AdditionGapCoordinates
open RV.Extensions.UniformTC0.Layout.AdditionSpec
open Formula.DescriptorQueryMachine Arithmetic.ArithmeticSourceDescriptor
noncomputable section
attribute [local instance] Classical.propDecidable

def Related (a b cap level : Nat) (hcap : columns a b ≤ cap)
    (C : ThresholdCircuit (a+b)) (s : State) : Prop :=
  (∃ fuel g, C = AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
      (.gate fuel g) ∧ s = ofGate level fuel g) ∨
  (C = .const false ∧ s.level = level ∧ s.leftWidth = a ∧ s.rightWidth = b ∧
    s.stage = 2 ∧ s.value = 0)

theorem false_tag {s : State} (hs : s.stage = 2) :
    descriptor.tag s = sourceTag (.const false : ThresholdCircuit n) := by
  change env.evaluate kindExpr s = 1
  simp [kindExpr, evaluate_field, fields, hs]

theorem false_arity {s : State} (hs : s.stage = 2) : descriptor.arity s = 0 := by
  change env.evaluate arityExpr s = 0
  simp [arityExpr, evaluate_field, fields, hs]

theorem false_cutoff {s : State} (hs : s.stage = 2) : descriptor.cutoff s = 0 := by
  change env.evaluate cutoffExpr s = 0
  simp [cutoffExpr, kindExpr, evaluate_field, fields, hs]

theorem false_constant {s : State} (hs : s.stage = 2) (hv : s.value = 0) :
    descriptor.constantBit s = 0 := by
  change env.evaluate constantExpr s = 0
  simp [constantExpr, evaluate_field, fields, hs, hv]

theorem exponent_child_exact (s : State) (slot : Nat) :
    descriptor.exponent (descriptor.child s slot) = descriptor.exponent s := by rfl

private theorem threshold_not_neg {a b : Nat} {g : Gate a b} {c : Nat}
    (hk : gateKind a b g = .threshold c) :
    g.tag.val ≠ 6 ∧ g.tag.val ≠ 7 ∧ g.tag.val ≠ 8 := by
  have ht := g.tag.isLt
  interval_cases h : g.tag.val <;> simp [gateKind, h] at hk ⊢

theorem child_realize_exact {a b cap slot : Nat} (hcap : columns a b ≤ cap)
    {u v : AdditionGapDescriptor.Node a b (Fin (a+b))}
    (i : Fin (ArithmeticSourceDescriptor.arity
      (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) u)))
    (hc : AdditionGapDescriptor.child? hcap (directSystem (a+b)) (directLeaf a b)
      u slot = some v) (hslot : slot = i.val) :
    ArithmeticSourceDescriptor.child
      (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) u) i =
      AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b) v := by
  subst slot
  convert AdditionGapDescriptor.child?_realize hcap
    (directSystem (a+b)) (directLeaf a b) hc using 1

/-- Exact physical-input contract for the padded carry-lookahead addition source. -/
def contract (a b cap level : Nat) (hpow : cap = 2^level)
    (hcap : columns a b ≤ cap) : SourceContract descriptor (a+b) where
  Related := Related a b cap level hcap
  tag := by
    rintro C s (⟨fuel,g,rfl,rfl⟩ | ⟨rfl,hl,ha,hb,hs,hv⟩)
    · exact tag_ofGate hcap g
    · exact false_tag hs
  arity := by
    rintro C s (⟨fuel,g,rfl,rfl⟩ | ⟨rfl,hl,ha,hb,hs,hv⟩)
    · exact arity_ofGate hpow hcap g
    · simpa using false_arity hs
  cutoff := by
    rintro C s (⟨fuel,g,rfl,rfl⟩ | ⟨rfl,hl,ha,hb,hs,hv⟩)
    · exact cutoff_ofGate hcap g
    · simpa using false_cutoff hs
  input := by
    rintro i s (⟨fuel,g,hC,rfl⟩ | ⟨hC,hl,ha,hb,hs,hv⟩)
    · exact input_ofGate hcap g i hC.symm
    · cases hC
  constant := by
    rintro value s (⟨fuel,g,hC,rfl⟩ | ⟨hC,hl,ha,hb,hs,hv⟩)
    · exact constant_ofGate hcap g value hC.symm
    · cases hC
      simpa using false_constant hs hv
  child := by
    rintro C s (⟨fuel,g,rfl,rfl⟩ | ⟨rfl,hl,ha,hb,hs,hv⟩) i
    swap
    · exact Fin.elim0 i
    cases fuel with
    | zero =>
        have hz : ArithmeticSourceDescriptor.arity
            (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
              (.gate 0 g)) = 0 := by
          rw [AdditionGapDescriptor.realize.eq_1, circuit_kind_gateIndex]
          cases gateKind a b g <;> simp [directSystem, directLeaf]
        exact Fin.elim0 (Fin.cast hz i)
    | succ fuel =>
        cases hk : gateKind a b g with
        | input j =>
            have hz : ArithmeticSourceDescriptor.arity
                (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
                  (.gate (fuel+1) g)) = 0 := by
              rw [AdditionGapDescriptor.realize.eq_2, circuit_kind_gateIndex, hk]
              simp [directSystem, directLeaf]
            exact Fin.elim0 (Fin.cast hz i)
        | const value =>
            have hz : ArithmeticSourceDescriptor.arity
                (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
                  (.gate (fuel+1) g)) = 0 := by
              rw [AdditionGapDescriptor.realize.eq_2, circuit_kind_gateIndex, hk]
              simp
            exact Fin.elim0 (Fin.cast hz i)
        | neg =>
            have hA : ArithmeticSourceDescriptor.arity
                (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
                  (.gate (fuel+1) g)) = 1 := by
              rw [AdditionGapDescriptor.realize.eq_2, circuit_kind_gateIndex, hk]
              rfl
            have hi : i.val = 0 := by
              have hi' : i.val < 1 := (Fin.cast hA i).isLt
              omega
            have hg : g.tag.val = 6 ∨ g.tag.val = 7 ∨ g.tag.val = 8 := by
              have ht := g.tag.isLt
              interval_cases htag : g.tag.val <;> simp [gateKind, htag] at hk <;>
                (try split_ifs at hk) <;> simp_all
            have hc : AdditionGapDescriptor.child? hcap (directSystem (a+b))
                (directLeaf a b) (.gate (fuel+1) g) i.val =
                some (.gate fuel (negChild a b g)) := by
              simp [AdditionGapDescriptor.child?, circuit_kind_gateIndex, hk, hi]
            have hsource := child_realize_exact hcap i hc rfl
            left
            refine ⟨fuel, negChild a b g, hsource, ?_⟩
            simpa [descriptor, hi] using
              (child_neg (level := level) (fuel := fuel) (slot := i.val) g hg)
        | threshold cutoff =>
            have hA : ArithmeticSourceDescriptor.arity
                (AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
                  (.gate (fuel+1) g)) = paddedGateCount cap := by
              rw [AdditionGapDescriptor.realize.eq_2, circuit_kind_gateIndex, hk]
              rfl
            have hslt : i.val < paddedGateCount cap := by
              exact (Fin.cast hA i).isLt
            let slot : Fin (paddedGateCount cap) := ⟨i.val,hslt⟩
            obtain ⟨h6,h7,h8⟩ := threshold_not_neg hk
            cases hd : decode (a := a) (b := b) slot with
            | none =>
                have hc : AdditionGapDescriptor.child? hcap (directSystem (a+b))
                    (directLeaf a b) (.gate (fuel+1) g) i.val =
                    some (.constant false) := by
                  simp [AdditionGapDescriptor.child?, circuit_kind_gateIndex, hk, hslt, slot, hd]
                have hsource := child_realize_exact hcap i hc rfl
                right
                refine ⟨by simpa [AdditionGapDescriptor.realize] using hsource, rfl, rfl, rfl,
                  child_decode_none hpow g slot hd h6 h7 h8, child_value _ _⟩
            | some childGate =>
                have henc : (encode hcap childGate).val = i.val := by
                  have heq := encode_decode hcap slot childGate hd
                  exact congrArg Fin.val heq
                by_cases he : Connected ⟨g,childGate⟩
                · have hc : AdditionGapDescriptor.child? hcap (directSystem (a+b))
                      (directLeaf a b) (.gate (fuel+1) g) i.val =
                      some (.gate fuel childGate) := by
                    simp [AdditionGapDescriptor.child?, circuit_kind_gateIndex, hk, hslt,
                      slot, hd, circuit_edge_gateIndex_iff, he]
                  have hsource := child_realize_exact hcap i hc rfl
                  left
                  refine ⟨fuel,childGate,hsource,?_⟩
                  rw [← henc]
                  exact child_encode_connected hpow hcap g childGate h6 h7 h8 he
                · have hc : AdditionGapDescriptor.child? hcap (directSystem (a+b))
                      (directLeaf a b) (.gate (fuel+1) g) i.val =
                      some (.constant false) := by
                    simp [AdditionGapDescriptor.child?, circuit_kind_gateIndex, hk, hslt,
                      slot, hd, circuit_edge_gateIndex_iff, he]
                  have hsource := child_realize_exact hcap i hc rfl
                  right
                  refine ⟨by simpa [AdditionGapDescriptor.realize] using hsource, rfl, rfl, rfl, ?_, child_value _ _⟩
                  rw [← henc]
                  exact child_encode_disconnected hpow hcap g childGate h6 h7 h8 he
  exponent_child := by
    intro C s h i
    exact exponent_child_exact s i.val

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapDescriptorQuery
