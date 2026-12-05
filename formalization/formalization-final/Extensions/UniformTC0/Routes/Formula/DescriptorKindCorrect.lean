module

public import Extensions.UniformTC0.Routes.Formula.DescriptorQueryCorrect

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine

open RV.Extensions Machines Machines.NumericExpression
open Arithmetic.ArithmeticSourceDescriptor Model
noncomputable section
variable {S : Type} {m n : Nat}

/-- Every finite-depth gate-kind query agrees with the actual fixed-allowance
compiler's local table, including early leaves and all unused padding. -/
theorem kindValue_correct (D : Descriptor S m) (H : SourceContract D n)
    (test : KindTest) (depth : Nat) {C : ThresholdCircuit n} {s : S}
    (h : H.Related C s) (gate parameter : Nat) :
    kindValue D test depth ⟨s,gate,parameter⟩ =
      kindMatches test
        (FixedDyadicCompiler.localKind (2^D.exponent s) (by positivity) depth C gate) parameter := by
  induction depth generalizing C s gate parameter with
  | zero => exact leafTest_correct D H h test gate parameter 0
  | succ d ih =>
    have ht := H.tag h
    have ha := H.arity h
    have hc := H.cutoff h
    rw [kindValue_step]
    cases C with
    | input i =>
      simp only [sourceTag] at ht
      simp only [ht, Nat.reduceLT, ite_true]
      simpa only [FixedDyadicCompiler.localKind] using leafTest_correct D H h test gate parameter d
    | const b =>
      simp only [sourceTag] at ht
      simp only [ht, Nat.reduceLT, ite_true]
      simpa only [FixedDyadicCompiler.localKind] using leafTest_correct D H h test gate parameter d
    | neg C =>
      simp only [sourceTag] at ht
      simp only [ht, Nat.lt_irrefl, ite_false, ite_true, one_mul,
        FixedDyadicCompiler.localKind, ← block_eq_budget]
      by_cases hg : gate < block D d s
      · rw [if_pos hg, if_pos hg]
        have hz : gate / block D d s = 0 := Nat.div_eq_of_lt hg
        have hm : gate % block D d s = gate := Nat.mod_eq_of_lt hg
        have he : D.exponent (D.child s 0) = D.exponent s := H.exponent_child h (0 : Fin 1)
        have hrC : H.Related C (D.child s 0) := H.child h ⟨0,by simp⟩
        have hr := ih hrC gate parameter
        simp only [he] at hr
        simpa only [next, hz, hm, Bool.false_eq_true, ite_false,
          Arithmetic.ArithmeticSourceDescriptor.child, Fin.val_zero, he] using hr
      · rw [if_neg hg, if_neg hg]
        by_cases he : gate = block D d s
        · rw [if_pos he, if_pos he]
          exact innerTest_neg D test d ⟨s,gate,parameter⟩ ht
        · rw [if_neg he, if_neg he]
          exact paddingTest_correct D test d ⟨s,gate,parameter⟩
    | threshold a t children =>
      simp only [sourceTag] at ht
      simp only [Arithmetic.ArithmeticSourceDescriptor.arity] at ha
      simp only [Arithmetic.ArithmeticSourceDescriptor.cutoff] at hc
      simp only [ht, Nat.reduceLT, show ¬(3 : Nat) = 2 by decide, ite_false, ha,
        FixedDyadicCompiler.localKind, ← block_eq_budget]
      by_cases hg : gate < a * block D d s
      · rw [if_pos hg, dif_pos hg]
        let i : Fin a := ⟨gate / block D d s,
          (Nat.div_lt_iff_lt_mul (by unfold block; positivity : 0 < block D d s)).mpr (by
            simpa only [Nat.mul_comm] using hg)⟩
        have he := H.exponent_child h i
        have hrC : H.Related (children i) (D.child s i.val) := H.child h i
        have hr := ih hrC (gate % block D d s) parameter
        simp only [he] at hr
        simpa only [next, Bool.false_eq_true, ite_false,
          Arithmetic.ArithmeticSourceDescriptor.child, i, he,
          GateBlock.blockIndex] using hr
      · rw [if_neg hg, dif_neg hg]
        by_cases he : gate = a * block D d s
        · rw [if_pos he, if_pos he]
          simpa only [ha, hc] using innerTest_threshold (n := n) D test d ⟨s,gate,parameter⟩ ht
        · rw [if_neg he, if_neg he]
          exact paddingTest_correct D test d ⟨s,gate,parameter⟩

end
end RV.Extensions.UniformTC0.Routes.Formula.DescriptorQueryMachine
