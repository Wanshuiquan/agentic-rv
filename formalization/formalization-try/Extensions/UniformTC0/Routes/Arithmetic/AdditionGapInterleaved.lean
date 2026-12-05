module
public import Extensions.UniformTC0.Routes.Arithmetic.AdditionGapMappedFamily
public import Extensions.UniformTC0.Routes.Formula.InterleavedBitFamily

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapInterleaved
open RV.Extensions Machines
open Machines.NumericExpression Formula DescriptorQueryMachine DescriptorFamily
open AdditionGapDescriptor AdditionGapDescriptorQuery AdditionGapRootMachine
open RV.Extensions.UniformTC0.Layout.AdditionSpec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

/-- Subtraction-free operand address: a left input column `j` becomes `2j`,
and a right input column `j` becomes `2j+1`. -/
def leafExpr : AdditionGapDescriptorQuery.E :=
  eqE inputSide (.literal 1) (.add (.field 6) (.field 6))
    (.add (.add (.field 6) (.field 6)) (.literal 1))

def leafIndex (s : State) : Nat := env.evaluate leafExpr s

def leafIndexWitness : WordLinearWitness encoding Computability.encodeNat leafIndex :=
  (env.compile leafExpr).outputCongr Computability.encodeNat leafIndex (by intro s; rfl)

@[simp] theorem leafIndex_eq (s : State) :
    leafIndex s = if env.evaluate inputSide s = 1 then s.column+s.column
      else s.column+s.column+1 := by
  simp [leafIndex,leafExpr,eqE,env,Environment.evaluate,Expr.eval,fields]

@[simp] theorem leafIndex_left {a b level fuel : Nat} (j : Fin a) :
    leafIndex (ofGate level fuel (leftGate a b ⟨j.val,by simp [columns]⟩)) =
      j.val+j.val := by
  rw [leafIndex_eq,evaluate_inputSide_ofGate]
  simp [ofGate,leftGate,mkGate,j.isLt]

@[simp] theorem leafIndex_right {a b level fuel : Nat} (j : Fin b) :
    leafIndex (ofGate level fuel (rightGate a b ⟨j.val,by simp [columns]⟩)) =
      j.val+j.val+1 := by
  rw [leafIndex_eq,evaluate_inputSide_ofGate]
  simp [ofGate,rightGate,mkGate,j.isLt]

theorem interleave_addCases_left {a b : Nat} (i : Fin (a+b)) (h : i.val < a) :
    Fin.addCases (fun j : Fin a => j.val+j.val) (fun j : Fin b => j.val+j.val+1) i =
      i.val+i.val := by
  let j : Fin a := ⟨i.val,h⟩
  have hi : i = Fin.castAdd b j := Fin.ext rfl
  calc
    _ = Fin.addCases (fun j : Fin a => j.val+j.val) (fun j : Fin b => j.val+j.val+1)
        (Fin.castAdd b j) := congrArg _ hi
    _ = j.val+j.val := Fin.addCases_left j
    _ = i.val+i.val := rfl

theorem interleave_addCases_right {a b : Nat} (i : Fin (a+b)) (h : a ≤ i.val) :
    Fin.addCases (fun j : Fin a => j.val+j.val) (fun j : Fin b => j.val+j.val+1) i =
      (i.val-a)+(i.val-a)+1 := by
  have hj : i.val-a < b := by omega
  let j : Fin b := ⟨i.val-a,hj⟩
  have hi : i = Fin.natAdd a j := Fin.ext (by simp [j]; omega)
  calc
    _ = Fin.addCases (fun j : Fin a => j.val+j.val) (fun j : Fin b => j.val+j.val+1)
        (Fin.natAdd a j) := congrArg _ hi
    _ = j.val+j.val+1 := Fin.addCases_right j
    _ = (i.val-a)+(i.val-a)+1 := rfl


/-- The address agrees with the interleaved position selected by every
actual input-kind gate. -/
theorem leafIndex_of_gateKind_input {a b level fuel : Nat} (g : Gate a b)
    (i : Fin (a+b)) (hi : gateKind a b g = .input i) :
    leafIndex (ofGate level fuel g) = Fin.addCases (fun j : Fin a => j.val+j.val)
      (fun j : Fin b => j.val+j.val+1) i := by
  rw [leafIndex_eq,evaluate_inputSide_ofGate]
  rcases g with ⟨tag,column,source,variant⟩
  have ht := tag.isLt
  interval_cases htag : tag.val <;> simp only [gateKind,htag] at hi
  all_goals try split at hi
  all_goals try contradiction
  all_goals injection hi with hii
  all_goals subst i
  all_goals first
    | rw [interleave_addCases_left (a:=a) (b:=b) _ (by assumption)] <;> simp [ofGate,Fin.ext_iff,htag,‹column.val < a›]
    | rw [interleave_addCases_right (a:=a) (b:=b) _ (by simp)] <;> simp [ofGate,Fin.ext_iff,htag,‹column.val < b›]


/-- On every genuine input source, `leafIndex` agrees with the canonical
interleaving of the direct concatenated circuit input. -/
theorem leafIndex_of_input {a b cap level fuel : Nat} (hcap : columns a b ≤ cap)
    (g : Gate a b) (i : Fin (a+b))
    (hi : AdditionGapDescriptor.realize hcap (directSystem (a+b)) (directLeaf a b)
      (.gate fuel g) = .input i) :
    leafIndex (ofGate level fuel g) = Fin.addCases (fun j : Fin a => j.val+j.val)
      (fun j : Fin b => j.val+j.val+1) i := by
  apply leafIndex_of_gateKind_input g i
  cases fuel with
  | zero =>
      rw [AdditionGapDescriptor.realize.eq_1,circuit_kind_gateIndex] at hi
      cases hk : gateKind a b g <;> simp_all [directSystem,directLeaf]
  | succ fuel =>
      rw [AdditionGapDescriptor.realize.eq_2,circuit_kind_gateIndex] at hi
      cases hk : gateKind a b g <;> simp_all [directSystem,directLeaf]


variable {C : Type} {c : Nat} {I : Type} {width : I → Nat} {index : C → I}

/-- Actual carry-lookahead family whose operand provider uses the common
`2j`/`2j+1` interleaving convention. -/
def family (cf : C → Fin c → Nat)
    (level a b cap : C → Nat)
    (hpow : ∀ x, cap x = 2^(level x))
    (hcap : ∀ x, columns (a x) (b x) ≤ cap x)
    (L : DescriptorFamily.Family (AdditionGapMappedFamily.queryEncoding cf)
      width (fun q => index q.1))
    (P : WordLinearWitness (AdditionGapMappedFamily.queryEncoding cf)
      Computability.encodeNat (fun q => cap q.1))
    (A : WordLinearWitness (AdditionGapMappedFamily.queryEncoding cf)
      Computability.encodeNat (fun q => a q.1))
    (B : WordLinearWitness (AdditionGapMappedFamily.queryEncoding cf)
      Computability.encodeNat (fun q => b q.1))
    (out : C × Nat → Nat)
    (Q : WordLinearWitness (AdditionGapMappedFamily.queryEncoding cf)
      Computability.encodeNat out)
    (hq : ∀ q : C × Nat, out q < columns (a q.1) (b q.1)) :
    DescriptorFamily.Family (AdditionGapMappedFamily.queryEncoding cf)
      width (fun q => index q.1) :=
  AdditionGapMappedFamily.family cf level a b cap leafIndex
    (fun x i => Fin.addCases (fun j : Fin (a x) => j.val+j.val)
      (fun j : Fin (b x) => j.val+j.val+1) i)
    leafIndexWitness hpow hcap (by
      intro x i state hs
      change Related (a x) (b x) (cap x) (level x) (hcap x) (.input i) state at hs
      rcases hs with ⟨fuel,g,hC,rfl⟩ | ⟨hC,_⟩
      · exact leafIndex_of_input (hcap x) g i hC.symm
      · contradiction)
    L P A B out Q hq

end
end RV.Extensions.UniformTC0.Routes.Arithmetic.AdditionGapInterleaved
