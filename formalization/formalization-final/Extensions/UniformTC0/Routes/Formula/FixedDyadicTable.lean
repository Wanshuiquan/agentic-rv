module

public import Extensions.UniformTC0.Routes.Formula.FixedDyadicStructure

@[expose] public section

/-! Arithmetic local tables for the fixed-allowance compiler.  Every address
calculation uses only the supplied radix and remaining depth. -/

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization
open RV.Extensions.UniformTC0.Routes.Composition

noncomputable section

variable {n : Nat}

/-- Numeric output inside a fixed block. -/
def localOutput (radix : Nat) : Nat → ThresholdCircuit n → Nat
  | _, .input _ => 0
  | _, .const _ => 0
  | 0, .neg _ => 0
  | 0, .threshold _ _ _ => 0
  | d+1, .neg _ => budget radix d
  | d+1, .threshold arity _ _ => arity * budget radix d

/-- Total gate-kind table; unused padding addresses are false constants. -/
def localKind (radix : Nat) (hr : 0 < radix) : Nat → ThresholdCircuit n → Nat → GateKind n
  | _, .input i, q => if q = 0 then .input i else .const false
  | _, .const b, q => if q = 0 then .const b else .const false
  | 0, .neg _, _ => .const false
  | 0, .threshold _ _ _, _ => .const false
  | d+1, .neg C, q =>
      let slot := budget radix d
      if q < slot then localKind radix hr d C q
      else if q = slot then .neg else .const false
  | d+1, .threshold arity cutoff child, q =>
      let slot := budget radix d
      if hq : q < arity * slot then
        localKind radix hr d (child (GateBlock.blockIndex arity
          (budget_pos hr d) q hq)) (q % slot)
      else if q = arity * slot then
        .threshold (TreeCompiler.effectiveCutoff arity cutoff)
      else .const false
termination_by depth _ _ => depth

/-- Total edge table, including recursive child-output addresses at roots. -/
def localEdge (radix : Nat) (hr : 0 < radix) : Nat → ThresholdCircuit n → Nat → Nat → Bool
  | _, .input _, _, _ => false
  | _, .const _, _, _ => false
  | 0, .neg _, _, _ => false
  | 0, .threshold _ _ _, _, _ => false
  | d+1, .neg C, parent, child =>
      let slot := budget radix d
      if parent < slot then
        if child < slot then localEdge radix hr d C parent child else false
      else if parent = slot then decide (child = localOutput radix d C)
      else false
  | d+1, .threshold arity _ children, parent, child =>
      let slot := budget radix d
      if hp : parent < arity * slot then
        if hc : child < arity * slot then
          if hsame : parent / slot = child / slot then
            localEdge radix hr d
              (children (GateBlock.blockIndex arity
                (budget_pos hr d) parent hp))
              (parent % slot) (child % slot)
          else false
        else false
      else if parent = arity * slot then
        decide (∃ i : Fin arity,
          child = i.val * slot + localOutput radix d (children i))
      else false
termination_by depth _ _ _ => depth

/-- The compiler output has the closed-form fixed-layout address. -/
theorem compileAt_output_val (radix s : Nat) (hr : s + 1 ≤ radix)
    (depth : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s)
    (hd : C.depth ≤ depth) :
    (compileAt radix s hr depth C hs hd).output.val = localOutput radix depth C := by
  induction depth generalizing C with
  | zero =>
      cases C with
      | input i => rw [compileAt.eq_1]; rfl
      | const b => rw [compileAt.eq_2]; rfl
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff child => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i => rw [compileAt.eq_5]; rfl
      | const b => rw [compileAt.eq_6]; rfl
      | neg C =>
          rw [compileAt.eq_7]
          simp [localOutput, pad, padGate, negate, unaryRoot]
      | threshold arity cutoff child =>
          rw [compileAt.eq_8]
          rfl

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler


namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization
open RV.Extensions.UniformTC0.Routes.Composition

noncomputable section
variable {n : Nat}

/-- The arithmetic kind table is exactly the kind field of the compiled block. -/
theorem compileAt_kind (radix s : Nat) (hr : s + 1 ≤ radix)
    (depth : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s)
    (hd : C.depth ≤ depth) (q : Fin (budget radix depth)) :
    (compileAt radix s hr depth C hs hd).kind q =
      localKind radix (by omega) depth C q.val := by
  induction depth generalizing C with
  | zero =>
      cases C with
      | input i =>
          rw [compileAt.eq_1]
          simp only [pad, TreeCompiler.compile, TreeCompiler.gateCount, localKind]
          by_cases h : q.val = 0 <;> simp [h] <;> omega
      | const b =>
          rw [compileAt.eq_2]
          simp only [pad, TreeCompiler.compile, TreeCompiler.gateCount,
            GateBlock.constant, localKind]
          by_cases h : q.val = 0 <;> simp [h] <;> omega
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff child => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i =>
          rw [compileAt.eq_5]
          simp only [pad, TreeCompiler.compile, TreeCompiler.gateCount, localKind]
          by_cases h : q.val = 0 <;> simp [h] <;> omega
      | const b =>
          rw [compileAt.eq_6]
          simp only [pad, TreeCompiler.compile, TreeCompiler.gateCount,
            GateBlock.constant, localKind]
          by_cases h : q.val = 0 <;> simp [h] <;> omega
      | neg C =>
          rw [compileAt.eq_7]
          let slot := budget radix d
          by_cases hchild : q.val < slot
          · have hraw : q.val < slot + 1 := by omega
            simp only [pad]
            rw [dif_pos hraw]
            change (negate (compileAt radix s hr d C _ _).toCircuit).kind
              ⟨q.val, hraw⟩ = _
            simp only [negate, negKind]
            rw [dif_pos hchild]
            rw [localKind.eq_5, if_pos hchild]
            exact ih C (by simp only [ThresholdCircuit.size] at hs ⊢; omega)
              (by simp only [ThresholdCircuit.depth] at hd ⊢; omega)
              ⟨q.val, hchild⟩
          · by_cases hroot : q.val = slot
            · have hraw : q.val < slot + 1 := by omega
              simp only [pad]
              rw [dif_pos hraw]
              change (negate (compileAt radix s hr d C _ _).toCircuit).kind
                ⟨q.val, hraw⟩ = _
              simp [negate, negKind, localKind, hchild, hroot, slot]
            · have hout : ¬q.val < slot + 1 := by omega
              simp [pad, localKind, hchild, hroot, hout, slot]
      | threshold arity cutoff child =>
          rw [compileAt.eq_8]
          let slot := budget radix d
          have hslot : 0 < slot := budget_pos (by omega : 0 < radix) d
          by_cases hblock : q.val < arity * slot
          · have hraw : q.val < arity * slot + 1 := by omega
            simp only [pad]
            rw [dif_pos hraw]
            change (GateBlock.parallelThreshold arity hslot
              (fun i => compileAt radix s hr d (child i) _ _)
              (TreeCompiler.effectiveCutoff arity cutoff)).kind ⟨q.val, hraw⟩ = _
            simp only [GateBlock.parallelThreshold]
            rw [dif_pos hblock]
            rw [localKind.eq_6]
            rw [dif_pos hblock]
            let i := GateBlock.blockIndex arity hslot q.val hblock
            let r := GateBlock.localIndex hslot q.val
            change (compileAt radix s hr d (child i) _ _).kind r =
              localKind radix _ d (child i) r.val
            exact ih (child i) ((child_size_le child i).trans hs)
              (child_depth_le child hd i) r
          · by_cases hroot : q.val = arity * slot
            · have hraw : q.val < arity * slot + 1 := by omega
              simp only [pad]
              rw [dif_pos hraw]
              change (GateBlock.parallelThreshold arity hslot
                (fun i => compileAt radix s hr d (child i) _ _)
                (TreeCompiler.effectiveCutoff arity cutoff)).kind ⟨q.val, hraw⟩ = _
              simp [GateBlock.parallelThreshold, localKind, hblock, hroot, slot]
            · have hout : ¬q.val < arity * slot + 1 := by omega
              simp [pad, localKind, hblock, hroot, hout, slot]

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

namespace RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler

open Model Model.IndexedCircuit
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Totalization
open RV.Extensions.UniformTC0.Routes.Composition

noncomputable section
variable {n : Nat}

/-- The arithmetic edge table is exactly the edge field of the compiled block. -/
theorem compileAt_edge (radix s : Nat) (hr : s + 1 ≤ radix)
    (depth : Nat) (C : ThresholdCircuit n) (hs : C.size ≤ s)
    (hd : C.depth ≤ depth) (parent child : Fin (budget radix depth)) :
    (compileAt radix s hr depth C hs hd).edge parent child =
      localEdge radix (by omega) depth C parent.val child.val := by
  induction depth generalizing C with
  | zero =>
      cases C with
      | input i => rw [compileAt.eq_1]; simp [pad, TreeCompiler.compile, localEdge]
      | const b => rw [compileAt.eq_2]; simp [pad, TreeCompiler.compile, GateBlock.constant, localEdge]
      | neg C => simp [ThresholdCircuit.depth] at hd
      | threshold arity cutoff children => simp [ThresholdCircuit.depth] at hd
  | succ d ih =>
      cases C with
      | input i => rw [compileAt.eq_5]; simp [pad, TreeCompiler.compile, localEdge]
      | const b => rw [compileAt.eq_6]; simp [pad, TreeCompiler.compile, GateBlock.constant, localEdge]
      | neg C =>
          rw [compileAt.eq_7]
          let slot := budget radix d
          have hslot : 0 < slot := budget_pos (by omega : 0 < radix) d
          by_cases hp : parent.val < slot
          · have hpraw : parent.val < slot + 1 := by omega
            by_cases hc : child.val < slot
            · have hcraw : child.val < slot + 1 := by omega
              simp only [pad]
              rw [dif_pos hpraw, dif_pos hcraw]
              change (negate (compileAt radix s hr d C _ _).toCircuit).edge
                ⟨parent.val, hpraw⟩ ⟨child.val, hcraw⟩ = _
              simp only [negate, negEdge]
              rw [dif_pos hp, dif_pos hc]
              rw [localEdge.eq_5, if_pos hp, if_pos hc]
              exact ih C (by simp only [ThresholdCircuit.size] at hs ⊢; omega)
                (by simp only [ThresholdCircuit.depth] at hd ⊢; omega)
                ⟨parent.val, hp⟩ ⟨child.val, hc⟩
            · by_cases hcroot : child.val = slot
              · have hcraw : child.val < slot + 1 := by omega
                simp [pad, negate, negEdge, localEdge, hp, hc, hcroot, hpraw, hcraw, slot]
              · have hcout : ¬child.val < slot + 1 := by omega
                simp [pad, localEdge, hp, hc, hcroot, hpraw, hcout, slot]
          · by_cases hproot : parent.val = slot
            · have hpraw : parent.val < slot + 1 := by omega
              by_cases hcraw : child.val < slot + 1
              · simp only [pad]
                rw [dif_pos hpraw, dif_pos hcraw]
                change (negate (compileAt radix s hr d C _ _).toCircuit).edge
                  ⟨parent.val, hpraw⟩ ⟨child.val, hcraw⟩ = _
                simp only [negate, negEdge]
                rw [dif_neg hp]
                rw [localEdge.eq_5, if_neg hp, if_pos hproot]
                simp only [decide_eq_decide]
                constructor
                · intro heq
                  have hv := congrArg Fin.val heq
                  simp only [unaryGate_val] at hv
                  rw [compileAt_output_val] at hv
                  exact hv
                · intro heq
                  apply Fin.ext
                  simp only [unaryGate_val]
                  rw [compileAt_output_val]
                  exact heq
              · have hcout : ¬child.val = localOutput radix d C := by
                  intro heq
                  have ho := (compileAt radix s hr d C (by
                    simp only [ThresholdCircuit.size] at hs ⊢; omega) (by
                    simp only [ThresholdCircuit.depth] at hd ⊢; omega)).output.isLt
                  rw [compileAt_output_val] at ho
                  omega
                simp [pad, localEdge, hp, hproot, hpraw, hcraw, hcout, slot]
            · have hpout : ¬parent.val < slot + 1 := by omega
              simp [pad, localEdge, hp, hproot, hpout, slot]
      | threshold arity cutoff children =>
          rw [compileAt.eq_8]
          let slot := budget radix d
          have hslot : 0 < slot := budget_pos (by omega : 0 < radix) d
          by_cases hp : parent.val < arity * slot
          · have hpraw : parent.val < arity * slot + 1 := by omega
            by_cases hc : child.val < arity * slot
            · have hcraw : child.val < arity * slot + 1 := by omega
              simp only [pad]
              rw [dif_pos hpraw, dif_pos hcraw]
              change (GateBlock.parallelThreshold arity hslot
                (fun i => compileAt radix s hr d (children i) _ _)
                (TreeCompiler.effectiveCutoff arity cutoff)).edge
                ⟨parent.val, hpraw⟩ ⟨child.val, hcraw⟩ = _
              simp only [GateBlock.parallelThreshold]
              rw [dif_pos hp, dif_pos hc]
              rw [localEdge.eq_6, dif_pos hp, dif_pos hc]
              by_cases hsame : parent.val / slot = child.val / slot
              · rw [dif_pos (by exact Fin.ext hsame)]
                rw [dif_pos hsame]
                let i := GateBlock.blockIndex arity hslot parent.val hp
                let pp := GateBlock.localIndex hslot parent.val
                let qq := GateBlock.localIndex hslot child.val
                change (compileAt radix s hr d (children i) _ _).edge pp qq =
                  localEdge radix _ d (children i) pp.val qq.val
                exact ih (children i) ((child_size_le children i).trans hs)
                  (child_depth_le children hd i) pp qq
              · have hfin : GateBlock.blockIndex arity hslot parent.val hp ≠
                    GateBlock.blockIndex arity hslot child.val hc := by
                  intro h
                  exact hsame (congrArg Fin.val h)
                rw [dif_neg hfin, dif_neg hsame]
            · by_cases hcroot : child.val = arity * slot
              · have hcraw : child.val < arity * slot + 1 := by omega
                simp [pad, GateBlock.parallelThreshold, localEdge, hp, hc,
                  hcroot, hpraw, hcraw, slot]
              · have hcout : ¬child.val < arity * slot + 1 := by omega
                simp [pad, localEdge, hp, hc, hcroot, hpraw, hcout, slot]
          · by_cases hproot : parent.val = arity * slot
            · have hpraw : parent.val < arity * slot + 1 := by omega
              by_cases hcraw : child.val < arity * slot + 1
              · simp only [pad]
                rw [dif_pos hpraw, dif_pos hcraw]
                change (GateBlock.parallelThreshold arity hslot
                  (fun i => compileAt radix s hr d (children i) _ _)
                  (TreeCompiler.effectiveCutoff arity cutoff)).edge
                  ⟨parent.val, hpraw⟩ ⟨child.val, hcraw⟩ = _
                simp only [GateBlock.parallelThreshold]
                rw [dif_neg hp]
                rw [localEdge.eq_6, dif_neg hp, if_pos hproot]
                simp only [decide_eq_decide]
                constructor
                · rintro ⟨i, hi⟩
                  refine ⟨i, ?_⟩
                  have hv := congrArg Fin.val hi
                  simp only [GateBlock.embed_val] at hv
                  rw [← compileAt_output_val] 
                  exact hv
                · rintro ⟨i, hi⟩
                  refine ⟨i, Fin.ext ?_⟩
                  simp only [GateBlock.embed_val]
                  rw [compileAt_output_val]
                  exact hi
              · have hno : ¬∃ i : Fin arity,
                    child.val = i.val * slot + localOutput radix d (children i) := by
                  rintro ⟨i, hi⟩
                  have ho := (compileAt radix s hr d (children i)
                    ((child_size_le children i).trans hs)
                    (child_depth_le children hd i)).output.isLt
                  rw [compileAt_output_val] at ho
                  have hib := i.isLt
                  have : child.val < arity * slot := by nlinarith
                  omega
                simp [pad, localEdge, hp, hproot, hpraw, hcraw, hno, slot]
            · have hpout : ¬parent.val < arity * slot + 1 := by omega
              simp [pad, localEdge, hp, hproot, hpout, slot]

end
end RV.Extensions.UniformTC0.Routes.Formula.FixedDyadicCompiler
