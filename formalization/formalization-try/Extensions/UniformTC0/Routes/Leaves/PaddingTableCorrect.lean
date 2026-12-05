module

public import Extensions.UniformTC0.Routes.Leaves.PaddingTable

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Leaves.PaddingTable
open Structured Layout Model
open RV.Extensions.UniformTC0.Routes.Formula RV.Extensions.UniformTC0.Routes.Formula.GateBlock
open RV.Extensions.UniformTC0.Routes.Totalization
noncomputable section
variable {σ : Vocabulary} {n k : Nat}
local notation "W" => width σ n k
local notation "C" => Padding.circuit (σ:=σ) (n:=n) (k:=k)

theorem answerAt_isInput_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (length gate input : Nat) :
 answerAt (C order) (.isInput length gate input) = true ↔
 gate < 2*W ∧ gate%2=0 ∧ usedAt (n:=n) (k:=k) order (gate/2)=false ∧ input=gate/2 := by
  classical
  rw [answerAt]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hg,hi,hkind⟩
    let g : Fin (W*2+1) := ⟨gate, by simpa [Nat.mul_comm] using hg⟩
    have heq : (C order).kind g = GateKind.input ⟨input,hi⟩ := hkind
    rcases parallel_gate_cases W (by omega : 0<2) g with hblock|hroot
    · rcases hblock with ⟨i,q,hgq⟩
      have hv := congrArg Fin.val hgq
      rw [hgq] at heq
      have hq : q = (0 : Fin 2) ∨ q = (1 : Fin 2) := by
        fin_cases q <;> simp
      rcases hq with rfl | rfl
      · by_cases hu : ExplicitUsed order (unrank i)
        · rw [kind_even_used order i hu] at heq
          cases heq
        · rw [kind_even_unused order i hu] at heq
          have hii : i.val = input := by
            simpa using congrArg (fun z => match z with | GateKind.input x => x.val | _ => 0) heq
          simp only [embed_val] at hv
          subst input
          have hused : usedAt (n:=n) (k:=k) order i.val = false := by
            unfold usedAt; simp [i.isLt, hu]
          dsimp [g] at hv
          have hdiv : gate / 2 = i.val := by omega
          exact ⟨by omega, by omega, by simpa [hdiv] using hused, by omega⟩
      · by_cases hu : ExplicitUsed order (unrank i)
        · rw [kind_odd_used order i hu] at heq
          cases heq
        · rw [kind_odd_unused order i hu] at heq
          cases heq
    · rw [hroot] at heq
      have hr := parallelThreshold_kind_root W (by omega : 0<2)
        (Padding.block order) W
      change (C order).kind (root W 2) = GateKind.threshold W at hr
      rw [hr] at heq
      cases heq
  · rintro ⟨hgate,heven,hunused,rfl⟩
    have hi : gate/2 < W := by omega
    let i : Fin W := ⟨gate/2,hi⟩
    have hu : ¬ ExplicitUsed order (unrank i) := by
      intro hu
      have : usedAt (n:=n) (k:=k) order (gate/2)=true :=
        (usedAt_eq_true_iff order _).2 ⟨hi,hu⟩
      simp_all
    refine ⟨by omega, hi, ?_⟩
    have hgateeq : (⟨gate, by omega⟩ : Fin (W*2+1)) = embed W i (0:Fin 2) := by
      apply Fin.ext
      simp [embed_val, i]
      omega
    rw [hgateeq]
    change (C order).kind (embed W i (0 : Fin 2)) = GateKind.input i
    exact kind_even_unused order i hu

theorem answerAt_isConst_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (length gate : Nat) (value : Bool) :
 answerAt (C order) (.isConst length gate value) = true ↔
 gate < 2*W ∧ usedAt (n:=n) (k:=k) order (gate/2)=true ∧ value=true := by
  classical
  rw [answerAt]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hg,hkind⟩
    let g : Fin (W*2+1) := ⟨gate, by simpa [Nat.mul_comm] using hg⟩
    have heq : (C order).kind g = GateKind.const value := hkind
    rcases parallel_gate_cases W (by omega : 0<2) g with hb|hr
    · rcases hb with ⟨i,q,hgq⟩
      have hv := congrArg Fin.val hgq; dsimp [g] at hv
      rw [hgq] at heq
      have hq : q=(0:Fin 2) ∨ q=(1:Fin 2) := by fin_cases q <;> simp
      rcases hq with rfl|rfl <;> by_cases hu : ExplicitUsed order (unrank i)
      · rw [kind_even_used order i hu] at heq
        have hval : value=true := by cases value <;> simp_all
        have hd : gate/2=i.val := by simp [embed_val] at hv; omega
        exact ⟨by simp [embed_val] at hv; omega,
          by
            unfold usedAt
            rw [dif_pos (by rw [hd]; exact i.isLt)]
            simp only [decide_eq_true_eq]
            convert hu using 2
            apply Fin.ext
            exact hd, hval⟩
      · rw [kind_even_unused order i hu] at heq; cases heq
      · rw [kind_odd_used order i hu] at heq
        have hval : value=true := by cases value <;> simp_all
        have hd : gate/2=i.val := by simp [embed_val] at hv; omega
        exact ⟨by simp [embed_val] at hv; omega,
          by
            unfold usedAt
            rw [dif_pos (by rw [hd]; exact i.isLt)]
            simp only [decide_eq_true_eq]
            convert hu using 2
            apply Fin.ext
            exact hd, hval⟩
      · rw [kind_odd_unused order i hu] at heq; cases heq
    · rw [hr] at heq
      have hk := parallelThreshold_kind_root W (by omega : 0<2) (Padding.block order) W
      change (C order).kind (root W 2)=GateKind.threshold W at hk
      rw [hk] at heq; cases heq
  · rintro ⟨hg,hu,rfl⟩
    have hi : gate/2<W := by omega
    let i : Fin W := ⟨gate/2,hi⟩
    have hused : ExplicitUsed order (unrank i) := by
      rcases (usedAt_eq_true_iff order _).1 hu with ⟨_,h⟩; simpa [i] using h
    let q : Fin 2 := ⟨gate%2, Nat.mod_lt _ (by omega)⟩
    have heq : (⟨gate,by omega⟩ : Fin (W*2+1)) = embed W i q := by
      apply Fin.ext; simp [embed_val,i,q]; omega
    refine ⟨by omega, ?_⟩
    rw [heq]
    by_cases hq : q = (0 : Fin 2)
    · rw [hq]
      exact kind_even_used order i hused
    · have hq1 : q = (1 : Fin 2) := by apply Fin.ext; omega
      rw [hq1]
      exact kind_odd_used order i hused


theorem answerAt_isThreshold_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (length gate cutoff : Nat) :
 answerAt (C order) (.isThreshold length gate cutoff) = true ↔
 gate=2*W ∧ cutoff=W := by
  classical
  rw [answerAt]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hg,hkind⟩
    let g : Fin (W*2+1) := ⟨gate, by simpa [Nat.mul_comm] using hg⟩
    have heq : (C order).kind g = GateKind.threshold cutoff := hkind
    rcases parallel_gate_cases W (by omega : 0<2) g with hb|hr
    · rcases hb with ⟨i,q,hgq⟩
      rw [hgq] at heq
      have hq : q=(0:Fin 2) ∨ q=(1:Fin 2) := by fin_cases q <;> simp
      rcases hq with rfl|rfl <;> by_cases hu : ExplicitUsed order (unrank i)
      · rw [kind_even_used order i hu] at heq; cases heq
      · rw [kind_even_unused order i hu] at heq; cases heq
      · rw [kind_odd_used order i hu] at heq; cases heq
      · rw [kind_odd_unused order i hu] at heq; cases heq
    · have hv := congrArg Fin.val hr
      have hk := parallelThreshold_kind_root W (by omega : 0<2) (Padding.block order) W
      change (C order).kind (root W 2)=GateKind.threshold W at hk
      rw [hr, hk] at heq
      have hc : cutoff=W := (GateKind.threshold.inj heq).symm
      dsimp [g] at hv
      exact ⟨by simpa [root_val, Nat.mul_comm] using hv,hc⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp [Nat.mul_comm], ?_⟩
    have heq : (⟨2*W,by omega⟩ : Fin (W*2+1)) = root W 2 := by apply Fin.ext; simp [root_val,Nat.mul_comm]
    rw [heq, parallelThreshold_kind_root]


theorem answerAt_isNeg_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (length gate : Nat) :
 answerAt (C order) (.isNeg length gate) = true ↔
 gate<2*W ∧ gate%2=1 ∧ usedAt (n:=n) (k:=k) order (gate/2)=false := by
  classical
  rw [answerAt]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hg,hkind⟩
    let g : Fin (W*2+1) := ⟨gate,by simpa [Nat.mul_comm] using hg⟩
    have heq : (C order).kind g=GateKind.neg := hkind
    rcases parallel_gate_cases W (by omega : 0<2) g with hb|hr
    · rcases hb with ⟨i,q,hgq⟩
      have hv:=congrArg Fin.val hgq; dsimp [g] at hv
      rw [hgq] at heq
      have hq:q=(0:Fin 2)∨q=(1:Fin 2):=by fin_cases q <;> simp
      rcases hq with rfl|rfl <;> by_cases hu:ExplicitUsed order (unrank i)
      · rw [kind_even_used order i hu] at heq; cases heq
      · rw [kind_even_unused order i hu] at heq; cases heq
      · rw [kind_odd_used order i hu] at heq; cases heq
      · rw [kind_odd_unused order i hu] at heq
        have hd:gate/2=i.val:=by simp at hv; omega
        refine ⟨by simp at hv; omega, by simp at hv; omega, ?_⟩
        unfold usedAt
        rw [dif_pos (by rw [hd]; exact i.isLt)]
        simp only [decide_eq_false_iff_not]
        intro hh; apply hu
        convert hh using 2
        apply Fin.ext; exact hd.symm
    · rw [hr] at heq
      have hk:=parallelThreshold_kind_root W (by omega:0<2) (Padding.block order) W
      change (C order).kind (root W 2)=GateKind.threshold W at hk
      rw [hk] at heq; cases heq
  · rintro ⟨hg,hodd,hu⟩
    have hi:gate/2<W:=by omega
    let i:Fin W:=⟨gate/2,hi⟩
    have hn:¬ExplicitUsed order (unrank i):=by
      intro hh
      have ht:(usedAt (n:=n) (k:=k) order (gate/2)=true):=
        (usedAt_eq_true_iff order _).2 ⟨hi,by simpa [i] using hh⟩
      simp_all
    refine ⟨by omega,?_⟩
    have heq:(⟨gate,by omega⟩:Fin (W*2+1))=embed W i (1:Fin 2):=by
      apply Fin.ext; simp [embed_val,i]; omega
    rw [heq]
    change (C order).kind (embed W i (1:Fin 2))=GateKind.neg
    exact kind_odd_unused order i hn


@[simp] theorem block_output (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i:Fin W) :
 (Padding.block order i).output=(1:Fin 2) := by
  classical
  by_cases h:ExplicitUsed order (unrank i)
  · rw [Padding.block_eq_pass order i h]
  · rw [Padding.block_eq_false order i h]

@[simp] theorem block_edge_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (i:Fin W) (p q:Fin 2) :
 (Padding.block order i).edge p q=true ↔
 ¬ExplicitUsed order (unrank i) ∧ p.val=1 ∧ q.val=0 := by
  classical
  by_cases h:ExplicitUsed order (unrank i)
  · rw [Padding.block_eq_pass order i h]
    fin_cases p <;> fin_cases q <;> simp [h,Padding.passBlock,Padding.pass]
  · rw [Padding.block_eq_false order i h]
    fin_cases p <;> fin_cases q <;> simp [h,Padding.falseBlock,InputBit.isFalse]


@[simp] theorem usedAt_fin_false_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (i:Fin W) :
 usedAt (n:=n) (k:=k) order i.val=false ↔ ¬ExplicitUsed order (unrank i) := by
  constructor
  · intro _ hu
    have ht := (usedAt_eq_true_iff order i.val).2 ⟨i.isLt,hu⟩
    simp_all
  · intro hn
    cases h:usedAt (n:=n) (k:=k) order i.val
    · rfl
    · have hu := (usedAt_eq_true_iff order i.val).1 h |>.choose_spec
      exact (hn hu).elim

theorem edge_fin_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (parent child:Fin (W*2+1)) :
 (C order).edge parent child=true ↔
 ((parent.val=2*W ∧ child.val<2*W ∧ child.val%2=1) ∨
  (parent.val<2*W ∧ child.val<2*W ∧ parent.val/2=child.val/2 ∧
   parent.val%2=1 ∧ child.val%2=0 ∧
   usedAt (n:=n) (k:=k) order (parent.val/2)=false)) := by
  classical
  rcases parallel_gate_cases W (by omega:0<2) parent with hp|hp
  · rcases hp with ⟨i,p,rfl⟩
    rcases parallel_gate_cases W (by omega:0<2) child with hc|hc
    · rcases hc with ⟨j,q,rfl⟩
      by_cases hij:i=j
      · subst j
        rw [show (C order).edge (embed W i p) (embed W i q)=
          (Padding.block order i).edge p q by
            exact parallelThreshold_edge_embed_same W (by omega) (Padding.block order) W i p q]
        rw [block_edge_iff]
        fin_cases p <;> fin_cases q
        · simp [embed_val] <;> omega
        · simp [embed_val] <;> omega
        · simp only [embed_val, Fin.val_one, Fin.val_zero]
          rw [show (i.val * 2 + 1) / 2 = i.val by omega]
          simp only [usedAt_fin_false_iff]
          constructor
          · rintro ⟨hn,_,_⟩
            right
            exact ⟨by omega, by omega, by omega, by omega, by omega, hn⟩
          · rintro (hr|hl)
            · omega
            · exact ⟨hl.2.2.2.2.2, True.intro, True.intro⟩
        · simp [embed_val] <;> omega
      · rw [show (C order).edge (embed W i p) (embed W j q)=false by
          exact parallelThreshold_edge_embed_cross W (by omega) (Padding.block order) W i j p q hij]
        have hvij : i.val ≠ j.val := fun h => hij (Fin.ext h)
        fin_cases p <;> fin_cases q <;> simp [embed_val] at * <;> omega
    · subst child
      rw [show (C order).edge (embed W i p) (root W 2)=false by
        exact parallelThreshold_edge_embed_root W (by omega) (Padding.block order) W i p]
      fin_cases p <;> simp [embed_val,root_val] <;> omega
  · subst parent
    rcases parallel_gate_cases W (by omega:0<2) child with hc|hc
    · rcases hc with ⟨j,q,rfl⟩
      rw [parallelThreshold_edge_root]
      have hq : q=(0:Fin 2) ∨ q=(1:Fin 2) := by fin_cases q <;> simp
      rcases hq with rfl|rfl
      · constructor
        · rintro ⟨x,hx⟩
          have hv:=congrArg Fin.val hx
          simp [block_output,embed_val] at hv
          omega
        · intro h; simp [embed_val,root_val] at h
      · constructor
        · intro _; simp [embed_val,root_val]; omega
        · intro _; exact ⟨j, by rw [block_output]⟩
    · subst child
      rw [parallelThreshold_edge_root]
      constructor
      · rintro ⟨x,hx⟩
        have hv:=congrArg Fin.val hx
        simp [block_output,embed_val,root_val] at hv
        omega
      · intro h
        simp [root_val] at h


theorem answerAt_edge_iff (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
 (length parent child:Nat) :
 answerAt (C order) (.edge length parent child)=true ↔
 ((parent=2*W ∧ child<2*W ∧ child%2=1) ∨
  (parent<2*W ∧ child<2*W ∧ parent/2=child/2 ∧ parent%2=1 ∧ child%2=0 ∧
   usedAt (n:=n) (k:=k) order (parent/2)=false)) := by
  rw [answerAt]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hc,he⟩
    exact (edge_fin_iff order ⟨parent,hp⟩ ⟨child,hc⟩).1 he
  · intro h
    have hp:parent<W*2+1:=by rcases h with h|h <;> omega
    have hc:child<W*2+1:=by rcases h with h|h <;> omega
    exact ⟨hp,hc,(edge_fin_iff order ⟨parent,hp⟩ ⟨child,hc⟩).2 h⟩

theorem answer_eq_answerAt (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (q:LocalQuery) :
 answer (n:=n) (k:=k) order q = answerAt (C order) q := by
  classical
  apply Bool.eq_iff_iff.mpr
  cases q with
  | gateExists length gate => simp [answer,answerAt,Padding.circuit,Nat.mul_comm]
  | isOutput length gate => simp [answer,answerAt,Padding.circuit,Fin.ext_iff,Nat.mul_comm,inputWidth] <;> omega
  | isInput length gate input =>
      rw [answerAt_isInput_iff]
      simp [answer]
  | isConst length gate value =>
      rw [answerAt_isConst_iff]
      simp [answer]
  | isNeg length gate =>
      rw [answerAt_isNeg_iff]
      simp [answer]
  | isThreshold length gate cutoff =>
      rw [answerAt_isThreshold_iff]
      simp [answer]
  | edge length parent child =>
      rw [answerAt_edge_iff]
      simp [answer]

end
end RV.Extensions.UniformTC0.Routes.Leaves.PaddingTable
