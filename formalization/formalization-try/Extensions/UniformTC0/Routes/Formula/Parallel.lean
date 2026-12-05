module

public import Extensions.UniformTC0.Model.Evaluation
public import Extensions.UniformTC0.Model.Unroll

@[expose] public section

/-!
# Equal-width parallel gate blocks

Active-domain expansion produces many copies of the same fixed formula shape.
This file gives those copies explicit arithmetic addresses: block `i`, local
gate `q` is numbered `i * g + q`, and one threshold root follows all blocks.
No finite-type enumeration is used for gate addresses.
-/

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit

noncomputable section

/-- An indexed circuit block whose gate count is a definitional parameter. -/
structure GateBlock (n g : Nat) where
  kind : Fin g → GateKind n
  edge : Fin g → Fin g → Bool
  output : Fin g
  edge_lt : ∀ {parent child}, edge parent child = true → child.val < parent.val

namespace GateBlock

variable {n g : Nat}

/-- Forget the definitional gate-count index. -/
abbrev toCircuit (B : GateBlock n g) : IndexedCircuit n where
  gateCount := g
  kind := B.kind
  edge := B.edge
  output := B.output
  edge_lt := B.edge_lt

@[simp] theorem toCircuit_gateCount (B : GateBlock n g) : B.toCircuit.gateCount = g := rfl
@[simp] theorem toCircuit_kind (B : GateBlock n g) (q : Fin g) :
    B.toCircuit.kind q = B.kind q := rfl
@[simp] theorem toCircuit_edge (B : GateBlock n g) (p q : Fin g) :
    B.toCircuit.edge p q = B.edge p q := rfl
@[simp] theorem toCircuit_output (B : GateBlock n g) : B.toCircuit.output = B.output := rfl

/-- Arithmetic embedding of a local gate into a flat equal-width block array. -/
def embed (m : Nat) (i : Fin m) (q : Fin g) : Fin (m * g + 1) :=
  ⟨i.val * g + q.val, by
    have hi := i.isLt
    have hq := q.isLt
    nlinarith⟩

/-- The single root after all `m` blocks. -/
def root (m g : Nat) : Fin (m * g + 1) := ⟨m * g, by omega⟩

@[simp] theorem embed_val (m : Nat) (i : Fin m) (q : Fin g) :
    (embed (g := g) m i q).val = i.val * g + q.val := rfl

@[simp] theorem root_val (m g : Nat) : (root m g).val = m * g := rfl

theorem embed_injective (m : Nat) (hg : 0 < g) :
    Function.Injective (fun iq : Fin m × Fin g => embed (g := g) m iq.1 iq.2) := by
  intro ⟨i, q⟩ ⟨j, r⟩ h
  have hv : i.val * g + q.val = j.val * g + r.val := by
    simpa [embed] using congrArg (fun z => z.val) h
  have hd := congrArg (fun x => x / g) hv
  have hij : i = j := by
    apply Fin.ext
    simpa [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt q.isLt,
      Nat.div_eq_of_lt r.isLt] using hd
  subst j
  have hqr : q = r := by
    apply Fin.ext
    omega
  subst r
  rfl

/-- `q / g` is a valid block number for every non-root flat address. -/
def blockIndex (m : Nat) (hg : 0 < g) (q : Nat) (hq : q < m * g) : Fin m :=
  ⟨q / g, (Nat.div_lt_iff_lt_mul hg).2 (by simpa [Nat.mul_comm] using hq)⟩

/-- `q % g` is the local address within its block. -/
def localIndex (hg : 0 < g) (q : Nat) : Fin g :=
  ⟨q % g, Nat.mod_lt _ hg⟩

@[simp] theorem blockIndex_embed (m : Nat) (hg : 0 < g)
    (i : Fin m) (q : Fin g) :
    blockIndex m hg (embed (g := g) m i q).val (by
      simp only [embed_val]
      have hi := i.isLt
      have hq := q.isLt
      nlinarith) = i := by
  apply Fin.ext
  simp [blockIndex, embed, Nat.mul_comm, Nat.mul_add_div hg,
    Nat.div_eq_of_lt q.isLt]

@[simp] theorem localIndex_embed (m : Nat) (hg : 0 < g)
    (i : Fin m) (q : Fin g) :
    localIndex hg (embed (g := g) m i q).val = q := by
  apply Fin.ext
  simp [localIndex, embed, Nat.add_mod, Nat.mod_eq_of_lt q.isLt]

/-- Put `m` equal-width blocks in parallel and connect one threshold root to
all block outputs. `cutoff = 1` is existential; `cutoff = m` is universal. -/
def parallelThreshold (m : Nat) (hg : 0 < g) (B : Fin m → GateBlock n g)
    (cutoff : Nat) : GateBlock n (m * g + 1) where
  kind q :=
    if hq : q.val < m * g then
      (B (blockIndex m hg q.val hq)).kind (localIndex hg q.val)
    else .threshold cutoff
  edge parent child :=
    if hp : parent.val < m * g then
      if hc : child.val < m * g then
        let pi := blockIndex m hg parent.val hp
        let ci := blockIndex m hg child.val hc
        if hsame : pi = ci then
          (B pi).edge (localIndex hg parent.val) (localIndex hg child.val)
        else false
      else false
    else decide (∃ i : Fin m, child = embed m i (B i).output)
  output := root m g
  edge_lt := by
    intro parent child hedge
    simp only at hedge
    split at hedge
    next hp =>
      split at hedge
      next hc =>
        split at hedge
        next hsame =>
          have hlocal := (B (blockIndex m hg parent.val hp)).edge_lt hedge
          have hpdecomp := Nat.div_add_mod parent.val g
          have hcdecomp := Nat.div_add_mod child.val g
          have hblocks := congrArg Fin.val hsame
          simp only [blockIndex] at hblocks
          simp only [localIndex] at hlocal
          calc
            child.val = g * (child.val / g) + child.val % g := hcdecomp.symm
            _ = g * (parent.val / g) + child.val % g := by rw [hblocks]
            _ < g * (parent.val / g) + parent.val % g :=
              Nat.add_lt_add_left hlocal _
            _ = parent.val := hpdecomp
        next => simp at hedge
      next => simp at hedge
    next hp =>
      simp only [decide_eq_true_eq] at hedge
      rcases hedge with ⟨i, rfl⟩
      simp only [embed_val]
      have hi := i.isLt
      have ho := (B i).output.isLt
      have hparent : parent.val = m * g := by omega
      have hblock : (i.val + 1) * g ≤ m * g :=
        Nat.mul_le_mul_right g (Nat.succ_le_iff.mpr hi)
      rw [hparent]
      apply lt_of_lt_of_le _ hblock
      rw [Nat.succ_mul]
      omega

@[simp] theorem parallelThreshold_gateCount (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat) :
    (parallelThreshold m hg B cutoff).toCircuit.gateCount = m * g + 1 := rfl

@[simp] theorem parallelThreshold_output (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat) :
    (parallelThreshold m hg B cutoff).output = root m g := rfl

@[simp] theorem parallelThreshold_kind_embed (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat) (i : Fin m) (q : Fin g) :
    (parallelThreshold m hg B cutoff).kind (embed m i q) = (B i).kind q := by
  have hblock : (i.val + 1) * g ≤ m * g :=
    Nat.mul_le_mul_right g (Nat.succ_le_iff.mpr i.isLt)
  have hlocal : i.val * g + q.val < (i.val + 1) * g := by
    rw [Nat.succ_mul]
    omega
  have hflat : i.val * g + q.val < m * g := hlocal.trans_le hblock
  have hflat' : (embed (g := g) m i q).val < m * g := hflat
  rw [show (parallelThreshold m hg B cutoff).kind (embed m i q) =
      (if hq : (embed (g := g) m i q).val < m * g then
        (B (blockIndex m hg (embed m i q).val hq)).kind
          (localIndex hg (embed m i q).val)
       else .threshold cutoff) by rfl]
  rw [dif_pos hflat']
  rw [blockIndex_embed, localIndex_embed]

/-- Every flat address is either a unique block-local gate or the root. -/
theorem parallel_gate_cases (m : Nat) (hg : 0 < g)
    (q : Fin (m * g + 1)) :
    (∃ i : Fin m, ∃ r : Fin g, q = embed m i r) ∨ q = root m g := by
  by_cases hq : q.val < m * g
  · left
    let i := blockIndex m hg q.val hq
    let r := localIndex hg q.val
    refine ⟨i, r, Fin.ext ?_⟩
    simp only [embed_val, i, r, blockIndex, localIndex]
    have hdecomp := Nat.div_add_mod q.val g
    simpa [Nat.mul_comm] using hdecomp.symm
  · right
    apply Fin.ext
    simp only [root_val]
    omega

@[simp] theorem parallelThreshold_edge_embed_same (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (i : Fin m) (p q : Fin g) :
    (parallelThreshold m hg B cutoff).edge (embed m i p) (embed m i q) =
      (B i).edge p q := by
  have hblock : (i.val + 1) * g ≤ m * g :=
    Nat.mul_le_mul_right g (Nat.succ_le_iff.mpr i.isLt)
  have hp0 : i.val * g + p.val < (i.val + 1) * g := by
    rw [Nat.succ_mul]
    omega
  have hq0 : i.val * g + q.val < (i.val + 1) * g := by
    rw [Nat.succ_mul]
    omega
  have hp : (embed (g := g) m i p).val < m * g := hp0.trans_le hblock
  have hq : (embed (g := g) m i q).val < m * g := hq0.trans_le hblock
  simp only [parallelThreshold, hp, hq, dite_true]
  rw [blockIndex_embed, blockIndex_embed, dif_pos rfl,
    localIndex_embed, localIndex_embed]

@[simp] theorem parallelThreshold_edge_embed_cross (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (i j : Fin m) (p q : Fin g) (hij : i ≠ j) :
    (parallelThreshold m hg B cutoff).edge (embed m i p) (embed m j q) = false := by
  have hiblock : (i.val + 1) * g ≤ m * g :=
    Nat.mul_le_mul_right g (Nat.succ_le_iff.mpr i.isLt)
  have hjblock : (j.val + 1) * g ≤ m * g :=
    Nat.mul_le_mul_right g (Nat.succ_le_iff.mpr j.isLt)
  have hp0 : i.val * g + p.val < (i.val + 1) * g := by
    rw [Nat.succ_mul]
    omega
  have hq0 : j.val * g + q.val < (j.val + 1) * g := by
    rw [Nat.succ_mul]
    omega
  have hp : (embed (g := g) m i p).val < m * g := hp0.trans_le hiblock
  have hq : (embed (g := g) m j q).val < m * g := hq0.trans_le hjblock
  simp only [parallelThreshold, hp, hq, dite_true]
  rw [blockIndex_embed, blockIndex_embed, dif_neg hij]

@[simp] theorem parallelThreshold_edge_embed_root (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (i : Fin m) (p : Fin g) :
    (parallelThreshold m hg B cutoff).edge (embed m i p) (root m g) = false := by
  have hblock : (i.val + 1) * g ≤ m * g :=
    Nat.mul_le_mul_right g (Nat.succ_le_iff.mpr i.isLt)
  have hp0 : i.val * g + p.val < (i.val + 1) * g := by
    rw [Nat.succ_mul]
    omega
  have hp : (embed (g := g) m i p).val < m * g := hp0.trans_le hblock
  have hr : ¬ (root m g).val < m * g := by simp [root]
  simp only [parallelThreshold, hp, dite_true]
  rw [dif_neg hr]

@[simp] theorem parallelThreshold_kind_root (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat) :
    (parallelThreshold m hg B cutoff).kind (root m g) = .threshold cutoff := by
  simp [parallelThreshold, root]

@[simp] theorem parallelThreshold_edge_root (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat) (q : Fin (m * g + 1)) :
    (parallelThreshold m hg B cutoff).edge (root m g) q = true ↔
      ∃ i : Fin m, q = embed m i (B i).output := by
  simp [parallelThreshold, root]

end GateBlock

end
end RV.Extensions.UniformTC0.Routes.Formula
