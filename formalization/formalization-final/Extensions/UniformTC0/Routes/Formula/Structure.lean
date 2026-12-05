module

public import Extensions.UniformTC0.Routes.Formula.Semantics

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit

noncomputable section

namespace GateBlock

variable {n g : Nat}

/-- Equal-width parallel composition preserves the local well-formedness
conditions; the only new obligation is that the appended root's cutoff fits
its actual gate count. -/
theorem parallelThreshold_wellFormed (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    (hB : ∀ i, (B i).toCircuit.WellFormed)
    (hcut : cutoff ≤ m * g + 2) :
    (parallelThreshold m hg B cutoff).toCircuit.WellFormed := by
  unfold IndexedCircuit.WellFormed
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gate index hkind child
    rcases parallel_gate_cases m hg gate with ⟨i, q, rfl⟩ | rfl
    · have hlocal : (B i).kind q = .input index := by
        simpa only [parallelThreshold_kind_embed] using hkind
      rcases parallel_gate_cases m hg child with ⟨j, r, rfl⟩ | rfl
      · by_cases hij : i = j
        · subst j
          change (parallelThreshold m hg B cutoff).edge (embed m i q) (embed m i r) = false
          rw [parallelThreshold_edge_embed_same]
          exact (hB i).1 q index hlocal r
        · exact parallelThreshold_edge_embed_cross m hg B cutoff i j q r hij
      · exact parallelThreshold_edge_embed_root m hg B cutoff i q
    · simp only [parallelThreshold_kind_root] at hkind
      cases hkind
  · intro gate value hkind child
    rcases parallel_gate_cases m hg gate with ⟨i, q, rfl⟩ | rfl
    · have hlocal : (B i).kind q = .const value := by
        simpa only [parallelThreshold_kind_embed] using hkind
      rcases parallel_gate_cases m hg child with ⟨j, r, rfl⟩ | rfl
      · by_cases hij : i = j
        · subst j
          change (parallelThreshold m hg B cutoff).edge (embed m i q) (embed m i r) = false
          rw [parallelThreshold_edge_embed_same]
          exact (hB i).2.1 q value hlocal r
        · exact parallelThreshold_edge_embed_cross m hg B cutoff i j q r hij
      · exact parallelThreshold_edge_embed_root m hg B cutoff i q
    · simp only [parallelThreshold_kind_root] at hkind
      cases hkind
  · intro gate hkind
    rcases parallel_gate_cases m hg gate with ⟨i, q, rfl⟩ | rfl
    · have hlocal : (B i).kind q = .neg := by
        simpa only [parallelThreshold_kind_embed] using hkind
      obtain ⟨r, hr, hunique⟩ := (hB i).2.2.1 q hlocal
      refine ⟨embed m i r, parallelThreshold_edge_embed_same m hg B cutoff i q r |>.trans hr, ?_⟩
      intro child hchild
      rcases parallel_gate_cases m hg child with ⟨j, s, rfl⟩ | rfl
      · by_cases hij : i = j
        · subst j
          apply congrArg (embed m i)
          apply hunique
          simpa only [parallelThreshold_edge_embed_same] using hchild
        · have hz := parallelThreshold_edge_embed_cross m hg B cutoff i j q s hij
          change (parallelThreshold m hg B cutoff).edge (embed m i q) (embed m j s) = true at hchild
          rw [hz] at hchild
          contradiction
      · change (parallelThreshold m hg B cutoff).edge (embed m i q) (root m g) = true at hchild
        rw [parallelThreshold_edge_embed_root] at hchild
        contradiction
    · simp only [parallelThreshold_kind_root] at hkind
      cases hkind
  · intro gate k hkind
    rcases parallel_gate_cases m hg gate with ⟨i, q, rfl⟩ | rfl
    · have hlocal : (B i).kind q = .threshold k := by
        simpa only [parallelThreshold_kind_embed] using hkind
      have hk : k ≤ g + 1 := (hB i).2.2.2 q k hlocal
      have him : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun hm => by simpa [hm] using i.isLt)
      have hgmg : g ≤ m * g := by nlinarith
      change k ≤ m * g + 2
      omega
    · have hkc : cutoff = k := by
        simpa only [parallelThreshold_kind_root, GateKind.threshold.injEq] using hkind
      have hk : k = cutoff := hkc.symm
      subst k
      exact hcut

end GateBlock

end
end RV.Extensions.UniformTC0.Routes.Formula
