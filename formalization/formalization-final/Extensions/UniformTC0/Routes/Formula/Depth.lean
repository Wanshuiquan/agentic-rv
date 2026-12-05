module

public import Extensions.UniformTC0.Routes.Formula.Structure
public import Extensions.UniformTC0.Routes.Composition.Depth

@[expose] public section

namespace RV.Extensions.UniformTC0.Routes.Formula

open Model Model.IndexedCircuit

noncomputable section

namespace GateBlock

variable {n g : Nat}

/-- Any initial segment of an edge path is again an edge path. -/
theorem edgePath_prefix {C : IndexedCircuit n} {length k : Nat}
    {parent child : Fin C.gateCount} (path : C.EdgePath length parent child)
    (hk : k ≤ length) : ∃ middle, C.EdgePath k parent middle := by
  induction path generalizing k with
  | nil gate =>
      have : k = 0 := by omega
      subst k
      exact ⟨gate, .nil gate⟩
  | @cons length parent middle child hedge rest ih =>
      cases k with
      | zero => exact ⟨parent, .nil parent⟩
      | succ k =>
          obtain ⟨endpoint, hp⟩ := ih (k := k) (by omega)
          exact ⟨endpoint, .cons hedge hp⟩

/-- A path starting in a local block never leaves it, and projects to a path
of exactly the same length in that source block. -/
theorem project_local_path_aux (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    {length : Nat} {parent endpoint : Fin (m * g + 1)}
    (i : Fin m) (p : Fin g) (hparent : parent = embed m i p)
    (path : (parallelThreshold m hg B cutoff).toCircuit.EdgePath
      length parent endpoint) :
    ∃ q : Fin g, endpoint = embed m i q ∧
      (B i).toCircuit.EdgePath length p q := by
  subst parent
  induction length generalizing p endpoint with
  | zero =>
      have heq := RV.Extensions.UniformTC0.Routes.Composition.edgePath_zero_eq _ path
      exact ⟨p, heq.symm, IndexedCircuit.EdgePath.nil (C := (B i).toCircuit) p⟩
  | succ length ih =>
      obtain ⟨middle, hedge, rest⟩ :=
        RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
      rcases parallel_gate_cases m hg middle with ⟨j, r, rfl⟩ | rfl
      · by_cases hij : i = j
        · subst j
          have hlocal : (B i).edge p r = true := by
            change (parallelThreshold m hg B cutoff).edge
              (embed m i p) (embed m i r) = true at hedge
            simpa only [parallelThreshold_edge_embed_same] using hedge
          obtain ⟨q, hq, hpath⟩ := ih r rest
          exact ⟨q, hq, .cons hlocal hpath⟩
        · have hz := parallelThreshold_edge_embed_cross m hg B cutoff i j p r hij
          change (parallelThreshold m hg B cutoff).edge
            (embed m i p) (embed m j r) = true at hedge
          rw [hz] at hedge
          contradiction
      · change (parallelThreshold m hg B cutoff).edge
          (embed m i p) (root m g) = true at hedge
        rw [parallelThreshold_edge_embed_root] at hedge
        contradiction

theorem project_local_path (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff : Nat)
    {length : Nat} (i : Fin m) (p : Fin g)
    {endpoint : Fin (m * g + 1)}
    (path : (parallelThreshold m hg B cutoff).toCircuit.EdgePath
      length (embed m i p) endpoint) :
    ∃ q : Fin g, endpoint = embed m i q ∧
      (B i).toCircuit.EdgePath length p q :=
  project_local_path_aux m hg B cutoff i p rfl path

/-- Adding one threshold root to parallel depth-`d` blocks adds at most one
edge to every path, independent of the number of copies. -/
theorem parallelThreshold_depthAtMost (m : Nat) (hg : 0 < g)
    (B : Fin m → GateBlock n g) (cutoff d : Nat)
    (hB : ∀ i, (B i).toCircuit.DepthAtMost d) :
    (parallelThreshold m hg B cutoff).toCircuit.DepthAtMost (d + 1) := by
  intro parent endpoint path
  rcases parallel_gate_cases m hg parent with ⟨i, p, rfl⟩ | rfl
  · obtain ⟨middle, pref⟩ := edgePath_prefix path
      (show d + 1 ≤ (d + 1) + 1 by omega)
    obtain ⟨q, _, localPath⟩ := project_local_path m hg B cutoff i p pref
    exact hB i p q localPath
  · obtain ⟨middle, hedge, rest⟩ :=
      RV.Extensions.UniformTC0.Routes.Composition.edgePath_succ_inv _ path
    simp only [parallelThreshold_edge_root] at hedge
    obtain ⟨i, hi⟩ := hedge
    subst middle
    obtain ⟨q, _, localPath⟩ :=
      project_local_path m hg B cutoff i (B i).output rest
    exact hB i (B i).output q localPath

end GateBlock

end
end RV.Extensions.UniformTC0.Routes.Formula
