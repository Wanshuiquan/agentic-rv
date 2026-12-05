module

public import Extensions.UniformTC0.Routes.Leaves.ValidatorExplicitSize
public import Extensions.UniformTC0.Routes.Formula.FixedDyadicTable
public import Extensions.UniformTC0.Routes.Formula.FastLocalTable

@[expose] public section

/-!
# Fixed-allocation local descriptors for the normalized validator

The semantic validator has six top-level blocks.  This module allocates the
whole tree with one externally fixed radix and the already proved constant
depth allowance.  Consequently, child addresses are obtained from the radix
and remaining depth alone: answering a local query never computes the size of
the queried subtree.
-/

namespace RV.Extensions.UniformTC0.Routes.Leaves.ValidatorQueryDescriptor

open Structured Layout Model
open RV.Extensions
open RV.Extensions.UniformTC0.Routes.Formula

noncomputable section

set_option maxHeartbeats 800000

variable {σ : Vocabulary} {n : Nat}

/-- The six semantic blocks, in the exact order used by `ValidatorExplicit`. -/
inductive Block where
  | allCells
  | uniqueQuery
  | nonempty
  | rowOwner
  | queryActive
  | timestampsDistinct
deriving DecidableEq

/-- Numeric decoding of the fixed six-way validator root. -/
def blockAt : Fin 6 → Block
  | ⟨0, _⟩ => .allCells
  | ⟨1, _⟩ => .uniqueQuery
  | ⟨2, _⟩ => .nonempty
  | ⟨3, _⟩ => .rowOwner
  | ⟨4, _⟩ => .queryActive
  | ⟨5, _⟩ => .timestampsDistinct

/-- Concrete source tree for one block.  The choice is a finite descriptor;
none of these cases asks for the block's realized size. -/
def blockTree (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    Block → ThresholdCircuit (width σ n k)
  | .allCells => ValidatorExplicit.allCellsCanonical order
  | .uniqueQuery => ValidatorExplicit.uniqueQuery order
  | .nonempty => ValidatorExplicit.nonempty order
  | .rowOwner => ValidatorExplicit.rowOwner order
  | .queryActive => ValidatorExplicit.queryActive order
  | .timestampsDistinct => ValidatorExplicit.timestampsDistinct order

/-- Six-way source written through its finite numeric block descriptor. -/
def source (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    ThresholdCircuit (width σ n k) :=
  ValidatorExplicit.validator order

theorem blockTree_blockAt
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) (i : Fin 6) :
    blockTree (n := n) order k (blockAt i) =
      ![ValidatorExplicit.allCellsCanonical order,
        ValidatorExplicit.uniqueQuery order,
        ValidatorExplicit.nonempty order,
        ValidatorExplicit.rowOwner order,
        ValidatorExplicit.queryActive order,
        ValidatorExplicit.timestampsDistinct order] i := by
  fin_cases i <;> rfl

theorem source_eq_validator
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    source (n := n) order k = ValidatorExplicit.validator order := rfl

/-- Formula-independent source-size allowance at normalized level `k`. -/
def allowance (σ : Vocabulary) (n k : Nat) : Nat :=
  ValidatorExplicit.sizeBudget σ n (capacity k)

/-- Formula-independent polynomial constants selected once for the vocabulary
and number of free variables. They are finite control data, rather than values
computed from the normalized level at query time. -/
structure SizeBounds (σ : Vocabulary) (n : Nat) where
  coefficient : Nat
  exponent : Nat
  bound : ∀ N, ValidatorExplicit.sizeBudget σ n N ≤
    coefficient * (N + 1) ^ exponent

theorem sizeBounds_nonempty (σ : Vocabulary) (n : Nat) :
    Nonempty (SizeBounds σ n) := by
  rcases ValidatorExplicit.sizeBudget_poly σ n with ⟨c, e, h⟩
  exact ⟨⟨c, e, h⟩⟩

noncomputable def sizeBounds (σ : Vocabulary) (n : Nat) : SizeBounds σ n :=
  Classical.choice (sizeBounds_nonempty σ n)

/-- The radix exponent is affine in the normalized level. -/
def radixExponent (σ : Vocabulary) (n k : Nat) : Nat :=
  (Nat.log 2 ((sizeBounds σ n).coefficient + 1) + 1) +
    (sizeBounds σ n).exponent * (k + 1)

/-- A fixed-control power-of-two radix. `PowerAffine` can generate this from a
dyadic layout width without evaluating `sizeBudget` or a runtime logarithm. -/
def radix (σ : Vocabulary) (n k : Nat) : Nat :=
  2 ^ radixExponent σ n k

theorem allowance_succ_le_radix (σ : Vocabulary) (n k : Nat) :
    allowance σ n k + 1 ≤ radix σ n k := by
  let c := (sizeBounds σ n).coefficient
  let e := (sizeBounds σ n).exponent
  let N := capacity k
  have hb : allowance σ n k ≤ c * (N + 1) ^ e :=
    (sizeBounds σ n).bound N
  have hc : c + 1 ≤ 2 ^ (Nat.log 2 (c + 1) + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by omega) (c + 1))
  have hN : N + 1 ≤ 2 ^ (k + 1) := by
    dsimp [N, capacity]
    rw [pow_succ]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have hNe : (N + 1) ^ e ≤ 2 ^ ((k + 1) * e) := by
    have h := Nat.pow_le_pow_left hN e
    simpa [← pow_mul] using h
  calc
    allowance σ n k + 1 ≤ c * (N + 1) ^ e + 1 := Nat.add_le_add_right hb 1
    _ ≤ (c + 1) * (N + 1) ^ e := by
      have hp : 1 ≤ (N + 1) ^ e := Nat.one_le_pow e (N + 1) (by omega)
      nlinarith
    _ ≤ 2 ^ (Nat.log 2 (c + 1) + 1) * 2 ^ ((k + 1) * e) :=
      Nat.mul_le_mul hc hNe
    _ = radix σ n k := by
      simp only [radix, radixExponent, ← pow_add]
      congr 1
      dsimp [c, e]
      ring

@[simp] theorem radix_pos (σ : Vocabulary) (n k : Nat) :
    0 < radix σ n k := by
  simp [radix]

theorem source_size_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (source (n := n) order k).size ≤ allowance σ n k := by
  rw [source_eq_validator]
  exact ValidatorExplicit.size_validator_le order

theorem source_depth_le
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (source (n := n) order k).depth ≤ ValidatorExplicit.depthBound := by
  rw [source_eq_validator]
  exact ValidatorExplicit.depth_validator_le order

/-- The fixed-allocation validator block.  Its gate count is determined by
`radix` and `depthBound`, not by a traversal of the realized source tree. -/
def block (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    Formula.GateBlock (width σ n k)
      (FixedDyadicCompiler.budget (radix σ n k) ValidatorExplicit.depthBound) :=
  FixedDyadicCompiler.compileAt (radix σ n k) (allowance σ n k)
    (allowance_succ_le_radix σ n k) ValidatorExplicit.depthBound
    (source (n := n) order k) (source_size_le order k) (source_depth_le order k)

/-- The actual indexed validator circuit with the fixed allocation. -/
abbrev circuit (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    IndexedCircuit (width σ n k) := (block (n := n) order k).toCircuit

/-- Natural output-gate descriptor. -/
def outputAddress (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) : Nat :=
  FixedDyadicCompiler.localOutput (radix σ n k) ValidatorExplicit.depthBound
    (source (n := n) order k)

/-- Total natural-address gate-kind descriptor. -/
def kindTable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k gate : Nat) :
    GateKind (width σ n k) :=
  FixedDyadicCompiler.localKind (radix σ n k) (radix_pos σ n k)
    ValidatorExplicit.depthBound (source (n := n) order k) gate

/-- Total natural-address edge descriptor. -/
def edgeTable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (k parent child : Nat) : Bool :=
  FixedDyadicCompiler.localEdge (radix σ n k) (radix_pos σ n k)
    ValidatorExplicit.depthBound (source (n := n) order k) parent child

/-- Single-branch edge routing. At every fixed-depth threshold node, quotient
and remainder select the only candidate child block; no child search or source
subtree-size computation occurs. -/
def fastEdgeTable (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel)
    (k parent child : Nat) : Bool :=
  FixedDyadicCompiler.fastLocalEdge (radix σ n k) (radix_pos σ n k)
    ValidatorExplicit.depthBound (source (n := n) order k) parent child

theorem fastEdgeTable_eq_edgeTable
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k parent child : Nat) :
    fastEdgeTable (n := n) order k parent child =
      edgeTable (n := n) order k parent child := by
  unfold fastEdgeTable edgeTable
  exact FixedDyadicCompiler.fastLocalEdge_eq
    (radix σ n k) (allowance σ n k) (allowance_succ_le_radix σ n k)
    ValidatorExplicit.depthBound (source (n := n) order k)
    (source_size_le order k) (source_depth_le order k) parent child

@[simp] theorem circuit_gateCount
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (circuit (n := n) order k).gateCount =
      (radix σ n k) ^ (ValidatorExplicit.depthBound + 1) := by
  simp [circuit, block, FixedDyadicCompiler.budget]

theorem circuit_output_val
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (circuit (n := n) order k).output.val = outputAddress (n := n) order k := by
  unfold circuit block outputAddress
  exact FixedDyadicCompiler.compileAt_output_val _ _ _ _ _ _ _

theorem circuit_kind
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (gate : Fin (circuit (n := n) order k).gateCount) :
    (circuit (n := n) order k).kind gate = kindTable (n := n) order k gate.val := by
  unfold circuit block kindTable
  exact FixedDyadicCompiler.compileAt_kind _ _ _ _ _ _ _ gate

theorem circuit_edge
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (parent child : Fin (circuit (n := n) order k).gateCount) :
    (circuit (n := n) order k).edge parent child =
      edgeTable (n := n) order k parent.val child.val := by
  unfold circuit block edgeTable
  exact FixedDyadicCompiler.compileAt_edge _ _ _ _ _ _ _ parent child

@[simp] theorem circuit_wellFormed
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (circuit (n := n) order k).WellFormed := by
  unfold circuit block
  exact FixedDyadicCompiler.compileAt_wellFormed _ _ _ _ _ _ _

theorem circuit_depthAtMost
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat) :
    (circuit (n := n) order k).DepthAtMost ValidatorExplicit.depthBound := by
  unfold circuit block
  exact FixedDyadicCompiler.compileAt_depthAtMost _ _ _ _ _ _ _

@[simp] theorem circuit_accepts_iff
    (order : Fin (Fintype.card σ.Rel) ≃ σ.Rel) (k : Nat)
    (input : Fin (width σ n k) → Bool) :
    (circuit (n := n) order k).Accepts input ↔ NRA.WellFormed (project order input) := by
  rw [circuit, block, FixedDyadicCompiler.accepts_compileAt]
  rw [source_eq_validator, ValidatorExplicit.eval_validator]

end
end RV.Extensions.UniformTC0.Routes.Leaves.ValidatorQueryDescriptor
