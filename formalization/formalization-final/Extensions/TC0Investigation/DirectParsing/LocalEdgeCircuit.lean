module

public import Extensions.TC0Investigation.DirectParsing.LocalFields
public import Extensions.Route3.Circuits

@[expose] public section

/-!
# Constant-depth checking of one candidate natural field

For fixed input length `N`, start `p`, and payload length `k`, the circuit below
checks in parallel that positions `p .. p+k-1` are the unary run of ones, that
`p+k` is the zero delimiter, that the whole `2*k+1` block is in bounds, and
that a nonempty little-endian payload has final bit one. Thus it checks the
canonical *shape* of one `encodeNat` field. The circuit does not follow the end
of this field to locate a later field.
-/

namespace RV.Extensions.TC0Investigation.DirectParsing

open RV.Extensions
open RV.Extensions.ThresholdCircuit

/-- Read an input position, returning false for an out-of-bounds index. -/
def bitAt {N : Nat} (x : Fin N → Bool) (i : Nat) : Bool :=
  if hi : i < N then x ⟨i, hi⟩ else false

/-- One input gate at a statically selected position, with an out-of-bounds
false gate making the constructor total. -/
def inputAt (N i : Nat) : ThresholdCircuit N :=
  if hi : i < N then .input ⟨i, hi⟩ else .const false

@[simp] theorem eval_inputAt {N i : Nat} (x : Fin N → Bool) :
    (inputAt N i).eval x = bitAt x i := by
  simp only [inputAt, bitAt]
  split <;> rfl

/-- All `k` unary-prefix positions are one, in one unbounded-fan-in gate. -/
def unaryHeaderCircuit (N p k : Nat) : ThresholdCircuit N :=
  andMany (fun j : Fin k => inputAt N (p + j))

@[simp] theorem eval_unaryHeaderCircuit {N p k : Nat} (x : Fin N → Bool) :
    (unaryHeaderCircuit N p k).eval x = true ↔
      ∀ j : Fin k, bitAt x (p + j) = true := by
  simp [unaryHeaderCircuit]

/-- The exact local canonical-shape predicate checked by `natFieldCircuit`. -/
def CanonicalNatShape {N : Nat} (x : Fin N → Bool) (p k : Nat) : Prop :=
  p + (2 * k + 1) ≤ N ∧
    (∀ j : Fin k, bitAt x (p + j) = true) ∧
    bitAt x (p + k) = false ∧
    (k = 0 ∨ bitAt x (p + 2 * k) = true)

/-- A depth-four threshold formula for one candidate canonical natural field.
The parameters `p` and `k` are circuit-construction indices, not oracle data. -/
def natFieldCircuit (N p k : Nat) : ThresholdCircuit N :=
  and2 (.const (decide (p + (2 * k + 1) ≤ N))) <|
    and2 (unaryHeaderCircuit N p k) <|
      and2 (.neg (inputAt N (p + k))) <|
        if k = 0 then .const true else inputAt N (p + 2 * k)

@[simp] theorem eval_natFieldCircuit {N p k : Nat} (x : Fin N → Bool) :
    (natFieldCircuit N p k).eval x = true ↔ CanonicalNatShape x p k := by
  simp only [natFieldCircuit, eval_and2, ThresholdCircuit.eval, decide_eq_true_eq,
    eval_unaryHeaderCircuit, eval_inputAt]
  by_cases hk : k = 0
  · simp [hk, CanonicalNatShape, ThresholdCircuit.eval]
  · simp [hk, CanonicalNatShape]

@[simp] theorem size_inputAt (N i : Nat) : (inputAt N i).size = 1 := by
  unfold inputAt
  split <;> rfl

@[simp] theorem depth_inputAt (N i : Nat) : (inputAt N i).depth = 0 := by
  unfold inputAt
  split <;> rfl

@[simp] theorem size_unaryHeaderCircuit (N p k : Nat) :
    (unaryHeaderCircuit N p k).size = k + 1 := by
  simp [unaryHeaderCircuit, Nat.add_comm]

@[simp] theorem depth_unaryHeaderCircuit (N p k : Nat) :
    (unaryHeaderCircuit N p k).depth = 1 := by
  simp [unaryHeaderCircuit]

/-- The local checker has constant depth, independently of the field length. -/
theorem depth_natFieldCircuit_le (N p k : Nat) :
    (natFieldCircuit N p k).depth ≤ 4 := by
  let canonical : ThresholdCircuit N :=
    if k = 0 then .const true else inputAt N (p + 2 * k)
  have hcanonical : canonical.depth = 0 := by
    unfold canonical
    split
    · rfl
    · exact depth_inputAt _ _
  have hdelimiter : (ThresholdCircuit.neg (inputAt N (p + k))).depth = 1 := by
    simp [ThresholdCircuit.depth]
  have hinner := depth_and2_le
    (ThresholdCircuit.neg (inputAt N (p + k))) canonical
  have hinner' :
      (and2 (ThresholdCircuit.neg (inputAt N (p + k))) canonical).depth ≤ 2 := by
    rw [hcanonical] at hinner
    rw [hdelimiter] at hinner
    omega
  have hmiddle := depth_and2_le (unaryHeaderCircuit N p k)
    (and2 (ThresholdCircuit.neg (inputAt N (p + k))) canonical)
  have hmiddle' :
      (and2 (unaryHeaderCircuit N p k)
        (and2 (ThresholdCircuit.neg (inputAt N (p + k))) canonical)).depth ≤ 3 := by
    apply hmiddle.trans
    simp only [depth_unaryHeaderCircuit]
    omega
  have houter := depth_and2_le
    (ThresholdCircuit.const (decide (p + (2 * k + 1) ≤ N)))
    (and2 (unaryHeaderCircuit N p k)
      (and2 (ThresholdCircuit.neg (inputAt N (p + k))) canonical))
  change (and2 (ThresholdCircuit.const (decide (p + (2 * k + 1) ≤ N)))
    (and2 (unaryHeaderCircuit N p k)
      (and2 (ThresholdCircuit.neg (inputAt N (p + k))) canonical))).depth ≤ 4
  apply houter.trans
  simp only [ThresholdCircuit.depth]
  omega

/-- Formula size is linear in the unary-prefix length. -/
theorem size_natFieldCircuit_le (N p k : Nat) :
    (natFieldCircuit N p k).size ≤ k + 8 := by
  by_cases hk : k = 0
  · simp [natFieldCircuit, hk, ThresholdCircuit.size]
  · simp [natFieldCircuit, hk, ThresholdCircuit.size]
    omega

/-- For candidate fields whose payload length is at most the input length, the
local checker has linear, hence polynomial, size in `N`. -/
theorem size_natFieldCircuit_le_input (N p k : Nat) (hk : k ≤ N) :
    (natFieldCircuit N p k).size ≤ N + 8 :=
  (size_natFieldCircuit_le N p k).trans (Nat.add_le_add_right hk 8)

/-- A local edge records both endpoints; its length determines the unique
payload length. -/
def CanonicalNatEdge {N : Nat} (x : Fin N → Bool) (p q : Nat) : Prop :=
  ∃ k, q = p + (2 * k + 1) ∧ CanonicalNatShape x p k

/-- One constant-depth output bit of the local boundary-edge relation. -/
noncomputable def natEdgeCircuit (N p q : Nat) : ThresholdCircuit N := by
  classical
  exact if h : ∃ k, q = p + (2 * k + 1) then
    natFieldCircuit N p (Classical.choose h)
  else .const false

@[simp] theorem eval_natEdgeCircuit {N p q : Nat} (x : Fin N → Bool) :
    (natEdgeCircuit N p q).eval x = true ↔ CanonicalNatEdge x p q := by
  classical
  unfold natEdgeCircuit
  split
  · rename_i h
    let k := Classical.choose h
    have hk : q = p + (2 * k + 1) := Classical.choose_spec h
    simp only [eval_natFieldCircuit, CanonicalNatEdge]
    constructor
    · intro hshape
      exact ⟨k, hk, hshape⟩
    · rintro ⟨l, hl, hshape⟩
      have hkl : k = l := by omega
      subst l
      exact hshape
  · rename_i h
    simp only [ThresholdCircuit.eval, Bool.false_eq_true, false_iff]
    intro hedge
    rcases hedge with ⟨k, hk, _⟩
    exact h ⟨k, hk⟩

/-- Every local-edge output has depth at most four. -/
theorem depth_natEdgeCircuit_le (N p q : Nat) :
    (natEdgeCircuit N p q).depth ≤ 4 := by
  classical
  unfold natEdgeCircuit
  split
  · apply depth_natFieldCircuit_le
  · simp [ThresholdCircuit.depth]

/-- For endpoint candidates in `0..N`, every local-edge output has linear
formula size. -/
theorem size_natEdgeCircuit_le_input (N p q : Nat) (hq : q ≤ N) :
    (natEdgeCircuit N p q).size ≤ N + 8 := by
  classical
  unfold natEdgeCircuit
  split
  · rename_i h
    have hk : Classical.choose h ≤ N := by
      have := Classical.choose_spec h
      omega
    exact size_natFieldCircuit_le_input _ _ _ hk
  · simp [ThresholdCircuit.size]

/-- The `N+1` by `N+1` family exposes every candidate local edge in parallel. -/
noncomputable def natEdgeMatrix (N : Nat) :
    Fin (N + 1) → Fin (N + 1) → ThresholdCircuit N :=
  fun p q => natEdgeCircuit N p q

/-- Counting the output formulas separately, the complete local edge matrix
has polynomial total size. -/
theorem natEdgeMatrix_totalSize_le (N : Nat) :
    (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (natEdgeMatrix N p q).size) ≤
      (N + 1) ^ 2 * (N + 8) := by
  calc
    (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (natEdgeMatrix N p q).size) ≤
        ∑ _p : Fin (N + 1), ∑ _q : Fin (N + 1), (N + 8) := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      exact size_natEdgeCircuit_le_input N p q (by omega)
    _ = (N + 1) ^ 2 * (N + 8) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp [pow_two, Nat.mul_assoc]

end RV.Extensions.TC0Investigation.DirectParsing
