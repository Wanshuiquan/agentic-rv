module

public import Extensions.UniformTC0.Routes.Machines.LowTransducerRun
public import Extensions.UniformTC0.Model.QuerySize
public import Extensions.TC0Investigation.BoundaryVerification.Sequential.CanonicalBits

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.LowTransducer

lemma bit_mod_pow_succ (b : Bool) (n k : Nat) :
    Nat.bit b n % 2^(k+1) = Nat.bit b (n % 2^k) := by
  rw [show 2^(k+1) = 2 * 2^k by ring]
  cases b <;> simp [Nat.bit]
  · rw [Nat.mul_mod_mul_left]
  · rw [Nat.add_mod, Nat.mul_mod_mul_left]
    have hlt : n % 2^k < 2^k := Nat.mod_lt _ (pow_pos (by omega) _)
    have hone : 1 < 2 * 2^k := by
      have := pow_pos (by omega : 0 < (2:Nat)) k
      omega
    have hsum : 2 * (n % 2^k) + 1 < 2 * 2^k := by omega
    rw [Nat.mod_eq_of_lt hone, Nat.mod_eq_of_lt hsum]

lemma encodeNat_eq_bits (n : Nat) : Computability.encodeNat n = n.bits := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    cases n with
    | zero => cases b <;> rfl
    | succ n =>
      rw [DyadicSliceDropTransducer.encodeNat_bit b (n+1) (by omega),
        Nat.bits_append_bit (n+1) b (by omega), ih]

lemma normalize_encodeNat (n : Nat) :
    normalize (Computability.encodeNat n) = Computability.encodeNat n := by
  rw [encodeNat_eq_bits]
  rcases RV.Extensions.TC0Investigation.BoundaryVerification.Sequential.canonicalPayload_bits n
      with h | ⟨pre, h⟩
  · simp [h, normalize]
  · simp [h, normalize, List.reverse_append]

lemma normalize_cons_normalize (b : Bool) (xs : List Bool) :
    normalize (b :: xs) = normalize (b :: normalize xs) := by
  change List.rdropWhile (fun b : Bool => !b) (b :: xs) =
    List.rdropWhile (fun b : Bool => !b)
      (b :: List.rdropWhile (fun b : Bool => !b) xs)
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    cases x
    · change List.rdropWhile (fun b : Bool => !b) ((b :: xs) ++ [false]) =
        List.rdropWhile (fun b : Bool => !b)
          (b :: List.rdropWhile (fun b : Bool => !b) (xs ++ [false]))
      rw [List.rdropWhile_concat, List.rdropWhile_concat]
      exact ih
    · change List.rdropWhile (fun b : Bool => !b) ((b :: xs) ++ [true]) =
        List.rdropWhile (fun b : Bool => !b)
          (b :: List.rdropWhile (fun b : Bool => !b) (xs ++ [true]))
      rw [List.rdropWhile_concat, List.rdropWhile_concat]
      change (b :: xs) ++ [true] =
        List.rdropWhile (fun b : Bool => !b) ((b :: xs) ++ [true])
      rw [List.rdropWhile_concat]
      simp

lemma normalize_cons_encodeNat (b : Bool) (n : Nat) :
    normalize (b :: Computability.encodeNat n) =
      Computability.encodeNat (Nat.bit b n) := by
  by_cases hn : n = 0
  · subst n; cases b <;> rfl
  · rw [← DyadicSliceDropTransducer.encodeNat_bit b n
      (by intro h; exact (hn h).elim)]
    exact normalize_encodeNat _

theorem normalize_encodeNat_take (k n : Nat) :
    normalize ((Computability.encodeNat n).take k) =
      Computability.encodeNat (n % 2 ^ k) := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, Nat.mod_one, List.take_zero]
    rfl
  | succ k ih =>
    induction n using Nat.binaryRec with
    | zero => simp [normalize, Computability.encodeNat, Computability.encodeNum]
    | bit b n _ =>
      cases n with
      | zero => cases b <;> simp [normalize, Computability.encodeNat,
          Computability.encodeNum, Computability.encodePosNum]
      | succ n =>
        rw [DyadicSliceDropTransducer.encodeNat_bit b (n+1) (by omega),
          List.take_succ_cons, normalize_cons_normalize, ih,
          normalize_cons_encodeNat]
        congr 1
        exact (bit_mod_pow_succ b (n+1) k).symm

/-- End-to-end LOW/remainder computation on the same budgeted one-hot query
format used by the HIGH transducer. -/
def run (q : Nat × Nat) :
    EvalsToInTime machine.step
      (initList machine (encoding q))
      (some (haltList machine (Computability.encodeNat (q.2 % 2 ^ q.1))))
      (8*((encoding q).length+1)) := by
  let k := q.1
  let x := q.2
  let xb := Computability.encodeNat x
  rw [init_eq, halt_eq]
  have hp := FlexibleQuery.parse control scan
    (Computability.encodeNat (2^k)) xb []
  have hs := scanPowerTwo k xb
  rw [Model.Timed.encodeNat_pow_two] at hp
  have h := EvalsToInTime.trans machine.step
    (3*((List.replicate k false ++ [true]).length+xb.length+0)+9)
    (5*(k+xb.length+1)) _ _ _ hp hs
  have he : normalize (xb.take k) = Computability.encodeNat (x % 2^k) := by
    exact normalize_encodeNat_take k x
  rw [he] at h
  have hinput : encoding q = FlexibleQuery.encode
      (List.replicate k false ++ [true], xb, []) := by
    dsimp [encoding, k, x, xb, NumericQueries.encoding]
    unfold Model.LocalQuery.encodeField
    rw [Model.Timed.encodeNat_pow_two]
    simp [FlexibleQuery.encode, TripleQuery.encode, TripleQuery.encodeField,
      Computability.encodeNat, Computability.encodeNum]
  have hrun : EvalsToInTime machine.step
      (FlexibleQuery.cfg control scan (some (.unary 0)) control.initial
        (encoding q) [] [] (fun _ => []) [])
      (some (cfg none .collect [] [] []
        (Computability.encodeNat (q.2 % 2^q.1))))
      (5*(k+xb.length+1) +
        (3*((List.replicate k false ++ [true]).length+xb.length+0)+9)) := by
    rw [hinput]
    simpa [k, x] using h
  refine { hrun with steps_le_m := le_trans hrun.steps_le_m ?_ }
  dsimp [k, x, xb]
  unfold encoding
  rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
  simp only [List.length_nil, Nat.add_zero, Model.Timed.encodeNat_pow_two,
    List.length_append, List.length_replicate, List.length_cons]
  omega

def witness : WordLinearWitness encoding Computability.encodeNat
    (fun q : Nat × Nat => q.2 % 2 ^ q.1) where
  program := program
  coefficient := 8
  coefficient_pos := by omega
  outputCoefficient := 1
  output_length q := by
    unfold encoding NumericQueries.encoding
    simp only [Model.LocalQuery.encodeField_length, List.length_append,
      List.length_nil, Nat.add_zero]
    have h := RV.Extensions.UniformTC0.Model.encodeNat_length (q.2 % 2^q.1)
    have hx := RV.Extensions.UniformTC0.Model.encodeNat_length q.2
    have hm : q.2 % 2^q.1 ≤ q.2 := Nat.mod_le _ _
    have hs : (q.2 % 2^q.1).size ≤ q.2.size := Nat.size_le_size hm
    omega
  run := run

end RV.Extensions.UniformTC0.Routes.Machines.LowTransducer
