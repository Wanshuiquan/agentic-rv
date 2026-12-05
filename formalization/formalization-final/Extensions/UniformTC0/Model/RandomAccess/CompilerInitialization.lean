module

public import Extensions.UniformTC0.Model.RandomAccess.CompilerRun

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Model.RandomAccess
namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)

noncomputable local instance initKDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq

/-- Stack representation used by the compiler's Boolean scratch tape. -/
def bitTape (free : Nat) (stack : List Bool) : Standard.Tape S.Symbol where
  left := List.replicate free none
  head := match stack with
    | [] => some S.bottom
    | b :: _ => some (S.bit b)
  right := match stack with
    | [] => []
    | _ :: bs => bs.map (fun b => some (S.bit b)) ++ [some S.bottom]
  position := -(stack.length : Int)

/-- Read-only input head after consuming `seen`, assuming the original word is
`seen ++ remaining`. -/
def inputSplit (seen remaining : List Bool) : Standard.Tape Bool where
  left := seen.reverse.map some
  head := remaining.head?
  right := remaining.tail.map some
  position := seen.length

@[simp] theorem inputSplit_nil (word : List Bool) :
    inputSplit [] word = Standard.Tape.fromWord word := by
  cases word <;> rfl

@[simp] theorem inputSplit_move_right (seen : List Bool) (b : Bool) (remaining : List Bool) :
    (inputSplit seen (b :: remaining)).move .right = inputSplit (seen ++ [b]) remaining := by
  cases remaining <;> simp [inputSplit, Standard.Tape.move] <;> ring

@[simp] theorem bitTape_push (free : Nat) (b : Bool) (stack : List Bool) :
    ((S.bitTape free stack).move .left).write (some (S.bit b)) =
      S.bitTape (free - 1) (b :: stack) := by
  cases free <;> cases stack <;>
    simp [bitTape, Standard.Tape.move, Standard.Tape.write, bit, bottom,
      List.replicate_succ, Nat.add_comm] <;> ring

@[simp] theorem bitTape_pop (free : Nat) (b : Bool) (stack : List Bool) :
    (S.bitTape free (b :: stack)).act none .right = S.bitTape (free + 1) stack := by
  cases stack <;> simp [bitTape, Standard.Tape.act, Standard.Tape.move,
    Standard.Tape.write, bit, bottom, List.replicate_succ, Nat.add_comm] <;> ring


@[simp] theorem bitTape_head_cons (free : Nat) (b : Bool) (stack : List Bool) :
    (S.bitTape free (b :: stack)).head = some (S.bit b) := rfl
@[simp] theorem bitTape_empty (free : Nat) :
    (S.bitTape free []).head = some S.bottom := rfl

noncomputable def scanConfig (word seen remaining : List Bool) : Standard.Config S.compile where
  control := some .scan
  input := inputSplit seen remaining
  work
    | .inl k => S.stackTape k 0 []
    | .inr 0 => S.bitTape 0 seen.reverse
    | .inr 1 => Standard.Tape.blank

noncomputable def scanWriteConfig (word seen remaining : List Bool) (b : Bool) :
    Standard.Config S.compile where
  control := some (.scanWrite b)
  input := inputSplit (seen ++ [b]) remaining
  work
    | .inl k => S.stackTape k 0 []
    | .inr 0 => (S.bitTape 0 seen.reverse).move .left
    | .inr 1 => Standard.Tape.blank

noncomputable def inputStores (bits : List Bool) : ∀ k, List (S.tm.Γ k) :=
  (initList S.tm (bits.map S.inputAlphabet.symm)).stk

noncomputable def restoreConfig (word : List Bool) (scratchFree : Nat)
    (todo accumulated : List Bool) : Standard.Config S.compile where
  control := some .restore
  input := inputSplit word []
  work
    | .inl k => S.stackTape k 0 (S.inputStores accumulated k)
    | .inr 0 => S.bitTape scratchFree todo
    | .inr 1 => Standard.Tape.blank

noncomputable def restoreWriteConfig (word : List Bool) (scratchFree : Nat)
    (b : Bool) (todo accumulated : List Bool) : Standard.Config S.compile where
  control := some (.restoreWrite b)
  input := inputSplit word []
  work
    | .inl k =>
        if h : k = S.tm.k₀ then
          (S.stackTape k 0 (S.inputStores accumulated k)).move .left
        else S.stackTape k 0 (S.inputStores accumulated k)
    | .inr 0 => S.bitTape (scratchFree + 1) todo
    | .inr 1 => Standard.Tape.blank

@[simp] theorem step_boot (word : List Bool) :
    S.compile.step word (S.compile.init word) = some (S.scanConfig word [] word) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.init, Standard.Machine.observe,
    compile, transition, action, scanConfig, inputSplit, bitTape, stackTape,
    Standard.Tape.blank, Standard.Tape.act, Standard.Tape.move, Standard.Tape.write,
    bottom, scratch, address, simulated]
  constructor
  · cases word <;> rfl
  · funext x
    rcases x with k | i
    · rfl
    · fin_cases i <;> rfl

@[simp] theorem step_scan_cons (word seen remaining : List Bool) (b : Bool) :
    S.compile.step word (S.scanConfig word seen (b :: remaining)) =
      some (S.scanWriteConfig word seen remaining b) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition,
    action, scanConfig, scanWriteConfig, scratch, address, simulated,
    Standard.Tape.act, Standard.Tape.write, inputSplit]
  constructor
  · cases remaining <;> simp [Standard.Tape.move] <;> ring
  · funext x
    rcases x with k | i
    · rfl
    · fin_cases i <;> rfl

@[simp] theorem step_scanWrite (word seen remaining : List Bool) (b : Bool) :
    S.compile.step word (S.scanWriteConfig word seen remaining b) =
      some (S.scanConfig word (seen ++ [b]) remaining) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition,
    action, scanConfig, scanWriteConfig, scratch, address, simulated,
    Standard.Tape.act, Standard.Tape.move, Standard.Tape.write, bitTape_push]
  funext x
  rcases x with k | i
  · rfl
  · fin_cases i
    · exact S.bitTape_push 0 b seen.reverse
    · rfl

@[simp] theorem step_scan_nil (word : List Bool) :
    S.compile.step word (S.scanConfig word word []) =
      some (S.restoreConfig word 0 word.reverse []) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition,
    action, scanConfig, restoreConfig, inputStores, initList, scratch, address,
    simulated, inputSplit, Standard.Tape.act, Standard.Tape.move,
    Standard.Tape.write]
  funext x
  rcases x with k | i
  · by_cases h : k = S.tm.k₀
    · subst k
      simp [inputStores, initList, stackTape]
    · simp [inputStores, initList, stackTape, h]
  · fin_cases i <;> rfl

end FiniteAlphabetTM2
end RV.Extensions.UniformTC0.Model.RandomAccess

namespace RV.Extensions.UniformTC0.Model.RandomAccess
namespace FiniteAlphabetTM2

variable (S : FiniteAlphabetTM2)
noncomputable local instance init2KDecidableEq : DecidableEq S.tm.K := S.tm.kDecidableEq

@[simp] theorem inputStores_k0 (bits : List Bool) :
    S.inputStores bits S.tm.k₀ = bits.map S.inputAlphabet.symm := by
  simp [inputStores, initList]

@[simp] theorem inputStores_other (bits : List Bool) (k : S.tm.K) (h : k ≠ S.tm.k₀) :
    S.inputStores bits k = [] := by
  simp [inputStores, initList, h]

@[simp] theorem step_restore_cons (word : List Bool) (scratchFree : Nat)
    (b : Bool) (todo accumulated : List Bool) :
    S.compile.step word (S.restoreConfig word scratchFree (b :: todo) accumulated) =
      some (S.restoreWriteConfig word scratchFree b todo accumulated) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition,
    action, restoreConfig, restoreWriteConfig, scratch, address, simulated,
    bitTape_head_cons, bit, bottom]
  constructor
  · rfl
  · funext x
    rcases x with k | i
    · by_cases h : k = S.tm.k₀
      · subst k
        simp [inputStores_k0, Standard.Tape.act, Standard.Tape.write_head]
      · simp [h, inputStores_other, stackTape, Standard.Tape.act,
          Standard.Tape.write, Standard.Tape.move, Standard.Tape.write_head]
    · fin_cases i
      · exact S.bitTape_pop scratchFree b todo
      · rfl

@[simp] theorem step_restoreWrite (word : List Bool) (scratchFree : Nat)
    (b : Bool) (todo accumulated : List Bool) :
    S.compile.step word (S.restoreWriteConfig word scratchFree b todo accumulated) =
      some (S.restoreConfig word (scratchFree + 1) todo (b :: accumulated)) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition,
    action, restoreConfig, restoreWriteConfig, scratch, address, simulated,
    push_stackTape, Standard.Tape.write_head]
  constructor
  · rfl
  · funext x
    rcases x with k | i
    · by_cases h : k = S.tm.k₀
      · subst k
        simpa [inputStores_k0, Standard.Tape.act, Standard.Tape.move] using
          S.push_stackTape S.tm.k₀ 0 (S.inputAlphabet.symm b)
            (accumulated.map S.inputAlphabet.symm)
      · simp [inputStores_other, h, stackTape, Standard.Tape.act,
          Standard.Tape.move, Standard.Tape.write, Standard.Tape.write_head]
    · fin_cases i <;> rfl

@[simp] theorem step_restore_nil (word : List Bool) (scratchFree : Nat)
    (accumulated : List Bool) :
    S.compile.step word (S.restoreConfig word scratchFree [] accumulated) =
      some (S.simConfig word (inputSplit word []) (S.bitTape scratchFree [])
        Standard.Tape.blank (fun _ => 0) S.tm.initialState (S.root S.tm.main)
        (S.inputStores accumulated)) := by
  classical
  simp [Standard.Machine.step, Standard.Machine.observe, compile, transition,
    action, restoreConfig, simConfig, scratch, address, simulated,
    Standard.Tape.act, Standard.Tape.move, Standard.Tape.write, bottom]
  funext x
  rcases x with k | i
  · rfl
  · fin_cases i <;> rfl

noncomputable def scanRun (word seen remaining : List Bool) :
    EvalsToInTime (S.compile.step word)
      (S.scanConfig word seen remaining)
      (some (S.scanConfig word (seen ++ remaining) [])) (2 * remaining.length) := by
  induction remaining generalizing seen with
  | nil =>
      simpa using EvalsToInTime.refl (S.compile.step word) (S.scanConfig word seen [])
  | cons b remaining ih =>
      have h₁ := oneStandardStep S.compile word (S.step_scan_cons word seen remaining b)
      have h₂ := oneStandardStep S.compile word (S.step_scanWrite word seen remaining b)
      have hfirst := EvalsToInTime.trans (S.compile.step word) 1 1 _ _ _ h₁ h₂
      have hrest := ih (seen ++ [b])
      have h := EvalsToInTime.trans (S.compile.step word) 2 (2 * remaining.length)
        _ _ _ hfirst hrest
      simpa [List.length_cons, List.append_assoc, Nat.mul_add, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h

noncomputable def restoreRun (word : List Bool) (scratchFree : Nat)
    (todo accumulated : List Bool) :
    EvalsToInTime (S.compile.step word)
      (S.restoreConfig word scratchFree todo accumulated)
      (some (S.restoreConfig word (scratchFree + todo.length) []
        (todo.reverse ++ accumulated))) (2 * todo.length) := by
  induction todo generalizing scratchFree accumulated with
  | nil =>
      simpa using EvalsToInTime.refl (S.compile.step word)
        (S.restoreConfig word scratchFree [] accumulated)
  | cons b todo ih =>
      have h₁ := oneStandardStep S.compile word
        (S.step_restore_cons word scratchFree b todo accumulated)
      have h₂ := oneStandardStep S.compile word
        (S.step_restoreWrite word scratchFree b todo accumulated)
      have hfirst := EvalsToInTime.trans (S.compile.step word) 1 1 _ _ _ h₁ h₂
      have hrest := ih (scratchFree + 1) (b :: accumulated)
      have h := EvalsToInTime.trans (S.compile.step word) 2 (2 * todo.length)
        _ _ _ hfirst hrest
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_add,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

/-- The compiler initialization is an actual ordinary-machine execution.  It
writes bottom markers, scans the read-only input, reverses it on scratch, then
restores the source input stack in canonical order. -/
noncomputable def initializationRun (word : List Bool) :
    EvalsToInTime (S.compile.step word) (S.compile.init word)
      (some (S.simConfig word (inputSplit word []) (S.bitTape word.length [])
        Standard.Tape.blank (fun _ => 0) S.tm.initialState (S.root S.tm.main)
        (S.inputStores word))) (4 * word.length + 3) := by
  have hb := oneStandardStep S.compile word (S.step_boot word)
  have hs := S.scanRun word [] word
  have hsn := oneStandardStep S.compile word (S.step_scan_nil word)
  have hr := S.restoreRun word 0 word.reverse []
  have hr' : EvalsToInTime (S.compile.step word)
      (S.restoreConfig word 0 word.reverse [])
      (some (S.restoreConfig word word.length [] word)) (2 * word.length) := by
    simpa using hr
  have hre := oneStandardStep S.compile word (S.step_restore_nil word word.length word)
  have h₁ := EvalsToInTime.trans (S.compile.step word) 1 (2 * word.length) _ _ _ hb hs
  have hscan : EvalsToInTime (S.compile.step word) (S.compile.init word)
      (some (S.scanConfig word word [])) (2 * word.length + 1) := by
    simpa using h₁
  have hpre : EvalsToInTime (S.compile.step word) (S.compile.init word)
      (some (S.restoreConfig word 0 word.reverse [])) (2 * word.length + 2) := by
    have ht := EvalsToInTime.trans (S.compile.step word) (2 * word.length + 1) 1
      _ _ _ hscan hsn
    convert ht using 1 <;> omega
  have h₂raw := EvalsToInTime.trans (S.compile.step word) (2 * word.length + 2)
    (2 * word.length) _ _ _ hpre hr'
  have h₂ : EvalsToInTime (S.compile.step word) (S.compile.init word)
      (some (S.restoreConfig word word.length [] word)) (4 * word.length + 2) := by
    convert h₂raw using 1 <;> omega
  have h := EvalsToInTime.trans (S.compile.step word) (4 * word.length + 2) 1
    _ _ _ h₂ hre
  convert h using 1 <;> omega

end FiniteAlphabetTM2
end RV.Extensions.UniformTC0.Model.RandomAccess
