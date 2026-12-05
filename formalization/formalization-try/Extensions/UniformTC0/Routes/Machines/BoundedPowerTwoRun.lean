module

public import Extensions.UniformTC0.Routes.Machines.BoundedPowerTwo
public import Extensions.UniformTC0.Routes.Machines.DyadicSliceDropTransducerSpec
public import Extensions.UniformTC0.Routes.Machines.RecordBuilder

@[expose] public section

open Computability StateTransition Turing

namespace RV.Extensions.UniformTC0.Routes.Machines.BoundedPowerTwo

open TripleScanner FlexibleQuery

def oneStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := by
  refine { steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }
  simpa only [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some] using h

theorem step_start (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .start left middle right out) =
      some (cfg (some .scan) .borrow left middle right (true :: out)) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, FinTM2.step, TM2.step,
    TM2.stepAux, initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_borrow_nil (left right out : List Bool) :
    machine.step (cfg (some .scan) .borrow left [] right out) =
      some (cfg (some .scan) .reject left [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, middleNone, setPhase,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl


theorem step_reject_nil (out : List Bool) :
    machine.step (cfg (some .scan) .reject [] [] [] out) =
      some (cfg none .start [] [] [] out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, setPhase, FinTM2.step, TM2.step,
    TM2.stepAux, rememberLeft, rememberMiddle, rememberRight, empty,
    initialState, Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_reject_cons (b : Bool) (left out : List Bool) :
    machine.step (cfg (some .scan) .reject (b :: left) [] [] out) =
      some (cfg (some .scan) .reject left [] [] out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, setPhase, FinTM2.step, TM2.step,
      TM2.stepAux, rememberLeft, rememberMiddle, rememberRight, empty,
      initialState, Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

def discardLeft (left out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .reject left [] [] out)
      (some (cfg none .start [] [] [] out)) (left.length + 1) := by
  induction left with
  | nil => simpa using oneStep (step_reject_nil out)
  | cons b left ih =>
      have hs := oneStep (step_reject_cons b left out)
      have h := EvalsToInTime.trans machine.step 1 (left.length + 1)
        _ _ _ hs ih
      simpa using h

theorem step_borrow_false (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .borrow left (false :: middle) right out) =
      some (cfg (some .scan) .borrow left middle (true :: right) out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, middleNone, middleBit, setPhase,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_borrow_true (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .borrow left (true :: middle) right out) =
      some (cfg (some .scan) .inspectHigh left middle right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, middleNone, middleBit, setPhase,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_inspect_nil (left right out : List Bool) :
    machine.step (cfg (some .scan) .inspectHigh left [] right out) =
      some (cfg (some .scan) .restore left [] right out) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, middleNone, setPhase,
    FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_inspect_cons (b : Bool) (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .inspectHigh left (b :: middle) right out) =
      some (cfg (some .scan) .restore left (false :: b :: middle) right out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, middleNone, middleBit, setPhase,
      FinTM2.step, TM2.step, TM2.stepAux, rememberMiddle, initialState,
      Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)

theorem step_restore_nil (left middle out : List Bool) :
    machine.step (cfg (some .scan) .restore left middle [] out) =
      some (cfg (some .scan) .borrow left middle [] (false :: out)) := by
  simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
    FlexibleQuery.cfg, FlexibleQuery.store, rightNone, setPhase,
    FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
    Function.update]
  congr 2; funext k; cases k <;> rfl

theorem step_restore_cons (b : Bool) (left middle right out : List Bool) :
    machine.step (cfg (some .scan) .restore left middle (b :: right) out) =
      some (cfg (some .scan) .restore left (b :: middle) right out) := by
  cases b <;>
    simp [machine, cfg, scan, FlexibleQuery.machine, FlexibleQuery.program,
      FlexibleQuery.cfg, FlexibleQuery.store, rightNone, rightBit, setPhase,
      FinTM2.step, TM2.step, TM2.stepAux, rememberRight, initialState,
      Function.update] <;>
    (congr 2; funext k; cases k <;> rfl)


theorem true_replicate_comm (count : Nat) (tail : List Bool) :
    true :: (List.replicate count true ++ tail) =
      List.replicate count true ++ true :: tail := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq]
      exact ⟨by trivial, ih⟩

def borrowZeros (count : Nat) (left tail right out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .borrow left
        (List.replicate count false ++ true :: tail) right out)
      (some (cfg (some .scan) .borrow left (true :: tail)
        (List.replicate count true ++ right) out)) count := by
  induction count generalizing right with
  | zero => simpa using EvalsToInTime.refl machine.step _
  | succ count ih =>
      have hs := oneStep (step_borrow_false left
        (List.replicate count false ++ true :: tail) right out)
      have ht := ih (true :: right)
      have h := EvalsToInTime.trans machine.step 1 count _ _ _ hs ht
      convert h using 1 <;> simp [List.replicate_succ, true_replicate_comm]

def restoreOnes (count : Nat) (left middle out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .restore left middle (List.replicate count true) out)
      (some (cfg (some .scan) .borrow left
        (List.replicate count true ++ middle) [] (false :: out)))
      (count + 1) := by
  induction count generalizing middle with
  | zero => simpa using oneStep (step_restore_nil left middle out)
  | succ count ih =>
      have hs := oneStep (step_restore_cons true left middle
        (List.replicate count true) out)
      have ht := ih (true :: middle)
      have h := EvalsToInTime.trans machine.step 1 (count+1) _ _ _ hs ht
      convert h using 1 <;> simp [List.replicate_succ, true_replicate_comm]

/-- One decrement of a canonical word split at its least significant true bit. -/
def decrementShape (count : Nat) (left tail out : List Bool) :
    EvalsToInTime machine.step
      (cfg (some .scan) .borrow left
        (List.replicate count false ++ true :: tail) [] out)
      (some (cfg (some .scan) .borrow left
        (List.replicate count true ++
          (if tail.isEmpty then [] else false :: tail)) [] (false :: out)))
      (2 * count + 3) := by
  have hz := borrowZeros count left tail [] out
  simp only [List.append_nil] at hz
  have hb := oneStep (step_borrow_true left tail (List.replicate count true) out)
  cases tail with
  | nil =>
      have hi := oneStep (step_inspect_nil left (List.replicate count true) out)
      have hr := restoreOnes count left [] out
      have h1 := EvalsToInTime.trans machine.step _ _ _ _ _ hz hb
      have h2 := EvalsToInTime.trans machine.step _ _ _ _ _ h1 hi
      have h3 := EvalsToInTime.trans machine.step _ _ _ _ _ h2 hr
      refine ⟨⟨h3.steps, ?_⟩, ?_⟩
      · simpa using h3.evals_in_steps
      · change h3.steps ≤ 2 * count + 3
        have := h3.steps_le_m
        omega
  | cons b tail =>
      have hi := oneStep (step_inspect_cons b left tail
        (List.replicate count true) out)
      have hr := restoreOnes count left (false :: b :: tail) out
      have h1 := EvalsToInTime.trans machine.step _ _ _ _ _ hz hb
      have h2 := EvalsToInTime.trans machine.step _ _ _ _ _ h1 hi
      have h3 := EvalsToInTime.trans machine.step _ _ _ _ _ h2 hr
      refine ⟨⟨h3.steps, ?_⟩, ?_⟩
      · simpa using h3.evals_in_steps
      · change h3.steps ≤ 2 * count + 3
        have := h3.steps_le_m
        omega


structure PredSplit (e : Nat) where
  count : Nat
  tail : List Bool
  word :
    Computability.encodeNat e =
      List.replicate count false ++ true :: tail
  pred :
    Computability.encodeNat (e - 1) =
      List.replicate count true ++
        (if tail.isEmpty then [] else false :: tail)

/-- Canonical little-endian binary subtraction, split at the least significant
set bit.  This is exactly the shape consumed by the decrement machine. -/
def encodeNat_pred_split (e : Nat) (he : 0 < e) : PredSplit e := by
  induction e using Nat.binaryRec with
  | zero => omega
  | bit b n ih =>
      have hcanon : n = 0 → b = true := by
        intro hn
        subst n
        cases b <;> simp_all [Nat.bit]
      cases b
      · have hn : 0 < n := by
          by_contra h
          have : n = 0 := by omega
          simpa [this, Nat.bit] using he
        obtain ⟨count, tail, hword, hpred⟩ := ih hn
        refine ⟨count + 1, tail, ?_, ?_⟩
        · rw [DyadicSliceDropTransducer.encodeNat_bit false n hcanon, hword]
          simp only [List.replicate_succ, List.cons_append, Nat.add_comm]
        · rw [show Nat.bit false n - 1 = Nat.bit true (n - 1) by
                simp [Nat.bit]; omega,
              DyadicSliceDropTransducer.encodeNat_bit true (n - 1) (by simp),
              hpred]
          simp only [List.replicate_succ, List.cons_append, Nat.add_comm,
            true_replicate_comm]
      · by_cases hn : n = 0
        · subst n
          refine ⟨0, [], ?_, ?_⟩
          · rfl
          · rfl
        · have hne : Computability.encodeNat n ≠ [] := by
            intro h
            apply hn
            rw [← Computability.decode_encodeNat n, h]
            rfl
          refine ⟨0, Computability.encodeNat n, ?_, ?_⟩
          · rw [DyadicSliceDropTransducer.encodeNat_bit true n (by simp)]
            simp
          · rw [show Nat.bit true n - 1 = Nat.bit false n by simp [Nat.bit],
                DyadicSliceDropTransducer.encodeNat_bit false n (by
                  intro h; exact (hn h).elim)]
            simp [hne]


def ones (word : List Bool) : Nat := word.count true

@[simp] theorem count_true_replicate_false (count : Nat) :
    List.count true (List.replicate count false) = 0 := by
  induction count <;> simp_all [List.replicate_succ]

theorem ones_pred_shape (count : Nat) (tail : List Bool) :
    ones (List.replicate count true ++
      (if tail.isEmpty then [] else false :: tail)) + 1 =
    ones (List.replicate count false ++ true :: tail) + count := by
  cases tail <;> simp [ones] <;> omega

theorem false_replicate_comm (count : Nat) (tail : List Bool) :
    List.replicate count false ++ false :: tail =
      List.replicate (count + 1) false ++ tail := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq]
      exact ⟨by trivial, ih⟩

structure CountdownTrace (e : Nat) (left out : List Bool) where
  steps : Nat
  evals :
    (flip bind machine.step)^[steps]
      (cfg (some .scan) .borrow left (Computability.encodeNat e) [] out) =
      some (cfg (some .scan) .borrow left []
        [] (List.replicate e false ++ out))
  amortized : steps + 2 * ones (Computability.encodeNat e) ≤ 5 * e

/-- The complete binary countdown, with the popcount potential exposed in the
bound.  The output stack gains one false bit for every decrement. -/
def countdownCore (e : Nat) (left out : List Bool) :
    CountdownTrace e left out := by
  induction e generalizing left out with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · rfl
      · simp [ones, Computability.encodeNat, Computability.encodeNum]
  | succ e ih =>
      obtain ⟨count, tail, hword, hpred⟩ :=
        encodeNat_pred_split (e + 1) (by omega)
      have hd := decrementShape count left tail out
      rw [show e + 1 - 1 = e by omega] at hpred
      rw [← hpred] at hd
      obtain ⟨steps, hs, hbound⟩ := ih left (false :: out)
      have hs' : EvalsTo machine.step
          (cfg (some .scan) .borrow left (Computability.encodeNat e) []
            (false :: out))
          (some (cfg (some .scan) .borrow left []
            [] (List.replicate e false ++ false :: out))) :=
        ⟨steps, hs⟩
      refine ⟨steps + hd.steps, ?_, ?_⟩
      · rw [hword, Function.iterate_add_apply, hd.evals_in_steps, hs]
        simp [false_replicate_comm, Nat.add_comm]
      · have hdec := hd.steps_le_m
        have hones := ones_pred_shape count tail
        rw [hword]
        rw [hpred] at hbound
        omega


theorem halt_eq (out : List Bool) :
    haltList machine out = cfg none .start [] [] [] out := by
  simp [haltList, cfg, machine, FlexibleQuery.scanCfg, FlexibleQuery.cfg,
    FlexibleQuery.machine, FlexibleQuery.program, FlexibleQuery.store,
    initialState]
  congr 1
  funext k
  cases k <;> rfl

abbrev BoundedQuery :=
  { q : Nat × Nat //
      q.2 ≤ 4 * ((Computability.encodeNat q.1).length + 1) }

def boundedEncoding (q : BoundedQuery) : List Bool := encoding q.1

def run (q : BoundedQuery) :
    EvalsToInTime machine.step
      (initList machine (boundedEncoding q))
      (some (haltList machine (Computability.encodeNat (2 ^ q.1.2))))
      (12 * ((boundedEncoding q).length + 1)) := by
  let budget := q.1.1
  let e := q.1.2
  let left := Computability.encodeNat budget
  let middle := Computability.encodeNat e
  rw [FlexibleQuery.init_eq, halt_eq]
  have hp := FlexibleQuery.parse control scan left middle []
  have hstart := oneStep (step_start left middle [] [])
  obtain ⟨steps, hcount, hbound⟩ := countdownCore e left [true]
  have hc : EvalsToInTime machine.step
      (cfg (some .scan) .borrow left middle [] [true])
      (some (cfg (some .scan) .borrow left [] []
        (List.replicate e false ++ [true]))) (5 * e) := by
    refine ⟨⟨steps, ?_⟩, ?_⟩
    · simpa [middle] using hcount
    · have : steps ≤ 5 * e := by
        omega
      exact this
  have hfinish := oneStep
    (step_borrow_nil left [] (List.replicate e false ++ [true]))
  have hclean := discardLeft left (List.replicate e false ++ [true])
  have hps := EvalsToInTime.trans machine.step
    (3 * (left.length + middle.length + 0) + 9) 1 _ _ _ hp hstart
  have hpsc := EvalsToInTime.trans machine.step
    (1 + (3 * (left.length + middle.length + 0) + 9))
    (5 * e) _ _ _ hps hc
  have hpscf := EvalsToInTime.trans machine.step
    (5 * e + (1 + (3 * (left.length + middle.length + 0) + 9)))
    1 _ _ _ hpsc hfinish
  have h := EvalsToInTime.trans machine.step
    (1 + (5 * e + (1 + (3 * (left.length + middle.length + 0) + 9))))
    (left.length + 1) _ _ _ hpscf hclean
  rw [← Model.Timed.encodeNat_pow_two e] at h
  have hinput : boundedEncoding q =
      FlexibleQuery.encode (left, middle, []) := by
    rfl
  rw [hinput]
  refine { h with steps_le_m := le_trans h.steps_le_m ?_ }
  rw [TripleQuery.encode_length]
  dsimp [budget, e, left, middle]
  have hq := q.2
  omega

def witness : WordLinearWitness boundedEncoding Computability.encodeNat
    (fun q : BoundedQuery => 2 ^ q.1.2) where
  program := program
  coefficient := 12
  coefficient_pos := by omega
  outputCoefficient := 2
  output_length q := by
    rw [Model.Timed.encodeNat_pow_two]
    unfold boundedEncoding encoding
    rw [NumericQueries.encoding_eq, TripleQuery.encode_length]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.add_zero]
    have hq := q.2
    omega
  run := run


/-- Build a bounded power query from two values computed by actual machines on
the same original input.  The three serialized fields are assembled on tape;
the budget and exponent are never preloaded into the power machine. -/
noncomputable def lift {X : Type} {ix : X → List Bool}
    (budget exponent : X → Nat)
    (budgetMachine : WordLinearWitness ix Computability.encodeNat budget)
    (exponentMachine : WordLinearWitness ix Computability.encodeNat exponent)
    (bound : ∀ x, exponent x ≤
      4 * ((Computability.encodeNat (budget x)).length + 1)) :
    WordLinearWitness ix Computability.encodeNat (fun x => 2 ^ exponent x) := by
  let fields : Fin 3 → X → Nat :=
    Fin.cases budget (Fin.cases exponent (fun _ => fun _ => 0))
  let zeroMachine : WordLinearWitness ix Computability.encodeNat (fun _ : X => 0) :=
    (WordConstant.witness ix (Computability.encodeNat 0)).outputCongr
      Computability.encodeNat (fun _ : X => 0) (by intro x; rfl)
  let fieldMachine : ∀ i, WordLinearWitness ix Computability.encodeNat (fields i) :=
    fun i => Fin.cases budgetMachine
      (fun j => Fin.cases exponentMachine (fun _ => zeroMachine) j) i
  let pack : X → BoundedQuery :=
    fun x => ⟨(budget x, exponent x), bound x⟩
  let assembled := WordLinearWitness.record 3 fields fieldMachine
  let queryMachine : WordLinearWitness ix boundedEncoding pack :=
    assembled.outputCongr boundedEncoding pack (by
      intro x
      simp [assembled, fields, boundedEncoding, encoding, NumericQueries.encoding,
        RecordProjection.encodeRecord, Model.LocalQuery.encodeField,
        List.ofFn_succ, pack, List.append_assoc])
  exact (queryMachine.comp witness).outputCongr Computability.encodeNat
    (fun x => 2 ^ exponent x) (by intro x; rfl)

end RV.Extensions.UniformTC0.Routes.Machines.BoundedPowerTwo
