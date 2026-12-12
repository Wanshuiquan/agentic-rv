import Kernels
import CrvBlock4.SinceQueue

open CRV CrvBlock4

namespace PeregrineExperiment

def singleStep (I : RV.Interval) (st : SingleAnchorState) (t : ℚ) (theta eta : Bool) :
    Bool × SingleAnchorState :=
  let alive := fun a => upperOkQ I (t - a)
  let oldAlive := if !eta && theta then (st.map alive).getD false else false
  let newAlive := if eta then alive t else false
  match singleAction theta eta st.isSome oldAlive newAlive with
  | .discard => (false, none)
  | .retain => (true, st)
  | .replace => (true, some t)

theorem singleStep_eq (I : RV.Interval) (st : SingleAnchorState) (t : ℚ)
    (theta eta : Bool) :
    singleStep I st t theta eta = SingleAnchor.step I st t theta eta := by
  let cand := if eta then some t else if theta then st else none
  let next := cand.filter (fun a => upperOkQ I (t - a))
  change singleStep I st t theta eta = (next.isSome, next)
  cases theta <;> cases eta <;> cases st <;>
    simp [cand, next, singleStep, singleAction, Option.filter]
  case true.false.some a =>
    rcases Bool.eq_false_or_eq_true (upperOkQ I (t - a)) with h | h <;> simp [h]
  all_goals
    rcases Bool.eq_false_or_eq_true (upperOkQ I 0) with h | h <;> simp [h]

/-- Interpret the insertion phase after any necessary clear. -/
def insertAnchor {α : Type} (eta : Bool) (t : α) (anchors : List α) : List α :=
  match queueStart true eta with
  | .push => anchors ++ [t]
  | _ => anchors

def startQueue {α : Type} (theta eta : Bool) (t : α) (anchors : List α) : List α :=
  match queueStart theta eta with
  | .clear => insertAnchor eta t []
  | .push => anchors ++ [t]
  | _ => anchors

private structure ScanResult (α : Type) where
  verdict : Bool
  anchors : List α
  calls : Nat

/-- Logical queue contents and number of calls to the extracted scan
decision. The Rust adapter represents the queue with its own data structure. -/
private def scanQueue {α : Type} (upperOk lowerOk : α → Bool) : List α → ScanResult α
  | [] => ⟨match queueNext false false false with | .finishTrue => true | _ => false, [], 1⟩
  | a :: rest =>
    match queueNext true (upperOk a) (lowerOk a) with
    | .pop =>
      let next := scanQueue upperOk lowerOk rest
      {next with calls := next.calls + 1}
    | .finishTrue => ⟨true, a :: rest, 1⟩
    | _ => ⟨false, a :: rest, 1⟩

private theorem scanQueue_eq {α : Type} (upperOk lowerOk : α → Bool) (anchors : List α) :
    let survivors := anchors.dropWhile (fun a => !upperOk a)
    let result := scanQueue upperOk lowerOk anchors
    result.anchors = survivors ∧
      result.verdict = (match survivors with | [] => false | a :: _ => lowerOk a) := by
  induction anchors with
  | nil => simp [scanQueue, queueNext]
  | cons a rest ih =>
    cases hu : upperOk a <;> cases hl : lowerOk a <;>
      simp [scanQueue, queueNext, List.dropWhile, hu, hl] at ih ⊢ <;> exact ih

private theorem scanQueue_calls {α : Type} (upperOk lowerOk : α → Bool) (anchors : List α) :
    let result := scanQueue upperOk lowerOk anchors
    result.calls + result.anchors.length = anchors.length + 1 := by
  induction anchors with
  | nil => rfl
  | cons a rest ih =>
    cases hu : upperOk a <;> cases hl : lowerOk a <;>
      simp [scanQueue, queueNext, hu, hl] at ih ⊢ <;> omega

/-- The state transition obtained by following the extracted queue
decisions with an abstract queue of exact timestamps. -/
def queueStep (I : RV.Interval) (st : SinceQueueState) (t : ℚ) (theta eta : Bool) :
    Bool × SinceQueueState :=
  let result := scanQueue (fun a => upperOkQ I (t - a)) (fun a => lowerOkQ I (t - a))
    (startQueue theta eta t st.anchors)
  (result.verdict, ⟨result.anchors⟩)

theorem queueStep_eq (I : RV.Interval) (st : SinceQueueState) (t : ℚ) (theta eta : Bool) :
    queueStep I st t theta eta = SinceQueue.step I st t theta eta := by
  obtain ⟨ha, hv⟩ := scanQueue_eq (fun a => upperOkQ I (t - a)) (fun a => lowerOkQ I (t - a))
    (startQueue theta eta t st.anchors)
  dsimp only [queueStep]
  rw [ha, hv]
  let input := (if theta then st.anchors else []) ++ (if eta then [t] else [])
  let anchors := input.dropWhile (fun a => !upperOkQ I (t - a))
  change _ = ((match anchors with | [] => false | a :: _ => lowerOkQ I (t - a)),
    SinceQueueState.mk anchors)
  have hi : startQueue theta eta t st.anchors = input := by
    cases theta <;> cases eta <;> simp [input, startQueue, insertAnchor, queueStart]
  rw [hi]
  dsimp only [anchors]
  generalize input.dropWhile (fun a => !upperOkQ I (t - a)) = survivors
  cases survivors <;> rfl

/-- From the invariant state of an ordered prefix, the extracted decisions
give the same verdict as the temporal witness specification. -/
theorem queueStep_correct (I : RV.Interval) (hI : I.WellFormed) (hist : List SinceEvent)
    (t : ℚ) (theta eta : Bool)
    (hm : (hist ++ [(t, theta, eta)]).Pairwise (fun a b => a.1 ≤ b.1)) :
    let events := hist ++ [(t, theta, eta)]
    (queueStep I (sinceQueueState I hist) t theta eta).1 = true ↔
      sinceSpec (historyTimes events) (historyTheta events) (historyEta events) I hist.length := by
  simpa only [queueStep_eq] using sinceQueue_run_correct I hI hist t theta eta hm

/-- When the interval contains zero, the single anchor has the FIFO
verdict and retains exactly its newest anchor. -/
theorem singleStep_refines_queue (I : RV.Interval) (h0 : I.Contains (0 : ℝ))
    (q : SinceQueueState) (s : SingleAnchorState) (t : ℚ) (theta eta : Bool)
    (hs : s = q.anchors.getLast?) (hm : q.anchors.Pairwise (· ≤ ·))
    (ht : ∀ a ∈ q.anchors, a ≤ t) :
    (singleStep I s t theta eta).1 = (queueStep I q t theta eta).1 ∧
      (singleStep I s t theta eta).2 = (queueStep I q t theta eta).2.anchors.getLast? := by
  simpa only [singleStep_eq, queueStep_eq] using singleAnchor_correct I h0 q s t theta eta hs hm ht

/-- Count every scan decision, including the final one that returns a
verdict. Guard and insertion decisions are accounted for separately. -/
def queueScanCalls (I : RV.Interval) (st : SinceQueueState) (event : SinceEvent) : Nat :=
  let (t, theta, eta) := event
  (scanQueue (fun a => upperOkQ I (t - a)) (fun a => lowerOkQ I (t - a))
    (startQueue theta eta t st.anchors)).calls

private theorem queueScanCalls_potential (I : RV.Interval) (st : SinceQueueState)
    (t : ℚ) (theta eta : Bool) :
    queueScanCalls I st (t, theta, eta) + (queueStep I st t theta eta).2.anchors.length ≤
      st.anchors.length + 2 := by
  have hc := scanQueue_calls (fun a => upperOkQ I (t - a)) (fun a => lowerOkQ I (t - a))
    (startQueue theta eta t st.anchors)
  change queueScanCalls I st (t, theta, eta) + (queueStep I st t theta eta).2.anchors.length = _ at hc
  rw [hc]
  cases theta <;> cases eta <;> simp [startQueue, insertAnchor, queueStart]

/-- Count the scan decisions for a run with the state carried between events. -/
def queueRunScanCalls (I : RV.Interval) (st : SinceQueueState) : List SinceEvent → Nat
  | [] => 0
  | (t, theta, eta) :: rest =>
    queueScanCalls I st (t, theta, eta) + queueRunScanCalls I (queueStep I st t theta eta).2 rest

theorem queueRunScanCalls_le (I : RV.Interval) (st : SinceQueueState) (hist : List SinceEvent) :
    queueRunScanCalls I st hist ≤ st.anchors.length + 2 * hist.length := by
  induction hist generalizing st with
  | nil => simp [queueRunScanCalls]
  | cons event rest ih =>
    obtain ⟨t, theta, eta⟩ := event
    have hs := queueScanCalls_potential I st t theta eta
    have hr := ih (queueStep I st t theta eta).2
    simp only [queueRunScanCalls, List.length_cons]
    omega

theorem queueRunScanCalls_empty_le (I : RV.Interval) (hist : List SinceEvent) :
    queueRunScanCalls I SinceQueue.empty hist ≤ 2 * hist.length := by
  simpa [SinceQueue.empty] using queueRunScanCalls_le I SinceQueue.empty hist

end PeregrineExperiment

#print axioms PeregrineExperiment.singleStep_eq
#print axioms PeregrineExperiment.queueStep_eq
#print axioms PeregrineExperiment.queueStep_correct
#print axioms PeregrineExperiment.singleStep_refines_queue
#print axioms PeregrineExperiment.queueRunScanCalls_empty_le
