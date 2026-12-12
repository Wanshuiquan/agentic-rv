/-- Decision for a monitor whose state is at most one anchor. -/
inductive AnchorAction where
  | discard
  | retain
  | replace

/-- Decide whether to retain the old anchor, replace it with the current
timestamp, or drop it. The two liveness flags are upper-endpoint checks.
Only the check for the selected candidate matters. -/
def singleAction (theta eta oldPresent oldAlive newAlive : Bool) : AnchorAction :=
  let oldAction := Bool.casesOn theta .discard
    (Bool.casesOn oldPresent .discard (Bool.casesOn oldAlive .discard .retain))
  let newAction := Bool.casesOn newAlive .discard .replace
  Bool.casesOn eta oldAction newAction

inductive QueueAction where
  | clear
  | push
  | scan
  | pop
  | finishFalse
  | finishTrue

/-- If the queue is cleared, resume the insertion phase with
`queueStart true eta`. After a push, proceed to the scan. -/
def queueStart (theta eta : Bool) : QueueAction :=
  Bool.casesOn theta .clear (Bool.casesOn eta .scan .push)

/-- Decide one iteration of the scan. `present` indicates whether the front
exists. `upperOk` and `lowerOk` apply to the age of that front. -/
def queueNext (present upperOk lowerOk : Bool) : QueueAction :=
  Bool.casesOn present .finishFalse
    (Bool.casesOn upperOk .pop (Bool.casesOn lowerOk .finishFalse .finishTrue))
