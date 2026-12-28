import Host.Interface

/-!
# Promise jobs with their causes

A promise job runs because of two things: the code that settled the promise and the code that
registered the reaction (spec 014 FR4, FR6). ECMA-262 has a place for both. HostEnqueuePromiseJob
runs when the promise settles, so the queue keeps the cause of the code running then.
HostMakeJobCallback runs when the reaction is registered, and its record has a [[HostDefined]] field
“reserved for use by hosts” (§9.5.1), so that field keeps the cause of the code running then.
HostCallJobCallback joins the two before it calls the function.

Every environment builds its job queue from the definitions here, whatever else its state holds.
-/

namespace Host

open Ecma

/-- A promise job that has not run yet. -/
structure PendingJob (M : Model) where
  /-- the Job Abstract Closure -/
  job   : Value M
  /-- a Realm Record or *null* -/
  realm : Value M
  /-- the cause of the code that enqueued it, which is the code that settled the promise -/
  cause : CauseId

namespace Jobs
variable {M : Model} {State : Type}

/-- A cause as a value of the algorithms. -/
def causeValue (c : CauseId) : Value M := .math (.int c)

/-- The cause a value holds; `none` when it is not one. -/
def cause? : Value M → Option CauseId
  | .math (.int (.ofNat c)) => some c
  | _ => none

@[simp] theorem cause?_causeValue (c : CauseId) : cause? (causeValue (M := M) c) = some c := rfl

/-- The queue after HostEnqueuePromiseJob: the job is last, and remembers why it was enqueued. -/
def enqueue (l : Ledger) (queue : List (PendingJob M)) (job realm : Value M) : List (PendingJob M) :=
  queue ++ [⟨job, realm, l.current⟩]

/-- Take the first job; the code that runs from here on runs because of what enqueued it. -/
def dequeue (l : Ledger) : List (PendingJob M) → Option (PendingJob M × Ledger × List (PendingJob M))
  | [] => none
  | job :: queue => some (job, l.enter job.cause, queue)

/-- HostMakeJobCallback that keeps the cause of the code that registers the callback. -/
def makeJobCallback (ledger : State → Ledger) (callback : Value M) : Op M State := fun _ σ s =>
  let (r, σ) := M.alloc σ n%"JobCallback Record"
    [(n%"Callback", callback), (n%"HostDefined", causeValue (ledger s).current)]
  .value (.record r) σ s

/-- HostCallJobCallback that runs the callback because of both contributors. -/
def callJobCallback (ledger : State → Ledger) (setLedger : State → Ledger → State)
    (jobCallback V argumentsList : Value M) : Op M State := fun _ σ s =>
  match jobCallback with
  | .record r =>
    match cause? (M.field σ r n%"HostDefined") with
    | some registered =>
      match Nat.blt registered (ledger s).causes.next with
      | true => .call n%"Call" [M.field σ r n%"Callback", V, argumentsList] σ
          (setLedger s ((ledger s).begin .promiseJob [(ledger s).current, registered]))
      | false => .stop (.stuck n%"HostCallJobCallback" 0 n%"[[HostDefined]] is not a cause")
    | none => .stop (.stuck n%"HostCallJobCallback" 0 n%"[[HostDefined]] is not a cause")
  | _ => .stop (.stuck n%"HostCallJobCallback" 0 n%"not a JobCallback Record")

/-- spec 014 FR2, §9.5.2: the record's [[Callback]] is the callback. -/
theorem makeJobCallback_returns (ledger : State → Ledger) (callback : Value M) (step : Nat)
    (σ : M.Store) (s : State) {v : Value M} {σ' : M.Store} {s' : State}
    (h : makeJobCallback ledger callback step σ s = .value v σ' s') :
    ∃ r, v = .record r ∧ M.field σ' r n%"Callback" = callback := by
  simp only [makeJobCallback, HostAnswer.value.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨_, rfl, ?_⟩
  have := M.laws.alloc_contents σ n%"JobCallback Record"
    [(n%"Callback", callback), (n%"HostDefined", causeValue (ledger s).current)]
    (M.alloc σ n%"JobCallback Record"
      [(n%"Callback", callback), (n%"HostDefined", causeValue (ledger s).current)]).1
  simp only [↓reduceIte] at this
  exact congrFun (congrArg Contents.field this) n%"Callback"

/-- spec 014 FR2, §9.5.3: the callback is called with the arguments it was given, and its result is
the hook's result. -/
theorem callJobCallback_calls (ledger : State → Ledger) (setLedger : State → Ledger → State) (r : Ref)
    (V args : Value M) (step : Nat) (σ : M.Store) (s s' : State)
    (h : Leads s' (callJobCallback ledger setLedger (.record r) V args step σ s)) :
    ∃ σ', callJobCallback ledger setLedger (.record r) V args step σ s =
      .call n%"Call" [M.field σ r n%"Callback", V, args] σ' s' := by
  simp only [callJobCallback] at h ⊢
  split at h
  · split at h
    · exact ⟨σ, by simp only [Leads] at h; rw [h]⟩
    · exact h.elim
  · exact h.elim

/-- What the hook does to the state: the running code's cause becomes the join of the two contributors,
both of which exist. -/
theorem callJobCallback_leads {ledger : State → Ledger} {setLedger : State → Ledger → State}
    {jobCallback V args : Value M} {step : Nat} {σ : M.Store} {s s' : State}
    (h : Leads s' (callJobCallback ledger setLedger jobCallback V args step σ s)) :
    ∃ registered, registered < (ledger s).causes.next ∧
      s' = setLedger s ((ledger s).begin .promiseJob [(ledger s).current, registered]) := by
  unfold callJobCallback at h
  split at h
  · split at h
    · next registered _ =>
      split at h
      · next hr => exact ⟨registered, Nat.blt_eq.mp hr, h⟩
      · exact h.elim
    · exact h.elim
  · exact h.elim

/-- The hook takes no choice. -/
theorem callJobCallback_not_choose {ledger : State → Ledger} {setLedger : State → Ledger → State}
    {jobCallback V args : Value M} {step : Nat} {σ : M.Store} {s : State} {answer} :
    callJobCallback ledger setLedger jobCallback V args step σ s ≠ .choose answer := by
  unfold callJobCallback
  repeat' split
  all_goals simp

/-- spec 014 FR6: while a promise callback runs, its cause has as ancestors both the code that
settled the promise and the code that registered the reaction, and everything those follow from. -/
theorem callback_has_both_causes {l : Ledger} {registered b : CauseId}
    (hb : causedBy l.causes l.current b ∨ causedBy l.causes registered b) :
    let l' := l.begin .promiseJob [l.current, registered]
    causedBy l'.causes l'.current b := by
  intro l'
  -- the older causes keep their ancestors
  have old : ∀ {a : CauseId}, causedBy l.causes a b → causedBy l'.causes a b := by
    intro a ha
    induction ha with
    | refl => exact .refl _
    | parent hrow hid hp _ ih => exact .parent (.tail _ hrow) hid hp (ih hb)
  have hrow : (⟨⟨l.causes.next, .promiseJob, [l.current, registered]⟩, _⟩ : CauseRow) ∈
      l'.causes.rows := .head _
  rcases hb with hb | hb
  · exact .parent hrow rfl (.head _) (old hb)
  · exact .parent hrow rfl (.tail _ (.head _)) (old hb)

end Jobs
end Host
