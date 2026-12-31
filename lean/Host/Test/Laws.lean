import Host.Test.State

/-!
# The test host keeps ECMA-262's requirements

`TestHost.hostLaws` (spec 014 FR2): jobs are first in, first out, callbacks are called with what they
were given, and the ledger only grows. Each operation is shown to be `Good` once; the laws follow for
every call the machine makes. `agents` is what a cluster needs to know of this host (spec 013 FR6).
-/

namespace Host.Test
open Ecma

variable {M : Model}

/-- What is true of every state a run reaches: the ledger is well formed and has every cause that the host remembers, and a
critical section has one agent at most (§25.4.2). -/
structure State.Valid (s : State M) : Prop where
  ledger : s.ledger.WF
  jobs : ∀ j ∈ s.jobs, j.cause < s.ledger.causes.next
  resting : ∀ r ∈ s.resting, r.cause < s.ledger.causes.next ∧ ∀ j ∈ r.jobs, j.cause < s.ledger.causes.next
  tasks : ∀ t ∈ s.tasks, t.2.cause < s.ledger.causes.next
  timers : ∀ t ∈ s.timers, t.job.cause < s.ledger.causes.next
  mail : ∀ m ∈ s.mail, m.cause < s.ledger.causes.next
  waiting : s.waiting.Exclusive

/-- Only the ledger is another one, and it still has every cause that it had. -/
theorem State.Valid.withLedger {s : State M} (hv : s.Valid) {l : Ledger} (hl : l.WF)
    (hn : s.ledger.causes.next ≤ l.causes.next) : ({ s with ledger := l } : State M).Valid where
  ledger := hl
  jobs j hj := Nat.lt_of_lt_of_le (hv.jobs j hj) hn
  resting r hr := ⟨Nat.lt_of_lt_of_le (hv.resting r hr).1 hn, fun j hj => Nat.lt_of_lt_of_le ((hv.resting r hr).2 j hj) hn⟩
  tasks t ht := Nat.lt_of_lt_of_le (hv.tasks t ht) hn
  timers t ht := Nat.lt_of_lt_of_le (hv.timers t ht) hn
  mail m hm := Nat.lt_of_lt_of_le (hv.mail m hm) hn
  waiting := hv.waiting

/-- What one operation can have made of a state. -/
structure Follows (s s' : State M) : Prop where
  valid : s.Valid → s'.Valid
  /-- It only adds to the ledger. -/
  grows : s.ledger.Grows s'.ledger
  /-- Jobs join the queue at its end and leave it at its front. -/
  fifo : s'.jobs = s.jobs ∨ (∃ job, s'.jobs = s.jobs ++ [job]) ∨ ∃ job, s.jobs = job :: s'.jobs
  /-- The same agent runs. -/
  running : s'.running = s.running
  /-- The clock does not go back. -/
  clock : s.waiting.now ≤ s'.waiting.now
  /-- A WaiterList Record is found where it was. -/
  found : ∀ b j wl, Waiting.find b j s.waiting.lists = some wl → Waiting.find b j s'.waiting.lists = some wl

theorem Follows.refl (s : State M) : Follows s s := ⟨id, .refl _, .inl rfl, rfl, Nat.le_refl _, fun _ _ _ => id⟩

/-- An operation that touches neither the ledger, nor the promise jobs, nor what the agents wait for. -/
theorem Follows.keep {s s' : State M} (hv : s.Valid → s'.Valid) (hl : s'.ledger = s.ledger) (hj : s'.jobs = s.jobs)
    (hr : s'.running = s.running) (hw : s'.waiting = s.waiting) : Follows s s' :=
  ⟨hv, hl ▸ .refl _, .inl hj, hr, hw ▸ Nat.le_refl _, hw ▸ fun _ _ _ => id⟩

/-- An operation that only adds to the ledger, or goes on because of another cause. -/
theorem Follows.ledger {s : State M} {l : Ledger} (hw : s.Valid → l.WF) (hg : s.ledger.Grows l) :
    Follows s { s with ledger := l } :=
  ⟨fun hv => hv.withLedger (hw hv) hg.next, hg, .inl rfl, rfl, Nat.le_refl _, fun _ _ _ => id⟩

/-- What a choice does: it is the result of the read that the agent is waiting for, a time that is not before the last one, or
a random number, which changes nothing. -/
def Takes (s s' : State M) : Choice → Prop
  | .io read _ => (∃ path, s.reading = some (read, path)) ∧ s'.reading = none
  | .now ns => s.waiting.now ≤ ns ∧ s'.waiting.now = ns
  | .random _ | .collect _ => s' = s
  | _ => False

/-- What every answer of the test host keeps to, when it is in the state `s`. It asks for a choice only when the agent needs
one, and allows exactly those that are what it needs. -/
structure Fine (s : State M) (n : Need) (a : HostAnswer M (State M) Choice) : Prop where
  follows : ∀ s', Leads s' a → Follows s s'
  choice : ∀ answer, a = .choose answer → ∀ ch v σ' s', answer ch = some (v, σ', s') → Takes s s' ch
  exact_ : ∀ answer, a = .choose answer → ∀ ch, (answer ch).isSome = n.allows s ch

theorem Fine.value {s s' : State M} {n : Need} {v : Value M} {σ : M.Store} (h : Follows s s') : Fine s n (.value v σ s') :=
  ⟨fun _ hl => (by cases hl; exact h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Fine.same {s : State M} {n : Need} {v : Value M} {σ : M.Store} : Fine s n (.value v σ s) := .value (.refl s)

/-- It goes on as an algorithm of the program, in the same state. -/
theorem Fine.call {s : State M} {n : Need} {alg : AlgId} {args : List (Value M)} {σ : M.Store} : Fine s n (.call alg args σ s) :=
  ⟨fun _ hl => (by cases hl; exact .refl s), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Fine.stop {s : State M} {n : Need} {why : Stop} : Fine s n (.stop why) :=
  ⟨fun _ hl => hl.elim, fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Fine.choose {s : State M} {n : Need} {allowed : Choice → Bool} {use : Choice → Value M × M.Store × State M}
    (hn : ∀ ch, allowed ch = n.allows s ch)
    (h : ∀ ch, allowed ch = true → Follows s (use ch).2.2 ∧ Takes s (use ch).2.2 ch) :
    Fine s n (.choose (Host.choose allowed use)) := by
  refine ⟨fun s' ⟨ch, v, σ', ha⟩ => ?_, fun _ he ch v σ' s' ha => ?_, fun _ he ch => ?_⟩
  · obtain ⟨h₁, h₂⟩ := choose_valid.mp ha
    have := (h ch h₁).1; rw [h₂] at this; exact this
  · cases he
    obtain ⟨h₁, h₂⟩ := choose_valid.mp ha
    have := (h ch h₁).2; rw [h₂] at this; exact this
  · cases he
    rw [← hn]
    unfold Host.choose
    cases allowed ch <;> rfl

theorem allows_others (s : State M) (ch : Choice) : Need.others.allows s ch = false := by cases ch <;> rfl

/-- An agent that waits for another one. -/
theorem Fine.wait {s : State M} {step : Nat} {σ : M.Store} : Fine s .others (Op.wait step σ s) :=
  ⟨fun _ ⟨_, _, _, h⟩ => (by cases h), fun _ he _ _ _ _ h => (by cases he; cases h),
    fun _ he ch => (by cases he; exact (allows_others s ch).symm)⟩

/-- What every operation of the test host keeps to; `need` says what an agent that calls it needs. -/
def Good (need : M.Store → State M → Need) (f : Op M (State M)) : Prop := ∀ step σ s, Fine s (need σ s) (f step σ s)

/-- What an agent needs that calls an operation which asks for a choice only while it waits for another one. -/
abbrev waits : M.Store → State M → Need := fun _ _ => .others

/-! ## The operations of the first agent and of every other -/

theorem good_printLine (text : Value M) : Good waits (printLine text) := fun step σ s => by
  unfold printLine
  split
  · exact .value (.ledger (fun hv => hv.ledger.log _ _) (Ledger.grows_log _ _ _))
  · exact .stop

theorem good_reportError (error : Value M) : Good waits (reportError error) := fun _ _ _ =>
  .value (.ledger (fun hv => hv.ledger.report _ _ _ _) (Ledger.grows_report _ _ _ _ _))

theorem good_takeJob : Good (M := M) waits takeJob := fun step σ s => by
  unfold takeJob
  split
  · next job ledger jobs hd =>
    cases hj : s.jobs with
    | nil => rw [hj] at hd; cases hd
    | cons j js =>
      rw [hj] at hd
      simp only [Jobs.dequeue, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl, rfl⟩ := hd
      refine .value ⟨fun hv => ?_, Ledger.grows_enter _ _, .inr (.inr ⟨j, hj⟩), rfl, Nat.le_refl _, fun _ _ _ => id⟩
      exact { hv.withLedger (hv.ledger.enter (hv.jobs j (by rw [hj]; exact .head _))) (Nat.le_refl _) with
        jobs := fun u hu => hv.jobs u (by rw [hj]; exact .tail _ hu) }
  · exact .stop

theorem good_schedulePromiseJob (job realm scriptOrModule : Value M) {n} : Good n (schedulePromiseJob job realm scriptOrModule) := fun _ _ s =>
  .value ⟨fun hv => { hv with
    jobs := fun j hj => by
      rcases List.mem_append.mp hj with hj | hj
      · exact hv.jobs j hj
      · obtain rfl := List.mem_singleton.mp hj; exact hv.ledger.current }, .refl _, .inr (.inl ⟨_, rfl⟩), rfl, Nat.le_refl _, fun _ _ _ => id⟩

theorem good_makeJobCallback (callback : Value M) {n} : Good n (Jobs.makeJobCallback State.ledger callback) := fun _ _ _ => .same

theorem good_callJobCallback (jobCallback V args : Value M) {n} :
    Good n (Jobs.callJobCallback State.ledger State.setLedger jobCallback V args) := fun _ _ s =>
  ⟨fun s' hl => by
    obtain ⟨registered, hr, rfl⟩ := Jobs.callJobCallback_leads hl
    refine .ledger (fun hv => hv.ledger.begin _ fun p hp => ?_) (Ledger.grows_begin _ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hv.ledger.current
    · exact hr, fun _ h => absurd h Jobs.callJobCallback_not_choose, fun _ h => absurd h Jobs.callJobCallback_not_choose⟩

theorem good_resolveSpecifier (base specifier : Value M) : Good waits (resolveSpecifier base specifier) := fun step σ s => by
  unfold resolveSpecifier
  split
  · exact .same
  · exact .same
  · exact .stop

theorem good_startRead (path : Value M) : Good waits (startRead path) := fun step σ s => by
  unfold startRead
  split
  · exact .value (.keep (fun hv => { hv with }) rfl rfl rfl rfl)
  · exact .stop

/-- The file's text changes nothing but that the agent does not wait for it any more. -/
theorem good_finishRead (read : Value M) : Good (fun _ => needOfRead) (finishRead read) := fun _ _ s => by
  refine .choose (fun ch => ?_) fun ch hr => ⟨.keep (fun hv => { hv with }) rfl rfl rfl rfl, ?_⟩
  · show isResult s ch = (needOfRead s).allows s ch
    unfold needOfRead isResult
    cases ch <;> cases s.reading <;> rfl
  · unfold isResult at hr
    split at hr
    · next n result =>
      cases hp : s.reading with
      | none => rw [hp] at hr; cases hr
      | some r =>
        obtain ⟨m, path⟩ := r
        rw [hp] at hr
        obtain rfl := Nat.eq_of_beq_eq_true hr
        exact ⟨⟨path, hp⟩, rfl⟩
    · cases hr

theorem good_random : Good (M := M) (fun _ _ => .random) random := fun _ _ s => by
  refine .choose (fun ch => by cases ch <;> rfl) fun ch hr => ⟨.refl _, ?_⟩
  unfold isRandom at hr
  split at hr
  · rfl
  · cases hr

theorem good_hostReferences (isRequested : Value M) : Good waits (hostReferences State.values isRequested) := fun step σ s => by
  unfold hostReferences
  split
  · exact .same
  · exact .same
  · exact .stop

theorem good_garbageToTake (garbage : Value M) : Good (fun σ _ => .garbage (addressesIn σ garbage)) (garbageToTake garbage) :=
  fun step σ s => by
    unfold garbageToTake
    split
    · refine .choose (fun ch => by cases ch <;> rfl) fun ch hc => ⟨.refl _, ?_⟩
      unfold isCollection at hc
      split at hc
      · rfl
      · cases hc
    · exact .stop

/-! ## Waiting -/

/-- An operation that changes no more than the `Waiting`. -/
theorem follows_waiting {f : Op M (State M)} (h : Waiting.Does waitingIn f fun _ => Waiting.Keeps) {step : Nat} {σ : M.Store}
    {s s' : State M} (hl : Leads s' (f step σ s)) : Follows s s' := by
  rcases h step σ s s' hl with rfl | ⟨w, rfl, hk⟩
  · exact .refl _
  · exact ⟨fun hv => { hv with waiting := hk.exclusive hv.waiting }, .refl _, .inl rfl, rfl, hk.clock, hk.found⟩

/-- An operation that changes no more than the `Waiting`, and is fine where it asks for a choice. -/
theorem Fine.waiting {f : Op M (State M)} (h : Waiting.Does waitingIn f fun _ => Waiting.Keeps) {step : Nat} {σ : M.Store}
    {s : State M} {n : Need} (hc : ∀ answer, f step σ s = .choose answer → Fine s n (.choose answer)) :
    Fine s n (f step σ s) :=
  ⟨fun _ => follows_waiting h, fun answer ha => (hc answer ha).choice answer rfl, fun answer ha => (hc answer ha).exact_ answer rfl⟩

theorem good_goOnFrom (t : Nat) (value : Nat → Value M) : Good (fun _ _ => .time t) (Waiting.goOnFrom waitingIn t value) :=
  fun step σ s => by
    refine .choose (fun ch => by cases ch <;> rfl) fun ch h => ⟨?_, ?_⟩
    · exact follows_waiting (step := step) (σ := σ) (Waiting.goOnFrom_keeps waitingIn t value)
        ⟨ch, _, _, choose_valid.mpr ⟨h, rfl⟩⟩
    · cases ch with
      | now ns =>
        have h : Nat.max t s.waiting.now ≤ ns := Nat.le_of_ble_eq_true h
        exact ⟨Nat.le_trans (Nat.le_max_right _ _) h, rfl⟩
      | _ => cases h

theorem good_readClock (value : Nat → Value M) : Good (fun _ _ => .time 0) (Waiting.readClock waitingIn value) :=
  good_goOnFrom _ _

theorem good_currentTime : Good (M := M) (fun _ _ => .time 0) (Waiting.currentTime waitingIn) := good_readClock _

theorem good_currentTimeInNanoseconds :
    Good (M := M) (fun _ _ => .time 0) (Waiting.currentTimeInNanoseconds waitingIn) := good_readClock _

theorem good_waitUntil (time : Math) : Good (M := M) (fun _ _ => needOfTime time) (Waiting.waitUntil waitingIn time) :=
  fun step σ s => by
    unfold Waiting.waitUntil needOfTime
    cases Waiting.nanoseconds time with
    | some t => exact good_goOnFrom _ _ _ _ _
    | none => exact .wait

theorem good_waiterList (block i : Value M) : Good waits (Waiting.waiterList waitingIn block i) := fun step σ s =>
  .waiting (Waiting.waiterList_keeps _ _ _) fun answer h => by
    unfold Waiting.waiterList at h
    repeat' split at h
    all_goals cases h

theorem good_enterCriticalSection (WL : Value M) : Good waits (Waiting.enterCriticalSection waitingIn WL) := fun step σ s =>
  .waiting (Waiting.enterCriticalSection_keeps _ _) fun answer h => by
    unfold Waiting.enterCriticalSection at h
    split at h
    · split at h
      · cases h
      · cases h; exact .wait (step := step) (σ := σ)
    · cases h

theorem good_leaveCriticalSection (WL : Value M) : Good waits (Waiting.leaveCriticalSection waitingIn WL) := fun step σ s =>
  .waiting (Waiting.leaveCriticalSection_keeps _ _) fun answer h => by
    unfold Waiting.leaveCriticalSection at h
    split at h <;> cases h

theorem good_isInCriticalSection (WL : Option (Value M)) : Good waits (Waiting.isInCriticalSection waitingIn WL) :=
  fun step σ s => .waiting (Waiting.isInCriticalSection_keeps _ _) fun answer h => by
    unfold Waiting.isInCriticalSection at h
    repeat' split at h
    all_goals cases h

theorem good_suspendAgent (time : Value M) : Good (fun _ _ => needOfArgument time) (Waiting.suspendAgent waitingIn time) :=
  fun step σ s => .waiting (Waiting.suspendAgent_keeps _ _) fun answer h => by
    unfold Waiting.suspendAgent at h
    split at h
    · cases h
    · rw [← h]; exact good_waitUntil _ _ _ _
    · cases h

theorem good_wakeAgent (signifier : Value M) : Good waits (Waiting.wakeAgent waitingIn signifier) := fun step σ s =>
  .waiting (Waiting.wakeAgent_keeps _ _) fun answer h => by
    unfold Waiting.wakeAgent at h
    split at h <;> cases h

/-! ## `$262.agent` -/

theorem good_startAgent (AR sourceText path : Value M) : Good waits (startAgent AR sourceText path) := fun step σ s => by
  unfold startAgent
  split
  · refine .value ⟨fun hv => ?_, Ledger.grows_spawn _ _ _, .inl rfl, rfl, Nat.le_refl _, fun _ _ _ => id⟩
    have hv' := hv.withLedger (hv.ledger.spawn .task fun p hp => by
      obtain rfl := List.mem_singleton.mp hp; exact hv.ledger.current) (Nat.le_succ _)
    refine { hv' with resting := fun r hr => ?_ }
    rcases List.mem_append.mp hr with hr | hr
    · exact hv'.resting r hr
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨Nat.lt_succ_self _, fun j hj => by cases hj⟩
  · exact .stop

theorem good_awaitThat (ready : State M → Bool) : Good waits (awaitThat ready) := fun step σ s => by
  unfold awaitThat
  split
  · exact .same
  · exact .wait

theorem good_awaitAgent (agent : Value M) : Good waits (awaitAgent agent) := fun step σ s => by
  unfold awaitAgent
  split
  · exact good_awaitThat _ _ _ _
  · exact .stop

theorem good_begin (AR : Value M) : Good waits (begin AR) := fun step σ s => by
  unfold begin
  split
  · exact .value (.keep (fun hv => { hv with }) rfl rfl rfl rfl)
  · exact .stop

theorem good_leave : Good (M := M) waits leave := fun _ _ _ =>
  .value (.keep (fun hv => { hv with mail := fun m hm => hv.mail m (List.mem_filter.mp hm).1 }) rfl rfl rfl rfl)

theorem good_broadcast (AR buffer value : Value M) : Good waits (broadcast AR buffer value) := fun step σ s => by
  unfold broadcast
  split
  · exact .value (.keep (fun hv => { hv with
      mail := fun m hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hv.mail m hm
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; exact hv.ledger.current }) rfl rfl rfl rfl)
  · exact .stop

theorem takeFirst_mem {α : Type} {p : α → Bool} {l : List α} {a : α} {as : List α} (h : takeFirst p l = some (a, as)) :
    a ∈ l ∧ ∀ b ∈ as, b ∈ l := by
  induction l generalizing as with
  | nil => cases h
  | cons b l ih =>
    unfold takeFirst at h
    split at h
    · cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    · obtain ⟨⟨c, cs⟩, hc, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨ha, hs⟩ := ih hc
      exact ⟨.tail _ ha, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact .head _
        · exact .tail _ (hs b hb)⟩

theorem good_retrieve (AR : Value M) : Good waits (retrieve AR) := fun step σ s => by
  unfold retrieve
  split
  · exact .stop
  · next events m mail _ hm =>
    obtain ⟨hm, hs⟩ := takeFirst_mem hm
    refine .value ⟨fun hv => ?_, Ledger.grows_begin _ _ _, .inl rfl, rfl, Nat.le_refl _, fun _ _ _ => id⟩
    have hv' := hv.withLedger (hv.ledger.begin (.message 0) (parents := [s.ledger.current, m.cause]) fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hv.ledger.current
      · exact hv.mail m hm) (Nat.le_succ _)
    exact { hv' with mail := fun u hu => hv'.mail u (hs u hu) }
  · exact .wait

theorem good_report (AR text : Value M) : Good waits (report AR text) := fun step σ s => by
  unfold report
  split
  · exact .value (.keep (fun hv => { hv with }) rfl rfl rfl rfl)
  · exact .stop

theorem good_takeReport (AR : Value M) : Good waits (takeReport AR) := fun step σ s => by
  unfold takeReport
  split
  · exact .same
  · exact .value (.keep (fun hv => { hv with }) rfl rfl rfl rfl)
  · exact .stop

theorem good_monotonicNow : Good (M := M) (fun _ _ => .time 0) monotonicNow := good_readClock _

theorem good_timeAfter (milliseconds : Value M) : Good (fun _ _ => .time 0) (timeAfter milliseconds) := fun step σ s => by
  unfold timeAfter
  split
  · exact good_readClock _ _ _ _
  · exact .stop

theorem good_sleepUntil (time : Value M) : Good (fun _ _ => needOfArgument time) (sleepUntil time) := fun step σ s => by
  unfold sleepUntil
  split
  · exact good_waitUntil _ _ _ _
  · exact .stop

/-! ## Jobs that are no promise jobs -/

theorem good_enqueueGenericJob (job realm : Value M) {n} : Good n (enqueueGenericJob job realm) := fun step σ s => by
  unfold enqueueGenericJob
  split
  · exact .value (.keep (fun hv => { hv with
      tasks := fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact hv.tasks t ht
        · obtain rfl := List.mem_singleton.mp ht; exact hv.ledger.current }) rfl rfl rfl rfl)
  · exact .stop

theorem good_enqueueTimeoutJob (job realm milliseconds : Value M) {n} : Good n (enqueueTimeoutJob job realm milliseconds) :=
  fun step σ s => by
    unfold enqueueTimeoutJob
    split
    · split
      · exact .value (.keep (fun hv => { hv with
          timers := fun t ht => by
            rcases List.mem_append.mp ht with ht | ht
            · exact hv.timers t ht
            · obtain rfl := List.mem_singleton.mp ht; exact hv.ledger.current }) rfl rfl rfl rfl)
      · exact .stop
    · exact .stop

theorem firstDue_mem {k : Nat} {l : List (Timer M)} {t : Timer M} (h : firstDue k l = some t) : t ∈ l := by
  induction l generalizing t with
  | nil => cases h
  | cons u l ih =>
    unfold firstDue at h
    split at h
    · next hu =>
      split at h
      · cases h; exact .tail _ (ih hu)
      · cases h; exact .head _
    · cases h; exact .head _
    · exact .tail _ (ih h)

theorem good_takeTask : Good (M := M) (fun _ => needOfTask) takeTask := fun step σ s => by
  unfold takeTask
  split
  · next k job tasks ht =>
    obtain ⟨ht, hs⟩ := takeFirst_mem ht
    refine .value ⟨fun hv => ?_, Ledger.grows_enter _ _, .inl rfl, rfl, Nat.le_refl _, fun _ _ _ => id⟩
    exact { hv.withLedger (hv.ledger.enter (hv.tasks _ ht)) (Nat.le_refl _) with tasks := fun u hu => hv.tasks u (hs u hu) }
  · show Fine s (needOfTask s) _
    unfold needOfTask
    split
    · next t ht =>
      have ht := firstDue_mem ht
      cases jobRecord t.job σ with | mk r σ => ?_
      refine .choose (fun ch => by cases ch <;> rfl) fun ch h => ?_
      cases ch with
      | now ns =>
        have h : Nat.max t.due s.waiting.now ≤ ns := Nat.le_of_ble_eq_true h
        have h := Nat.le_trans (Nat.le_max_right _ _) h
        refine ⟨⟨fun hv => ?_, Ledger.grows_begin _ _ _, .inl rfl, rfl, h, fun _ _ _ => id⟩, h, rfl⟩
        have hv' := hv.withLedger (hv.ledger.begin (.timer t.id) (parents := [t.job.cause]) fun p hp => by
          obtain rfl := List.mem_singleton.mp hp; exact hv.timers t ht) (Nat.le_succ _)
        exact { hv' with timers := fun u hu => hv'.timers u (List.mem_filter.mp hu).1, waiting := hv.waiting }
      | _ => cases h
    · exact .wait

/-! ## Every operation -/

/-- What each operation keeps to, the one with a name does. -/
theorem good_named {alg : AlgId} {as : List (Name × Atom M)} (h : ∀ p ∈ as, Good p.2.need p.2.op) {a : Atom M}
    (ha : named alg as = some a) : Good a.need a.op := by
  induction as with
  | nil => cases ha
  | cons p as ih =>
    unfold named at ha
    split at ha
    · cases ha; exact h _ (.head _)
    · exact ih (fun q hq => h q (.tail _ hq)) ha

/-- For a table that is written down, that is one fact for each of its operations. -/
def EachGood : List (Name × Atom M) → Prop
  | [] => True
  | (_, a) :: as => Good a.need a.op ∧ EachGood as

theorem EachGood.all {as : List (Name × Atom M)} (h : EachGood as) : ∀ p ∈ as, Good p.2.need p.2.op := by
  induction as with
  | nil => exact fun _ hp => nomatch hp
  | cons p as ih => exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

theorem good_ofEveryProgram (args : List (Value M)) : EachGood (ofEveryProgram args) := by
  unfold ofEveryProgram
  split
  · exact ⟨good_currentTime, good_currentTimeInNanoseconds, good_random, good_isInCriticalSection none, fun _ _ _ => .same,
      fun _ _ _ => .same, trivial⟩
  · exact ⟨good_enterCriticalSection _, good_leaveCriticalSection _, good_isInCriticalSection (some _), good_suspendAgent _,
      good_wakeAgent _, good_hostReferences _, good_garbageToTake _, trivial⟩
  · exact ⟨good_waiterList _ _, trivial⟩
  · trivial

theorem good_ofTestHost (args : List (Value M)) : EachGood (ofTestHost args) := by
  unfold ofTestHost
  split
  · exact ⟨fun _ _ _ => .same, good_takeJob, fun _ _ _ => .same, fun _ _ _ => .same, good_takeTask, fun _ _ _ => .same,
      good_leave, good_awaitThat _, good_monotonicNow, trivial⟩
  · next a =>
    exact ⟨good_printLine a, good_reportError a, good_startRead a, good_finishRead a, good_awaitAgent a, good_begin a,
      good_retrieve a, good_takeReport a, good_timeAfter a, good_sleepUntil a, trivial⟩
  · exact ⟨good_resolveSpecifier _ _, good_report _ _, trivial⟩
  · exact ⟨good_schedulePromiseJob _ _ _, good_startAgent _ _ _, good_broadcast _ _ _, trivial⟩
  · trivial

theorem good_atom {alg : AlgId} {args : List (Value M)} {a : Atom M} (h : atom? alg args = some a) : Good a.need a.op := by
  unfold atom? at h
  split at h
  · next hg => cases h; exact good_named (good_ofTestHost _).all hg
  · exact good_named (good_ofEveryProgram _).all h

/-- What every operation of the test host keeps to, the hooks of ECMA-262 included: none of these asks for a choice. -/
theorem good_op (alg : AlgId) (args : List (Value M)) : Good (need alg args) ((environment M).op alg args) := by
  have pure (v : Value M) {n} : Good n (Op.pure v) := fun _ _ _ => .same
  have list (vs : List (Value M)) {n} : Good n (Op.list vs) := fun _ _ _ => .same
  have unsupported (what : Name) {n} : Good (M := M) n (.unsupported what) := fun _ _ _ => .stop
  have ofImplementation {n} : Good (M := M) n (.ofImplementation alg args) := fun _ σ _ => by
    unfold Op.ofImplementation
    split
    · exact .call
    · exact .same
    · exact .stop
    · exact .stop
  unfold Environment.op
  cases hf : (environment M).hooks.run alg args with
  | some f =>
    exact Hooks.run_induction (motive := Good _) hooks (fun _ => pure _) (fun _ => good_makeJobCallback _)
      (fun _ _ _ => good_callJobCallback _ _ _) (fun _ _ => good_enqueueGenericJob _ _)
      (fun _ _ => unsupported _) (fun _ _ _ => good_enqueueTimeoutJob _ _ _) (fun _ => unsupported _)
      (fun _ => list _) (fun _ _ => pure _) (fun _ _ _ _ => unsupported _) (list _) (fun _ _ _ _ => pure _)
      (fun _ _ _ _ _ _ _ => pure _) (fun _ => pure _) (fun _ => pure _) (fun _ _ => pure _) (fun _ _ => pure _) (fun _ _ => pure _) hf
  | none =>
    unfold need
    cases ha : atom? alg args with
    | some a =>
      have hf : (environment M).own alg args = some a.op := by simp only [environment, ha]; rfl
      simp only [hf]
      exact good_atom ha
    | none =>
      have hf : (environment M).own alg args = none := by simp only [environment, ha]; rfl
      simp only [hf]
      exact ofImplementation

/-- spec 014 FR2, FR9 (§9.5.5): “It schedules _job_ to be performed at some future time.” The steps of HostEnqueuePromiseJob call this operation, after
which the job is the last one in the queue, with the script or module that has to be active again. -/
theorem schedules (job realm scriptOrModule : Value M) (step : Nat) (σ : M.Store) (s : State M) :
    ∃ last : PendingJob M, (environment M).op n%"HostSchedulePromiseJob" [job, realm, scriptOrModule] step σ s =
      .value unused σ { s with jobs := s.jobs ++ [last] } ∧ last.job = job ∧ last.realm = realm ∧ last.scriptOrModule = scriptOrModule :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- spec 014 FR2: the test host keeps ECMA-262's requirements on hosts, and its ledger only grows. -/
theorem TestHost.hostLaws : Laws (environment M) State.Valid where
  valid_keeps alg args _ _ _ _ hv hl := ((good_op alg args _ _ _).follows _ hl).valid hv
  enqueue_schedules job realm step σ s s' hl := by
    -- it has steps, which call `HostSchedulePromiseJob` (`schedules`)
    exact hl.elim
  jobs_are_fifo alg args _ _ _ _ hl := by
    rcases ((good_op alg args _ _ _).follows _ hl).fifo with h | ⟨job, h⟩ | ⟨job, h⟩
    · exact .inl (by simp only [environment, h])
    · exact .inr (.inl ⟨job.job, by simp [environment, h]⟩)
    · exact .inr (.inr ⟨job.job, by simp [environment, h]⟩)
  makeJobCallback_returns callback step σ s v σ' s' h :=
    Jobs.makeJobCallback_returns State.ledger callback step σ s h
  callJobCallback_calls r V args step σ s s' hl :=
    Jobs.callJobCallback_calls State.ledger State.setLedger r V args step σ s s' hl
  supportedAttributes_fixed := by
    refine ⟨[], by simp, fun step σ s v σ' s' h => ?_⟩
    change Op.list [] step σ s = _ at h
    simp only [Op.list, HostAnswer.value.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, rfl, ?_⟩
    have hk : M.kind (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 ≠ none := by
      have := M.laws.alloc_contents σ n%"List" [] (M.alloc σ n%"List" []).1
      simp only [↓reduceIte] at this
      have := congrArg Contents.kind this
      simp only [Ops.contents] at this
      rw [this]; simp
    have := M.laws.setElems_eq _ (M.alloc σ n%"List" []).1 [] hk (M.alloc σ n%"List" []).1
    simp only [↓reduceIte] at this
    simpa [Ops.contents] using congrArg Contents.elems this
  hasSourceText_fixed func step σ s v σ' s' step₂ σ₂ s₂ v₂ σ₂' s₂' h h₂ := by
    change Op.pure _ step σ s = _ at h
    change Op.pure _ step₂ σ₂ s₂ = _ at h₂
    simp only [Op.pure, HostAnswer.value.injEq] at h h₂
    exact h.1.symm.trans h₂.1
  ledger_wf _ hv := hv.ledger
  ledger_grows alg args _ _ _ _ hl := ((good_op alg args _ _ _).follows _ hl).grows
  event_is_a_cause alg args _ _ _ _ hf _ _ _ _ h := ((good_op alg args _ _ _).choice _ hf _ _ _ _ h).elim

/-- The test host. -/
def host (M : Model) : Host M where
  toEnvironment := environment M
  valid := State.Valid
  laws := TestHost.hostLaws

/-- A run starts with one cause, the load, and no job. -/
theorem valid_start : ({} : State M).Valid :=
  { ledger := Ledger.WF.start, jobs := by simp, tasks := by simp, timers := by simp, mail := by simp
    resting := fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨Nat.lt_succ_self _, fun j hj => by cases hj⟩
    waiting := List.nodup_nil }

/-! ## The agents -/

theorem running_enter (k : Nat) (s : State M) : (s.enter k).running = k := by
  unfold State.enter
  split
  · next h => exact (Nat.eq_of_beq_eq_true h).symm
  · rfl

theorem enter_running (s : State M) : s.enter s.running = s := by simp [State.enter]

/-- What the cluster of a run needs to know of the test host. -/
def agents (M : Model) : Agents (environment M).toOps where
  named? | .interleave k => some k
         | _ => none
  running := State.running
  enter := State.enter
  started s := s.scripts.map fun script => (n%"TestHost.RunAgent", [script.sourceText, script.path])
  running_enter := running_enter
  enter_running := enter_running
  running_op hl := ((good_op _ _ _ _ _).follows _ hl).running

theorem nth_mem {α : Type} (d : α) (l : List α) (k : Nat) : Machine.nth d l k = d ∨ Machine.nth d l k ∈ l := by
  induction l generalizing k with
  | nil => exact .inl rfl
  | cons a l ih => cases k with
    | zero => exact .inr (.head _)
    | succ k => exact (ih k).imp id (.tail _)

/-- Another agent goes on: the ledger keeps what it has, and nothing else that the host remembers is lost. -/
theorem enter_keeps (k : Nat) (s : State M) :
    (s.Valid → (s.enter k).Valid) ∧ s.ledger.Grows (s.enter k).ledger ∧ (s.enter k).waiting = s.waiting := by
  unfold State.enter
  split
  · exact ⟨id, .refl _, rfl⟩
  · refine ⟨fun hv => ?_, Ledger.grows_enter _ _, rfl⟩
    have hr : (Machine.nth {} s.resting k).cause < s.ledger.causes.next ∧
        ∀ j ∈ (Machine.nth {} s.resting k).jobs, j.cause < s.ledger.causes.next := by
      rcases nth_mem ({} : Resting M) s.resting k with h | h
      · rw [h]; exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hv.ledger.current, fun j hj => by cases hj⟩
      · exact hv.resting _ h
    have hv' := hv.withLedger (hv.ledger.enter hr.1) (Nat.le_refl _)
    refine { hv' with jobs := hr.2, resting := fun r h => ?_ }
    rw [Machine.setNth_eq] at h
    rcases List.mem_or_eq_of_mem_set h with h | rfl
    · exact hv'.resting r h
    · exact ⟨hv.ledger.current, hv.jobs⟩

/-- spec 014 FR2, FR10, spec 013 FR6: whichever agent takes a step, the state stays valid (so a critical section has one agent at most), the ledger
only grows, the clock does not go back, and “a lookup in the store of WaiterList Records by (_block_, _i_) will result in the same WaiterList Record in
any agent in the agent cluster” (§25.4.2, `Host.Waiting.waiterList_again`). -/
theorem TestHost.cluster_step {P : Machine.Program} {C C' : Cluster (environment M).toOps} {k : Nat} {x : Option Choice}
    (h : Cluster.Step P (agents M) C k x C') :
    (C.host.Valid → C'.host.Valid) ∧ C.host.ledger.Grows C'.host.ledger ∧ C.host.waiting.now ≤ C'.host.waiting.now ∧
      ∀ b j wl, Waiting.find b j C.host.waiting.lists = some wl → Waiting.find b j C'.host.waiting.lists = some wl := by
  refine h.host_induction
    (motive := fun (s s' : State M) => (s.Valid → s'.Valid) ∧ s.ledger.Grows s'.ledger ∧ s.waiting.now ≤ s'.waiting.now ∧
      ∀ b j wl, Waiting.find b j s.waiting.lists = some wl → Waiting.find b j s'.waiting.lists = some wl)
    (fun s => ⟨id, .refl _, Nat.le_refl _, fun _ _ _ => id⟩)
    (fun h₁ h₂ => ⟨h₂.1 ∘ h₁.1, h₁.2.1.trans h₂.2.1, Nat.le_trans h₁.2.2.1 h₂.2.2.1, fun b j wl => h₂.2.2.2 b j wl ∘ h₁.2.2.2 b j wl⟩)
    (fun k s => ?_) (fun alg args step σ s s' hl => ?_)
  · obtain ⟨hv, hg, hw⟩ := enter_keeps k s
    exact ⟨hv, hg, Nat.le_of_eq (congrArg Waiting.now hw).symm, fun b j wl hf => (congrArg (fun w => Waiting.find b j w.lists) hw).trans hf⟩
  · have := (good_op alg args step σ s).follows s' hl
    exact ⟨this.valid, this.grows, this.clock, this.found⟩

/-- spec 014 FR3, FR9: the choices that a run of the test host takes, and what they do. The result of a read is for the agent
that waits for it, a time is never before the last one, and neither a random number nor what is collected of the garbage changes
anything in the host. Every other choice is refused; which agent goes on is a choice of the cluster (`Cluster.step`). -/
theorem choices_of_the_test_host {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat}
    {σ σ' : M.Store} {s s' : State M} {answer} {ch : Choice} {v : Value M}
    (h : (environment M).op alg args step σ s = .choose answer) (ha : answer ch = some (v, σ', s')) :
    (∃ read path result, ch = .io read result ∧ s.reading = some (read, path) ∧ s'.reading = none) ∨
      (∃ ns, ch = .now ns ∧ s.waiting.now ≤ ns ∧ s'.waiting.now = ns) ∨ (∃ bits, ch = .random bits ∧ s' = s) ∨
      ∃ objs, ch = .collect objs ∧ s' = s := by
  have := (good_op alg args _ _ _).choice _ h _ _ _ _ ha
  cases ch with
  | io read result => obtain ⟨⟨path, hp⟩, hr⟩ := this; exact .inl ⟨read, path, result, rfl, hp, hr⟩
  | now ns => exact .inr (.inl ⟨ns, rfl, this⟩)
  | random bits => exact .inr (.inr (.inl ⟨bits, rfl, this⟩))
  | collect objs => exact .inr (.inr (.inr ⟨objs, rfl, this⟩))
  | _ => exact this.elim

/-- spec 014 FR3, FR9, spec 004 FR24: `need` says exactly which choices an operation allows. So the runner, which gives an agent what it
needs, never makes a choice that is refused, and an agent that needs something from others has no choice at all. -/
theorem need_exact {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat} {σ : M.Store} {s : State M} {answer}
    (h : (environment M).op alg args step σ s = .choose answer) (ch : Choice) :
    (answer ch).isSome = (need alg args σ s).allows s ch :=
  (good_op alg args step σ s).exact_ _ h ch

end Host.Test
