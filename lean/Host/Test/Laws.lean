import Host.Test.State

/-!
# The test host keeps ECMA-262's requirements

`TestHost.hostLaws` (spec 014 FR2): jobs are first in, first out, callbacks are called with what they
were given, and the ledger only grows. Each operation is shown to be `Good` once; the laws follow for
every call the machine makes.
-/

namespace Host.Test
open Ecma

variable {M : Model}

/-- What is true of every state a run reaches: the ledger is well formed, and the causes that the queue
remembers are in it. -/
structure State.Valid (s : State M) : Prop where
  ledger : s.ledger.WF
  jobs : ∀ j ∈ s.jobs, j.cause < s.ledger.causes.next

/-- What every operation of the test host does and does not do: it takes no other choice than the result of
the read the host is waiting for, the time or a random number, keeps the state valid, only adds to the ledger, and lets jobs join the
queue at its end and leave it at its front. -/
structure Good (f : Op M (State M)) : Prop where
  valid : ∀ {step σ s s'}, s.Valid → Leads s' (f step σ s) → s'.Valid
  grows : ∀ {step σ s s'}, Leads s' (f step σ s) → s.ledger.Grows s'.ledger
  fifo : ∀ {step σ s s'}, Leads s' (f step σ s) → s'.jobs.map (·.job) = s.jobs.map (·.job) ∨
    (∃ job, s'.jobs.map (·.job) = s.jobs.map (·.job) ++ [job]) ∨
      ∃ job, s.jobs.map (·.job) = job :: s'.jobs.map (·.job)
  choice : ∀ {step σ s answer}, f step σ s = .choose answer → ∀ {ch v σ' s'},
    answer ch = some (v, σ', s') → (s' = { s with reading := none } ∧ isResult s ch = true) ∨
      (s' = s ∧ (isTime ch = true ∨ isRandom ch = true))

/-- An operation that stops, or answers with a value and a state that `h` describes. -/
theorem Good.value {f : Op M (State M)}
    (h : ∀ step σ s, (∃ why, f step σ s = .stop why) ∨ ∃ v σ' s', f step σ s = .value v σ' s' ∧
      (s.Valid → s'.Valid) ∧ s.ledger.Grows s'.ledger ∧ (s'.jobs = s.jobs ∨
        (∃ job, s'.jobs = s.jobs ++ [job]) ∨ ∃ job, s.jobs = job :: s'.jobs)) : Good f where
  valid {step σ s s'} hv hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, ht, _⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl; exact ht hv
  grows {step σ s s'} hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _, hg, _⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl; exact hg
  fifo {step σ s s'} hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _, _, hj⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl
      rcases hj with hj | ⟨job, hj⟩ | ⟨job, hj⟩
      · exact .inl (by rw [hj])
      · exact .inr (.inl ⟨job.job, by simp [hj]⟩)
      · exact .inr (.inr ⟨job.job, by simp [hj]⟩)
  choice {step σ s answer} hf := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _⟩ <;> rw [h] at hf <;> cases hf

/-- An operation that stops, or changes nothing in the state. -/
theorem Good.same {f : Op M (State M)}
    (h : ∀ step σ s, (∃ why, f step σ s = .stop why) ∨ ∃ v σ', f step σ s = .value v σ' s) : Good f :=
  .value fun step σ s => (h step σ s).imp_right fun ⟨v, σ', h⟩ =>
    ⟨v, σ', s, h, id, .refl _, .inl rfl⟩

theorem Good.pure (v : Value M) : Good (Op.pure v) := .same fun _ _ _ => .inr ⟨_, _, rfl⟩
theorem Good.list (vs : List (Value M)) : Good (Op.list vs) := .same fun _ _ _ => .inr ⟨_, _, rfl⟩
theorem Good.unsupported (what : Name) : Good (M := M) (Op.unsupported what) :=
  .same fun _ _ _ => .inl ⟨_, rfl⟩

theorem good_printLine (text : Value M) : Good (printLine text) :=
  .value fun step σ s => by
    unfold printLine
    split
    · exact .inr ⟨_, _, _, rfl, fun hv => ⟨hv.ledger.log _ _, hv.jobs⟩, Ledger.grows_log _ _ _, .inl rfl⟩
    · exact .inl ⟨_, rfl⟩

/-- An operation whose value is the time or a random number. -/
theorem Good.drawn {allowed : Choice → Bool} {value : Choice → Value M}
    (h : ∀ ch, allowed ch = true → isTime ch = true ∨ isRandom ch = true) : Good (Host.drawn allowed value) where
  valid hv hl := by obtain ⟨_, _, _, hl⟩ := hl; rw [(drawn_leads (step := 0) rfl hl).1]; exact hv
  grows hl := by obtain ⟨_, _, _, hl⟩ := hl; rw [(drawn_leads (step := 0) rfl hl).1]; exact .refl _
  fifo hl := by obtain ⟨_, _, _, hl⟩ := hl; rw [(drawn_leads (step := 0) rfl hl).1]; exact .inl rfl
  choice hf _ _ _ _ ha := .inr ⟨(drawn_leads hf ha).1, h _ (drawn_leads hf ha).2⟩

theorem good_currentTime : Good (M := M) currentTime := .drawn fun _ => .inl
theorem good_random : Good (M := M) random := .drawn fun _ => .inr

theorem good_hasJob : Good (M := M) hasJob := .same fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem good_takeJob : Good (M := M) takeJob :=
  .value fun step σ s => by
    unfold takeJob
    split
    · next job ledger jobs hd =>
      cases hj : s.jobs with
      | nil => rw [hj] at hd; cases hd
      | cons j js =>
        rw [hj] at hd
        simp only [Jobs.dequeue, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        refine .inr ⟨_, _, _, rfl, fun hv => ⟨hv.ledger.enter ?_, fun u hu => ?_⟩, Ledger.grows_enter _ _,
          .inr (.inr ⟨j, rfl⟩)⟩
        · exact hv.jobs j (by rw [hj]; exact .head _)
        · exact hv.jobs u (by rw [hj]; exact .tail _ hu)
    · exact .inl ⟨_, rfl⟩

theorem good_reportError (error : Value M) : Good (reportError error) :=
  .value fun _ _ _ => .inr ⟨_, _, _, rfl, fun hv => ⟨hv.ledger.report _ _ _ _, hv.jobs⟩,
    Ledger.grows_report _ _ _ _ _, .inl rfl⟩

theorem good_enqueuePromiseJob (job realm : Value M) : Good (enqueuePromiseJob job realm) :=
  .value fun _ _ _ => .inr ⟨_, _, _, rfl, fun hv => ⟨hv.ledger, fun j hj => by
    rcases List.mem_append.mp hj with hj | hj
    · exact hv.jobs j hj
    · obtain rfl := List.mem_singleton.mp hj; exact hv.ledger.current⟩, .refl _, .inr (.inl ⟨_, rfl⟩)⟩

theorem good_callJobCallback (jobCallback V args : Value M) :
    Good (Jobs.callJobCallback State.ledger State.setLedger jobCallback V args) where
  valid {_ _ s _} hv hl := by
    obtain ⟨registered, hr, rfl⟩ := Jobs.callJobCallback_leads hl
    refine ⟨hv.ledger.begin _ fun p hp => ?_, fun j hj => Nat.lt_succ_of_lt (hv.jobs j hj)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hv.ledger.current
    · exact hr
  grows hl := by
    obtain ⟨registered, _, rfl⟩ := Jobs.callJobCallback_leads hl
    exact Ledger.grows_begin _ _ _
  fifo hl := by
    obtain ⟨registered, _, rfl⟩ := Jobs.callJobCallback_leads hl
    exact .inl rfl
  choice h := absurd h Jobs.callJobCallback_not_choose

theorem good_resolveSpecifier (base specifier : Value M) : Good (resolveSpecifier base specifier) :=
  .same fun step σ s => by
    unfold resolveSpecifier
    split
    · exact .inr ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, rfl⟩

theorem good_startRead (path : Value M) : Good (startRead path) :=
  .value fun step σ s => by
    unfold startRead
    split
    · exact .inr ⟨_, _, _, rfl, fun hv => ⟨hv.ledger, hv.jobs⟩, .refl _, .inl rfl⟩
    · exact .inl ⟨_, rfl⟩

/-- The file's text changes nothing but that the host does not wait for it any more. -/
theorem finishRead_choice {read : Value M} {step : Nat} {σ : M.Store} {s : State M} {answer}
    (h : finishRead read step σ s = .choose answer) {ch v σ' s'} (ha : answer ch = some (v, σ', s')) :
    s' = { s with reading := none } ∧ isResult s ch = true := by
  simp only [finishRead, HostAnswer.choose.injEq] at h
  subst h
  obtain ⟨h₁, h₂⟩ := choose_valid.mp ha
  simp only [Prod.mk.injEq] at h₂
  exact ⟨h₂.2.2.symm, h₁⟩

theorem finishRead_leads {read : Value M} {step : Nat} {σ : M.Store} {s s' : State M}
    (h : Leads s' (finishRead read step σ s)) : s' = { s with reading := none } := by
  obtain ⟨ch, v, σ', h⟩ := h
  exact (finishRead_choice (step := step) (σ := σ) (read := read) rfl h).1

theorem good_finishRead (read : Value M) : Good (finishRead read) where
  valid hv hl := by rw [finishRead_leads hl]; exact ⟨hv.ledger, hv.jobs⟩
  grows hl := by rw [finishRead_leads hl]; exact .refl _
  fifo hl := by rw [finishRead_leads hl]; exact .inl rfl
  choice h _ _ _ _ ha := .inl (finishRead_choice h ha)

theorem good_own {alg : AlgId} {args : List (Value M)} {f : Op M (State M)} (h : own alg args = some f) :
    Good f := by
  unfold own at h
  split at h
  · split at h
    · cases h; exact good_hasJob
    · split at h
      · cases h; exact good_takeJob
      · split at h
        · cases h; exact good_currentTime
        · split at h
          · cases h; exact good_random
          · cases h
  · split at h
    · cases h; exact good_printLine _
    · split at h
      · cases h; exact good_reportError _
      · split at h
        · cases h; exact good_startRead _
        · split at h
          · cases h; exact good_finishRead _
          · cases h
  · split at h
    · cases h; exact good_resolveSpecifier _ _
    · cases h
  · cases h

/-- Every operation of the test host is good. -/
theorem good_op (alg : AlgId) (args : List (Value M)) : Good ((environment M).op alg args) := by
  unfold Environment.op
  split
  · next f hf =>
    refine Hooks.run_induction (motive := Good) hooks (fun _ => .pure _)
      (fun _ => .same fun _ _ _ => .inr ⟨_, _, rfl⟩) good_callJobCallback (fun _ _ => .unsupported _)
      good_enqueuePromiseJob (fun _ _ _ => .unsupported _) (fun _ => .unsupported _) (fun _ => .list _)
      (fun _ _ => .pure _) (fun _ _ _ _ => .unsupported _) (.list _) (fun _ _ _ _ => .pure _)
      (fun _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _) hf
  · split
    · next f hf => exact good_own hf
    · exact .unsupported _

/-- spec 014 FR2: the test host keeps ECMA-262's requirements on hosts, and its ledger only grows. -/
theorem TestHost.hostLaws : Laws (environment M) State.Valid where
  valid_keeps alg args _ _ _ _ hv hl := (good_op alg args).valid hv hl
  enqueue_schedules job realm step σ s s' hl := by
    change Leads s' (enqueuePromiseJob job realm step σ s) at hl
    simp only [enqueuePromiseJob, Leads] at hl
    subst hl
    simp [environment, Jobs.enqueue]
  jobs_are_fifo alg args _ _ _ _ hl := (good_op alg args).fifo hl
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
  ledger_grows alg args _ _ _ _ hl := (good_op alg args).grows hl
  event_is_a_cause alg args _ _ _ _ hf _ _ _ _ h := by
    rcases (good_op alg args).choice hf h with ⟨_, h⟩ | ⟨_, h | h⟩ <;> cases h

/-- The test host. -/
def host (M : Model) : Host M where
  toEnvironment := environment M
  valid := State.Valid
  laws := TestHost.hostLaws

/-- A run starts with one cause, the load, and no job. -/
theorem valid_start : ({} : State M).Valid := ⟨Ledger.WF.start, by simp⟩

end Host.Test
