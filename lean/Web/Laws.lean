import Web.Ops

/-!
# The page as an environment, and its laws

`Web.environment` puts the operations of a page together, and `Web.hostLaws` proves what spec 014 FR2
asks of every environment: ECMA-262's requirements on hosts, and that the ledger only grows. Each
operation is shown to be `Good` once; the laws follow for every call the machine makes.
-/

namespace Web

open Ecma Host

variable {M : Model}

/-- The promise jobs among the microtasks. -/
def State.jobs (s : State M) : List (Value M) := s.microtasks.filterMap (·.job)

/-- The web environment in miniature (spec 020). -/
def environment (M : Model) : Environment M where
  State := State M
  hooks := hooks
  own := own
  ledger := (·.ledger)
  jobs := State.jobs
  final _ _ := ""

/-- What every operation of a page does and does not do. -/
structure Good (f : Op M (State M)) : Prop where
  grows : ∀ {step σ s s'}, Leads s' (f step σ s) → s.ledger.Grows s'.ledger
  valid : ∀ {step σ s s'}, s.Valid → Leads s' (f step σ s) → s'.Valid
  fifo  : ∀ {step σ s s'}, Leads s' (f step σ s) → s'.jobs = s.jobs ∨
    (∃ job, s'.jobs = s.jobs ++ [job]) ∨ ∃ job, s.jobs = job :: s'.jobs
  event : ∀ {step σ s answer}, f step σ s = .choose answer → ∀ {ev v σ' s'},
    answer (.userEvent ev) = some (v, σ', s') → s'.ledger = s.ledger.begin (.userEvent ev) []
  /-- a choice is allowed exactly when the state offers it -/
  offers : ∀ {step σ s answer}, f step σ s = .choose answer → ∀ ch, (answer ch).isSome ↔ ch ∈ s.offers

/-- An operation that never changes the state and takes no choice is good. -/
theorem Good.same {f : Op M (State M)}
    (h : ∀ step σ s, (∃ v σ', f step σ s = .value v σ' s) ∨ ∃ why, f step σ s = .stop why) : Good f where
  grows {step σ s s'} hl := by
    rcases h step σ s with ⟨v, σ', h⟩ | ⟨why, h⟩ <;> rw [h] at hl
    · cases hl; exact .refl _
    · exact hl.elim
  valid {step σ s s'} hv hl := by
    rcases h step σ s with ⟨v, σ', h⟩ | ⟨why, h⟩ <;> rw [h] at hl
    · cases hl; exact hv
    · exact hl.elim
  fifo {step σ s s'} hl := by
    rcases h step σ s with ⟨v, σ', h⟩ | ⟨why, h⟩ <;> rw [h] at hl
    · cases hl; exact .inl rfl
    · exact hl.elim
  event {step σ s answer} hf := by
    rcases h step σ s with ⟨v, σ', h⟩ | ⟨why, h⟩ <;> rw [h] at hf <;> cases hf
  offers {step σ s answer} hf := by
    rcases h step σ s with ⟨v, σ', h⟩ | ⟨why, h⟩ <;> rw [h] at hf <;> cases hf

theorem Good.pure (v : Value M) : Good (Op.pure v) := .same fun _ σ _ => .inl ⟨v, σ, rfl⟩

theorem Good.unsupported (what : Name) : Good (M := M) (Op.unsupported what) :=
  .same fun _ _ _ => .inr ⟨_, rfl⟩

theorem Good.list (vs : List (Value M)) : Good (Op.list vs) := .same fun _ _ _ => .inl ⟨_, _, rfl⟩


theorem mem_takeTask {source : Name} {ts rest : List (Task M)} {t : Task M}
    (h : takeTask source ts = some (t, rest)) : t ∈ ts ∧ ∀ u ∈ rest, u ∈ ts := by
  induction ts generalizing rest with
  | nil => simp [takeTask] at h
  | cons a ts ih =>
    simp only [takeTask] at h
    split at h
    · cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    · split at h
      · next hr =>
        cases h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨.tail _ h₁, fun u hu => ?_⟩
        cases hu with
        | head => exact .head _
        | tail _ hu => exact .tail _ (h₂ u hu)
      · cases h

theorem mem_takeTimer {key : Nat} {ts rest : List (Timer M)} {t : Timer M}
    (h : takeTimer key ts = some (t, rest)) : t ∈ ts ∧ ∀ u ∈ rest, u ∈ ts := by
  induction ts generalizing rest with
  | nil => simp [takeTimer] at h
  | cons a ts ih =>
    simp only [takeTimer] at h
    split at h
    · cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    · split at h
      · next hr =>
        cases h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨.tail _ h₁, fun u hu => ?_⟩
        cases hu with
        | head => exact .head _
        | tail _ hu => exact .tail _ (h₂ u hu)
      · cases h

theorem mem_takeRequest {id : Nat} {rs rest : List (OpenRequest M)} {r : OpenRequest M}
    (h : takeRequest id rs = some (r, rest)) : r ∈ rs ∧ ∀ q ∈ rest, q ∈ rs := by
  induction rs generalizing rest with
  | nil => simp [takeRequest] at h
  | cons a rs ih =>
    simp only [takeRequest] at h
    split at h
    · cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    · split at h
      · next hr =>
        cases h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨.tail _ h₁, fun u hu => ?_⟩
        cases hu with
        | head => exact .head _
        | tail _ hu => exact .tail _ (h₂ u hu)
      · cases h

/-- What the event loop does with a choice keeps everything but what the choice is about. -/
theorem happen_spec {σ : M.Store} {s s' : State M} {ch : Choice} {v : Value M} {σ' : M.Store}
    (h : happen σ s ch = (v, σ', s')) :
    s.ledger.Grows s'.ledger ∧ s'.microtasks = s.microtasks ∧ (s.Valid → s'.Valid) := by
  have older : ∀ {c : CauseId} {origin : Origin} {parents : List CauseId}, c < s.ledger.causes.next →
      c < (s.ledger.begin origin parents).causes.next := Nat.lt_succ_of_lt
  cases ch with
  | nextTask i =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨.refl _, rfl, fun hv => ⟨hv.ledger, hv.tasks, hv.microtasks, hv.timers, hv.requests, hv.returning⟩⟩
  | timerFires key =>
    simp only [happen] at h
    split at h
    · next t timers ht =>
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      obtain ⟨hmem, hsub⟩ := mem_takeTimer ht
      refine ⟨s.ledger.grows_begin _ _, rfl, fun hv => ⟨hv.ledger.begin _ ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa using hv.timers t hmem
      · exact fun u hu => older (hv.tasks u hu)
      · exact fun u hu => older (hv.microtasks u hu)
      · exact fun u hu => older (hv.timers u (hsub u hu))
      · exact fun u hu => older (hv.requests u hu)
      · exact fun u hu => older (hv.returning u hu)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨.refl _, rfl, fun hv => hv⟩
  | response id r =>
    simp only [happen] at h
    split at h
    · next q requests hq =>
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      obtain ⟨hmem, hsub⟩ := mem_takeRequest hq
      refine ⟨s.ledger.grows_begin _ _, rfl, fun hv => ⟨hv.ledger.begin _ ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa using hv.requests q hmem
      · exact fun u hu => older (hv.tasks u hu)
      · exact fun u hu => older (hv.microtasks u hu)
      · exact fun u hu => older (hv.timers u hu)
      · exact fun u hu => older (hv.requests u (hsub u hu))
      · exact fun u hu => older (hv.returning u hu)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨.refl _, rfl, fun hv => hv⟩
  | userEvent ev =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    refine ⟨s.ledger.grows_begin _ _, rfl, fun hv => ⟨hv.ledger.begin _ (by simp), ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun u hu => older (hv.tasks u hu)
    · exact fun u hu => older (hv.microtasks u hu)
    · exact fun u hu => older (hv.timers u hu)
    · exact fun u hu => older (hv.requests u hu)
    · exact fun u hu => older (hv.returning u hu)
  | now t =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨.refl _, rfl, fun hv => ⟨hv.ledger, hv.tasks, hv.microtasks, hv.timers, hv.requests, hv.returning⟩⟩
  | _ =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨.refl _, rfl, fun hv => hv⟩

theorem good_nextWork : Good (M := M) nextWork where
  grows := by
    rintro step σ s s' ⟨ch, v, σ', h⟩
    exact (happen_spec (choose_valid.mp h).2).1
  valid := by
    rintro step σ s s' hv ⟨ch, v, σ', h⟩
    exact (happen_spec (choose_valid.mp h).2).2.2 hv
  fifo := by
    rintro step σ s s' ⟨ch, v, σ', h⟩
    exact .inl (by simp only [State.jobs, (happen_spec (choose_valid.mp h).2).2.1])
  event := by
    intro step σ s answer hf ev v σ' s' h
    simp only [nextWork, HostAnswer.choose.injEq] at hf
    subst hf
    have := (choose_valid.mp h).2
    simp only [happen, Prod.mk.injEq] at this
    obtain ⟨_, _, rfl⟩ := this
    rfl
  offers := by
    intro step σ s answer hf ch
    simp only [nextWork, HostAnswer.choose.injEq] at hf
    subst hf
    simp only [Option.isSome_iff_exists, choose_valid, decide_eq_true_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- An operation that answers with a value, or stops, and whose new state is described by `f`. -/
theorem Good.value {f : Op M (State M)}
    (h : ∀ step σ s, (∃ why, f step σ s = .stop why) ∨ ∃ v σ' s', f step σ s = .value v σ' s' ∧
      s.ledger.Grows s'.ledger ∧ (s.Valid → s'.Valid) ∧ (s'.jobs = s.jobs ∨
        (∃ job, s'.jobs = s.jobs ++ [job]) ∨ ∃ job, s.jobs = job :: s'.jobs)) : Good f where
  grows {step σ s s'} hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, hg, _, _⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl; exact hg
  valid {step σ s s'} hv hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _, ht, _⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl; exact ht hv
  fifo {step σ s s'} hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _, _, hj⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl; exact hj
  event {step σ s answer} hf := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _⟩ <;> rw [h] at hf <;> cases hf
  offers {step σ s answer} hf := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _⟩ <;> rw [h] at hf <;> cases hf

theorem good_appendTask (source : Name) (task : Value M) : Good (appendTask source task) :=
  .value fun step σ s => .inr ⟨_, _, _, rfl, .refl _, fun hv => ⟨hv.ledger, by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hv.tasks t ht
    · obtain rfl := List.mem_singleton.mp ht; exact hv.ledger.current,
    hv.microtasks, hv.timers, hv.requests, hv.returning⟩, .inl rfl⟩

theorem good_takeTheTask : Good (M := M) takeTheTask :=
  .value fun step σ s => by
    unfold takeTheTask
    cases hc : s.chosen with
    | none => exact .inl ⟨_, rfl⟩
    | some source =>
      cases ht : takeTask source s.tasks with
      | none => exact .inl ⟨_, by simp only [ht]; rfl⟩
      | some p =>
        obtain ⟨t, tasks⟩ := p
        obtain ⟨hmem, hsub⟩ := mem_takeTask ht
        refine .inr ⟨t.item, σ, { s with tasks, chosen := none, ledger := s.ledger.begin .task [t.cause] },
          by simp only [ht], s.ledger.grows_begin _ _, fun hv => ?_, .inl rfl⟩
        exact ⟨hv.ledger.begin _ (by simpa using hv.tasks t hmem),
          fun u hu => Nat.lt_succ_of_lt (hv.tasks u (hsub u hu)),
          fun u hu => Nat.lt_succ_of_lt (hv.microtasks u hu),
          fun u hu => Nat.lt_succ_of_lt (hv.timers u hu),
          fun u hu => Nat.lt_succ_of_lt (hv.requests u hu),
          fun u hu => Nat.lt_succ_of_lt (hv.returning u hu)⟩

theorem valid_microtask {s : State M} (hv : s.Valid) (t : Task M) (ht : t.cause = s.ledger.current) :
    State.Valid { s with microtasks := s.microtasks ++ [t] } :=
  ⟨hv.ledger, hv.tasks, by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hv.microtasks u hu
    · obtain rfl := List.mem_singleton.mp hu; rw [ht]; exact hv.ledger.current,
    hv.timers, hv.requests, hv.returning⟩

theorem good_enqueueMicrotask (task : Value M) : Good (enqueueMicrotask task) :=
  .value fun step σ s => .inr ⟨_, _, _, rfl, .refl _, fun hv => valid_microtask hv _ rfl,
    .inl (by simp [State.jobs])⟩

theorem good_hasMicrotask : Good (M := M) hasMicrotask := .same fun _ _ _ => .inl ⟨_, _, rfl⟩

theorem good_dequeueMicrotask : Good (M := M) dequeueMicrotask :=
  .value fun step σ s => by
    unfold dequeueMicrotask
    cases hm : s.microtasks with
    | nil => exact .inl ⟨_, rfl⟩
    | cons t ts =>
      refine .inr ⟨_, _, _, rfl, ?_, fun hv => ?_, ?_⟩
      · cases t.job with
        | some _ => exact s.ledger.grows_enter _
        | none => exact s.ledger.grows_begin _ _
      · have ht : t.cause < s.ledger.causes.next := hv.microtasks t (by rw [hm]; exact .head _)
        have hts : ∀ u ∈ ts, u.cause < s.ledger.causes.next :=
          fun u hu => hv.microtasks u (by rw [hm]; exact .tail _ hu)
        cases t.job with
        | some _ => exact ⟨hv.ledger.enter ht, hv.tasks, hts, hv.timers, hv.requests, hv.returning⟩
        | none =>
          exact ⟨hv.ledger.begin _ (by simpa using ht),
            fun u hu => Nat.lt_succ_of_lt (hv.tasks u hu), fun u hu => Nat.lt_succ_of_lt (hts u hu),
            fun u hu => Nat.lt_succ_of_lt (hv.timers u hu),
            fun u hu => Nat.lt_succ_of_lt (hv.requests u hu),
            fun u hu => Nat.lt_succ_of_lt (hv.returning u hu)⟩
      · cases hj : t.job with
        | none => exact .inl (by simp [State.jobs, hm, hj])
        | some job => exact .inr (.inr ⟨job, by simp [State.jobs, hm, hj]⟩)

theorem good_enqueuePromiseJob (job realm : Value M) : Good (enqueuePromiseJob job realm) :=
  .value fun step σ s => .inr ⟨_, _, _, rfl, .refl _, fun hv => valid_microtask hv _ rfl,
    .inr (.inl ⟨job, by simp [State.jobs]⟩)⟩

theorem good_startTimer (ordering : M.Str) (milliseconds : Nat) (steps : Value M) :
    Good (startTimer ordering milliseconds steps) :=
  .value fun step σ s => .inr ⟨_, _, _, rfl, .refl _, fun hv => ⟨hv.ledger, hv.tasks, hv.microtasks, by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hv.timers t ht
    · obtain rfl := List.mem_singleton.mp ht; exact hv.ledger.current,
    hv.requests, hv.returning⟩, .inl rfl⟩

theorem good_startRequest (kind : RequestKind) (method url : M.Str) (steps : Value M) :
    Good (startRequest kind method url steps) :=
  .value fun step σ s => .inr ⟨_, _, _, rfl, s.ledger.grows_log _ _, fun hv => ⟨hv.ledger.log _ _,
    hv.tasks, hv.microtasks, hv.timers, by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hv.requests t ht
    · obtain rfl := List.mem_singleton.mp ht; exact hv.ledger.current,
    hv.returning⟩, .inl rfl⟩

theorem good_incumbentSettings : Good (M := M) incumbentSettings := .same fun _ _ _ => .inl ⟨_, _, rfl⟩

theorem good_prepareCallback (settings : Value M) : Good (prepareCallback settings) :=
  .value fun step σ s => by
    unfold prepareCallback
    cases Jobs.cause? settings with
    | none => exact .inl ⟨_, rfl⟩
    | some registered =>
      by_cases hr : registered < s.ledger.causes.next
      · simp only [hr, decide_true]
        refine .inr ⟨_, _, _, rfl, ?_, fun hv => ?_, .inl rfl⟩
        · cases s.ledger.causes.isCausedBy s.ledger.current registered with
          | true => exact .refl _
          | false => exact s.ledger.grows_begin _ _
        · have hret : ∀ c ∈ s.ledger.current :: s.returning, c < s.ledger.causes.next := by
            intro c hc
            cases hc with
            | head => exact hv.ledger.current
            | tail _ hc => exact hv.returning c hc
          cases s.ledger.causes.isCausedBy s.ledger.current registered with
          | true => exact ⟨hv.ledger, hv.tasks, hv.microtasks, hv.timers, hv.requests, hret⟩
          | false =>
            refine ⟨hv.ledger.begin _ ?_, fun u hu => Nat.lt_succ_of_lt (hv.tasks u hu),
              fun u hu => Nat.lt_succ_of_lt (hv.microtasks u hu),
              fun u hu => Nat.lt_succ_of_lt (hv.timers u hu),
              fun u hu => Nat.lt_succ_of_lt (hv.requests u hu),
              fun u hu => Nat.lt_succ_of_lt (hret u hu)⟩
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hv.ledger.current
            · exact hr
      · simp only [hr, decide_false]
        exact .inl ⟨_, rfl⟩

theorem good_cleanUpCallback : Good (M := M) cleanUpCallback :=
  .value fun step σ s => by
    unfold cleanUpCallback
    cases hr : s.returning with
    | nil => exact .inl ⟨_, rfl⟩
    | cons c returning =>
      refine .inr ⟨_, _, _, rfl, s.ledger.grows_enter _, fun hv => ?_, .inl rfl⟩
      exact ⟨hv.ledger.enter (hv.returning c (by rw [hr]; exact .head _)), hv.tasks, hv.microtasks,
        hv.timers, hv.requests, fun u hu => hv.returning u (by rw [hr]; exact .tail _ hu)⟩

theorem good_reportException (v : Value M) : Good (reportException v) :=
  .value fun _ _ s => .inr ⟨_, _, _, rfl, s.ledger.grows_report _ _ _ _, fun hv =>
    ⟨hv.ledger.report _ _ _ _, hv.tasks, hv.microtasks, hv.timers, hv.requests, hv.returning⟩, .inl rfl⟩

theorem good_trackRejection (promise operation : Value M) : Good (trackRejection promise operation) := by
  have keep : ∀ (f : State M → List (Value M)),
      Good (M := M) (act Host.unused fun s => { s with rejected := f s }) := fun f =>
    .value fun step σ s => .inr ⟨_, _, _, rfl, .refl _, fun hv =>
      ⟨hv.ledger, hv.tasks, hv.microtasks, hv.timers, hv.requests, hv.returning⟩, .inl rfl⟩
  unfold trackRejection
  split
  · split
    · exact keep _
    · exact keep _
  · exact .same fun _ _ _ => .inr ⟨_, rfl⟩

theorem reportEach_grows (step : Nat) (σ : M.Store) : ∀ (ps : List (Value M)) (l : Ledger),
    l.Grows (reportEach step σ l ps) ∧ (reportEach step σ l ps).causes = l.causes ∧
      (l.WF → (reportEach step σ l ps).WF)
  | [], l => ⟨.refl _, rfl, id⟩
  | p :: ps, l => by
    simp only [reportEach]
    obtain ⟨h₁, h₂, h₃⟩ := reportEach_grows step σ ps (l.report step .rejection _ _)
    exact ⟨(l.grows_report _ _ _ _).trans h₁, h₂, fun h => h₃ (h.report _ _ _ _)⟩

theorem good_reportRejections : Good (M := M) reportRejections :=
  .value fun step σ s => by
    obtain ⟨h₁, h₂, h₃⟩ := reportEach_grows step σ s.rejected s.ledger
    refine .inr ⟨_, _, _, rfl, h₁, fun hv => ?_, .inl rfl⟩
    have hn : (reportEach step σ s.ledger s.rejected).causes.next = s.ledger.causes.next := by rw [h₂]
    exact ⟨h₃ hv.ledger, fun u hu => by rw [hn]; exact hv.tasks u hu,
      fun u hu => by rw [hn]; exact hv.microtasks u hu, fun u hu => by rw [hn]; exact hv.timers u hu,
      fun u hu => by rw [hn]; exact hv.requests u hu, fun u hu => by rw [hn]; exact hv.returning u hu⟩

theorem good_nextScript : Good (M := M) nextScript :=
  .value fun step σ s => by
    unfold nextScript
    cases s.scripts with
    | nil => exact .inr ⟨_, _, _, rfl, .refl _, id, .inl rfl⟩
    | cons t ts =>
      exact .inr ⟨_, _, _, rfl, .refl _, fun hv =>
        ⟨hv.ledger, hv.tasks, hv.microtasks, hv.timers, hv.requests, hv.returning⟩, .inl rfl⟩

theorem good_named {alg : AlgId} : ∀ {fs : List (Name × Op M (State M))} {f : Op M (State M)},
    (∀ p ∈ fs, Good p.2) → named alg fs = some f → Good f
  | [], _, _, h => by simp [named] at h
  | (n, g) :: fs, f, hg, h => by
    simp only [named] at h
    split at h
    · cases h; exact hg _ (.head _)
    · exact good_named (fun p hp => hg p (.tail _ hp)) h

theorem good_own {alg : AlgId} {args : List (Value M)} {f : Op M (State M)} (h : own alg args = some f) :
    Good f := by
  unfold own at h
  split at h
  · refine good_named ?_ h
    simp only [noArgs, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact good_nextWork
    · exact good_hasMicrotask
    · exact good_dequeueMicrotask
    · exact good_takeTheTask
    · exact good_incumbentSettings
    · exact good_cleanUpCallback
    · exact good_reportRejections
    · exact good_nextScript
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact good_enqueueMicrotask _
    · exact good_prepareCallback _
    · exact good_reportException _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_appendTask _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_startTimer _ _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_startRequest _ _ _ _
  · cases h

/-- Where the hooks for job callbacks find the ledger. -/
private abbrev setLedger (s : State M) (ledger : Ledger) : State M := { s with ledger }

theorem good_callJobCallback (jobCallback V args : Value M) :
    Good (Jobs.callJobCallback State.ledger setLedger jobCallback V args) where
  grows hl := by
    obtain ⟨registered, _, rfl⟩ := Jobs.callJobCallback_leads hl
    exact Ledger.grows_begin _ _ _
  valid {_ _ s _} hv hl := by
    obtain ⟨registered, hr, rfl⟩ := Jobs.callJobCallback_leads hl
    refine ⟨hv.ledger.begin _ ?_, fun u hu => Nat.lt_succ_of_lt (hv.tasks u hu),
      fun u hu => Nat.lt_succ_of_lt (hv.microtasks u hu), fun u hu => Nat.lt_succ_of_lt (hv.timers u hu),
      fun u hu => Nat.lt_succ_of_lt (hv.requests u hu), fun u hu => Nat.lt_succ_of_lt (hv.returning u hu)⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hv.ledger.current
    · exact hr
  fifo hl := by
    obtain ⟨registered, _, rfl⟩ := Jobs.callJobCallback_leads hl
    exact .inl rfl
  event hf := (Jobs.callJobCallback_not_choose hf).elim
  offers hf := (Jobs.callJobCallback_not_choose hf).elim

theorem good_op (alg : AlgId) (args : List (Value M)) : Good ((environment M).op alg args) := by
  unfold Environment.op
  split
  · next f hf =>
    refine Hooks.run_induction (motive := Good) hooks (fun _ => .pure _)
      (fun _ => .same fun _ _ _ => .inl ⟨_, _, rfl⟩) good_callJobCallback (fun _ _ => .unsupported _)
      good_enqueuePromiseJob (fun _ _ _ => .unsupported _) (fun _ => .unsupported _) (fun _ => .list _)
      (fun _ _ => .pure _) (fun _ _ _ _ => .unsupported _) (.list _) (fun _ _ _ _ => .pure _)
      (fun _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _) good_trackRejection hf
  · split
    · next f hf => exact good_own hf
    · exact .unsupported _

/-- spec 014 FR2: the page keeps ECMA-262's requirements on hosts, and its ledger only grows. -/
theorem hostLaws : Laws (environment M) State.Valid where
  valid_keeps alg args _ _ _ _ hv hl := (good_op alg args).valid hv hl
  enqueue_schedules job realm step σ s s' hl := by
    change Leads s' (enqueuePromiseJob job realm step σ s) at hl
    simp only [enqueuePromiseJob, Leads] at hl
    subst hl
    simp [environment, State.jobs]
  jobs_are_fifo alg args _ _ _ _ hl := (good_op alg args).fifo hl
  makeJobCallback_returns callback step σ s v σ' s' h :=
    Jobs.makeJobCallback_returns State.ledger callback step σ s h
  callJobCallback_calls r V args step σ s s' hl :=
    Jobs.callJobCallback_calls State.ledger setLedger r V args step σ s s' hl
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
  event_is_a_cause alg args _ _ _ _ hf _ _ _ _ h := (good_op alg args).event hf h

/-- The page as a host. -/
def host (M : Model) : Host M where
  toEnvironment := environment M
  valid := State.Valid
  laws := hostLaws

/-- A page starts with one cause, the load, and nothing waiting. -/
theorem valid_start (scripts : List Utf16) (events : List (UserEvent × Nat)) (server : List Route) :
    State.Valid ({ scripts, events, server } : State M) :=
  ⟨Ledger.WF.start, by simp, by simp, by simp, by simp, by simp⟩

end Web
