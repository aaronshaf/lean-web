import Check.Machine
import Host.Machine

/-!
# Programs in their scenarios

What a theorem about a program talks about (spec 051 FR8, spec 001 FR11): the machine running the
program in an environment, the configuration a run starts from, and the choices the scenario allows.
The statements properties translate to are about the configurations such runs reach.
-/

namespace Logic

open Ecma Ecma.Machine Host

/-- A program in its scenario. -/
structure Setting (M : Model) where
  env     : Environment M
  program : Program
  /-- the first configuration, before anything is loaded -/
  start   : Config M env.toOps
  /-- the choices the scenario allows in a configuration (spec 041 FR6) -/
  within  : Config M env.toOps → Choice → Prop

namespace Setting

variable {M : Model}

/-- The configurations of the program's runs. -/
abbrev Cfg (S : Setting M) := Config M S.env.toOps

/-- One step of the reference machine. -/
abbrev step (S : Setting M) : S.Cfg → StepResult M S.env.toOps := Machine.step S.program S.env.toOps

/-- What happened so far: causes, effects, uncaught errors. -/
def ledger (S : Setting M) (c : S.Cfg) : Ledger := S.env.ledger c.host

/-- The run goes from `c` to `d` with choices the scenario allows. -/
def Reaches (S : Setting M) (c d : S.Cfg) : Prop := ∃ cs, Check.Machine.Reaches S.step S.within c cs d

/-- A run of the program within the scenario reaches `c`. -/
def Reachable (S : Setting M) (c : S.Cfg) : Prop := S.Reaches S.start c

/-- In `c` the user event `ev` happens, and the run later reaches `d`. -/
def RunsAfter (S : Setting M) (ev : UserEvent) (c d : S.Cfg) : Prop :=
  ∃ c', S.within c (.userEvent ev) ∧ Step S.program S.env.toOps c (some (.userEvent ev)) c' ∧
    S.Reaches c' d

/-- The effects logged between `c` and `d`, newest first. -/
def newEffects (S : Setting M) (c d : S.Cfg) : List EffectEntry :=
  (S.ledger d).effects.take ((S.ledger d).effects.length - (S.ledger c).effects.length)

/-- The cause a user event gets that happens in `c`: the next one. `Host.Laws.event_is_a_cause` says
that the event is recorded under this number. -/
def eventCause (S : Setting M) (c : S.Cfg) : CauseId := (S.ledger c).causes.next

theorem Reaches.trans {S : Setting M} {c d e : S.Cfg} (h₁ : S.Reaches c d) (h₂ : S.Reaches d e) :
    S.Reaches c e := by
  obtain ⟨cs, h₁⟩ := h₁
  obtain ⟨ds, h₂⟩ := h₂
  exact ⟨cs ++ ds, h₁.trans h₂⟩

theorem RunsAfter.reaches {S : Setting M} {ev : UserEvent} {c d : S.Cfg} (h : S.RunsAfter ev c d) :
    S.Reaches c d := by
  obtain ⟨c', hw, hs, cs, hr⟩ := h
  obtain ⟨k, hk, hx⟩ := step_of_some hs
  exact ⟨_ :: cs, .choose hk hw hx hr⟩

/-! ## The ledger along runs -/

variable {S : Setting M} {valid : S.env.State → Prop} (laws : Laws S.env valid)
include laws

theorem valid_step {c d : S.Cfg} {x : Option Choice} (hc : valid c.host)
    (h : Step S.program S.env.toOps c x d) : valid d.host :=
  Step.host_induction (H := S.env.toOps) (motive := fun (s s' : S.env.State) => valid s → valid s')
    (fun _ h => h) (fun alg args step σ s s' hl hs => laws.valid_keeps alg args step σ s s' hs hl) h hc

theorem valid_reaches {c d : S.Cfg} (hc : valid c.host) (h : S.Reaches c d) : valid d.host := by
  obtain ⟨cs, h⟩ := h
  induction h with
  | refl => exact hc
  | next hs _ ih => exact ih (valid_step laws hc (Step_of_next hs))
  | choose hs _ hk _ ih => exact ih (valid_step laws hc (Step_of_needs hs hk))

theorem ledger_step {c d : S.Cfg} {x : Option Choice} (h : Step S.program S.env.toOps c x d) :
    (S.ledger c).Grows (S.ledger d) :=
  Step.host_induction (H := S.env.toOps)
    (motive := fun (s s' : S.env.State) => (S.env.ledger s).Grows (S.env.ledger s'))
    (fun _ => .refl _) (fun alg args step σ s s' hl => laws.ledger_grows alg args step σ s s' hl) h

theorem ledger_reaches {c d : S.Cfg} (h : S.Reaches c d) : (S.ledger c).Grows (S.ledger d) := by
  obtain ⟨cs, h⟩ := h
  induction h with
  | refl => exact .refl _
  | next hs _ ih => exact (ledger_step laws (Step_of_next hs)).trans ih
  | choose hs _ hk _ ih => exact (ledger_step laws (Step_of_needs hs hk)).trans ih

/-- The event is in the table under `eventCause`, for the rest of the run. -/
theorem event_recorded {ev : UserEvent} {c d : S.Cfg} (h : S.RunsAfter ev c d) :
    ∃ r ∈ (S.ledger d).causes.rows, r.cause.id = S.eventCause c ∧ r.cause.origin = .userEvent ev := by
  obtain ⟨c', hw, hs, hr⟩ := h
  -- the step that takes the event is a choice of the environment
  have hl : S.ledger c' = (S.ledger c).begin (.userEvent ev) [] := by
    cases hs with
    | hostChoice _ _ _ _ _ ho hx => exact laws.event_is_a_cause _ _ _ _ _ _ ho _ _ _ _ hx
  obtain ⟨new, hrows⟩ := (ledger_reaches laws hr).causes
  refine ⟨_, by rw [hrows, hl]; exact List.mem_append_right _ (.head _), rfl, rfl⟩

end Setting
end Logic
