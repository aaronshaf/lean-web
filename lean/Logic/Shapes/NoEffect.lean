import Logic.Shapes.Setting

/-!
# No effect because of an event

The north star's shape (spec 051 FR8): from every configuration a run reaches, after the event happens
there, nothing the run logs later is both an effect of the given kind and caused by that event.

`breaks` is the test the checker runs. `noEffectCausedBy_of_good` says that when no reachable
configuration fails it, the statement holds, so the checker and the prover are about one proposition
(spec 041 FR4).
-/

namespace Logic

open Ecma Ecma.Machine Host

variable {M : Model}

/-- No effect of kind `p` is caused by the user event `ev` (spec 051 FR8). -/
def Setting.NoEffectCausedBy (S : Setting M) (ev : UserEvent) (p : Effect → Bool) : Prop :=
  ∀ c, S.Reachable c → ∀ d, S.RunsAfter ev c d →
    ∀ e ∈ S.newEffects c d, p e.effect = true →
      ¬ causedBy (S.ledger d).causes e.cause (S.eventCause c)

/-- Whether an effect of kind `p` in the ledger is caused by some occurrence of the event `ev`. -/
def breaks (ev : UserEvent) (p : Effect → Bool) (l : Ledger) : Bool :=
  l.effects.any fun e => match p e.effect with
    | false => false
    | true => l.causes.rows.any fun r => match decide (r.cause.origin = .userEvent ev) with
      | false => false
      | true => l.causes.isCausedBy e.cause r.cause.id

theorem breaks_iff {ev : UserEvent} {p : Effect → Bool} {l : Ledger} :
    breaks ev p l = true ↔ ∃ e ∈ l.effects, p e.effect = true ∧
      ∃ r ∈ l.causes.rows, r.cause.origin = .userEvent ev ∧ l.causes.isCausedBy e.cause r.cause.id = true := by
  simp only [breaks, List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · cases h
    · next hp =>
      simp only [List.any_eq_true] at h
      obtain ⟨r, hr, h⟩ := h
      split at h
      · cases h
      · next ho => exact ⟨e, he, hp, r, hr, of_decide_eq_true ho, h⟩
  · rintro ⟨e, he, hp, r, hr, ho, h⟩
    refine ⟨e, he, ?_⟩
    simp only [hp, List.any_eq_true]
    exact ⟨r, hr, by simp only [ho, decide_true, h]⟩

/-- An effect caused by an event stays one when the ledger grows. -/
theorem breaks_grows {ev : UserEvent} {p : Effect → Bool} {l l' : Ledger} (h : l.Grows l') (hl : l.WF)
    (hl' : l'.WF) (hb : breaks ev p l = true) : breaks ev p l' = true := by
  rw [breaks_iff] at hb ⊢
  obtain ⟨e, he, hp, r, hr, ho, hc⟩ := hb
  obtain ⟨effects, heffects⟩ := h.effects
  obtain ⟨rows, hrows⟩ := h.causes
  refine ⟨e, by rw [heffects]; exact List.mem_append_right _ he, hp, r,
    by rw [hrows]; exact List.mem_append_right _ hr, ho, ?_⟩
  rw [← Causes.causedBy_iff_isCausedBy hl'.causes, h.causedBy_iff hl hl' (hl.effects e he)]
  exact (Causes.causedBy_iff_isCausedBy hl.causes _ _).mpr hc

section
variable {S : Setting M} {valid : S.env.State → Prop} (laws : Laws S.env valid)
  (hstart : valid S.start.host) {ev : UserEvent} {p : Effect → Bool}
include laws hstart

/-- spec 051 FR8, spec 041 FR4: when the test finds nothing in any configuration a run reaches, no
effect of kind `p` is caused by the event. -/
theorem noEffectCausedBy_of_good (h : ∀ c, S.Reachable c → breaks ev p (S.ledger c) = false) :
    S.NoEffectCausedBy ev p := by
  intro c hc d hd e he hp hcause
  have hrd : S.Reachable d := Setting.Reaches.trans hc hd.reaches
  have hwf : (S.ledger d).WF := laws.ledger_wf _ (Setting.valid_reaches laws hstart hrd)
  obtain ⟨r, hr, hid, ho⟩ := Setting.event_recorded laws hd
  have : breaks ev p (S.ledger d) = true := by
    rw [breaks_iff]
    refine ⟨e, List.mem_of_mem_take he, hp, r, hr, ho, ?_⟩
    rw [hid]
    exact (Causes.causedBy_iff_isCausedBy hwf.causes _ _).mp hcause
  rw [h d hrd] at this
  cases this

omit hstart in
/-- The test is one the checker may use where runs pause: see `Check.Machine.Lasting`. -/
theorem breaks_lasting (ev : UserEvent) (p : Effect → Bool) :
    Check.Machine.Lasting S.step (fun c => valid c.host) (fun c => breaks ev p (S.ledger c)) where
  next hi hs :=
    have hi' := Setting.valid_step laws hi (Step_of_next hs)
    ⟨hi', breaks_grows (Setting.ledger_step laws (Step_of_next hs)) (laws.ledger_wf _ hi)
      (laws.ledger_wf _ hi')⟩
  choose hi hs hk := Setting.valid_step laws hi (Step_of_needs hs hk)
  done {c v c'} _ hs hb := by
    have : S.ledger c' = S.ledger c := congrArg S.env.ledger (done_host hs)
    rw [this]
    exact hb

/-- spec 041 FR4, spec 051 FR8, spec 050 FR2: a finished check proves the statement. `hpass` is what `Check.sound` and
`Check.certificate_sound` give for the exploration that uses `breaks` as its test. -/
theorem noEffectCausedBy_of_pass {offers : S.Cfg → List Choice} {budget : Nat}
    (hoffers : ∀ {c c₀ k ch}, S.step c = .needs c₀ k → S.within c ch → (k ch).isSome → ch ∈ offers c)
    {load : Nat} {first : Check.Machine.Paused M S.env.toOps}
    (hload : Check.Machine.advance S.step load S.start = .state first)
    (hpass : let sys := Check.Machine.system S.step ⟨offers, budget, fun c => breaks ev p (S.ledger c)⟩
      ∀ q, sys.Reachable first q → sys.bad q = false ∧
        ∀ ch ∈ sys.choices q, ∃ t, sys.next q ch = .state t) :
    S.NoEffectCausedBy ev p :=
  noEffectCausedBy_of_good laws hstart fun _ ⟨_, hr⟩ =>
    Check.Machine.machine_sound (breaks_lasting laws ev p) hoffers hstart hload hpass hr

end
end Logic
