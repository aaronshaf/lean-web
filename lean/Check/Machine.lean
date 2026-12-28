import Check.System
import Ecma.Machine.Config

/-!
# The JavaScript machine as a system with choices

The checker's states are the configurations where the machine waits for a choice, and those where a
run ended (spec 050, Terms). Between two of them the machine runs by itself, and so does the checker:
`advance` follows `Machine.step` until the next one. A run that uses up its step budget on the way, or
stops, is reported as stuck, never as covered (spec 002 FR13).

The step function is a parameter here, so the checker depends on the machine only through the types of
spec 011: `step` is `Machine.step P H`, or a layer covered by its simulation theorem (spec 050 FR1).
-/

namespace Check.Machine

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M}

/-! ## Runs of the machine -/

/-- `Reaches step within c cs d`: the machine goes from `c` to `d`, taking the choices `cs`, each one
within the scenario's bounds where it is made. -/
inductive Reaches (step : Config M H → StepResult M H) (within : Config M H → H.Choice → Prop) :
    Config M H → List H.Choice → Config M H → Prop
  | refl (c : Config M H) : Reaches step within c [] c
  | next {c c' d : Config M H} {cs : List H.Choice} :
      step c = .next c' → Reaches step within c' cs d → Reaches step within c cs d
  | choose {c c₀ c' d : Config M H} {cs : List H.Choice} {ch : H.Choice}
      {k : H.Choice → Option (Config M H)} :
      step c = .needs c₀ k → within c ch → k ch = some c' → Reaches step within c' cs d →
        Reaches step within c (ch :: cs) d

/-- Runs one after the other. -/
theorem Reaches.trans {step : Config M H → StepResult M H} {within : Config M H → H.Choice → Prop}
    {c d e : Config M H} {cs ds : List H.Choice} (h₁ : Reaches step within c cs d)
    (h₂ : Reaches step within d ds e) : Reaches step within c (cs ++ ds) e := by
  induction h₁ with
  | refl => exact h₂
  | next hs _ ih => exact .next hs (ih h₂)
  | choose hs hw hk _ ih => exact .choose hs hw hk (ih h₂)

/-! ## The system -/

/-- A configuration where the checker stops to look: the run waits for a choice, or it is over. -/
inductive Paused (M : Model) (H : HostOps M) where
  /-- the next step of `c` needs a choice -/
  | waits (c : Config M H)
  /-- the main algorithm returned `v` -/
  | ended (v : Value M) (c : Config M H)

/-- The configuration of a paused run. -/
def Paused.config : Paused M H → Config M H
  | .waits c => c
  | .ended _ c => c

/-- Why a run stopped, as text. -/
def describe : Stop → String
  | .assertionFailed alg step => s!"assertion failed in {alg.toString} at step {step}"
  | .limit which => s!"limit reached: {which.toString}"
  | .invalidChoice => "a choice that is not allowed here"
  | .unsupported what => s!"not implemented yet: {what.toString}"
  | .stuck alg step why => s!"no meaning for a step: {why.toString}, in {alg.toString} at step {step}"

/-- Run until a choice is needed or the run is over, at most `budget` steps. -/
def advance (step : Config M H → StepResult M H) : (budget : Nat) → Config M H → Next (Paused M H)
  | 0, _ => .stuck "out of steps"
  | budget + 1, c =>
    match step c with
    | .next c' => advance step budget c'
    | .needs .. => .state (.waits c)
    | .done v c' => .state (.ended v c')
    | .stop why _ => .stuck (describe why)

/-- What a check explores besides the machine: which choices it tries, how far a run may go between
two of them, and what counts as a violation. -/
structure Exploration (M : Model) (H : HostOps M) where
  /-- the choices to try where the run waits -/
  offers : Config M H → List H.Choice
  /-- steps between two choices -/
  budget : Nat
  bad    : Config M H → Bool

/-- The machine with an exploration, as a system the search runs on. -/
def system (step : Config M H → StepResult M H) (e : Exploration M H) : System where
  State := Paused M H
  Choice := H.Choice
  choices
    | .waits c => e.offers c
    | .ended _ _ => []
  next
    | .waits c, ch =>
      match step c with
      | .needs _ k =>
        match k ch with
        | some c' => advance step e.budget c'
        | none => .stuck (describe .invalidChoice)
      | _ => .stuck "the run does not wait for a choice"
    | .ended _ _, _ => .stuck "the run is over"
  bad p := e.bad p.config

/-! ## The system's runs are the machine's -/

section Theorems
variable {step : Config M H → StepResult M H} {e : Exploration M H}
  {within : Config M H → H.Choice → Prop}

/-- Where `advance` stops is reached by steps without choices, up to the step that ends the run. -/
theorem advance_reaches : ∀ {budget : Nat} {c : Config M H} {p : Paused M H},
    advance step budget c = .state p →
      match p with
      | .waits d => Reaches step within c [] d ∧ ∃ c₀ k, step d = .needs c₀ k
      | .ended v d => ∃ c', Reaches step within c [] c' ∧ step c' = .done v d
  | 0, _, _, h => by simp [advance] at h
  | budget + 1, c, p, h => by
    simp only [advance] at h
    cases hs : step c with
    | next c' =>
      simp only [hs] at h
      have := advance_reaches h
      cases p with
      | waits d => exact ⟨.next hs this.1, this.2⟩
      | ended v d => exact ⟨this.choose, .next hs this.choose_spec.1, this.choose_spec.2⟩
    | needs c₀ k => simp only [hs] at h; cases h; exact ⟨.refl _, c₀, k, hs⟩
    | done v d => simp only [hs] at h; cases h; exact ⟨c, .refl _, hs⟩
    | stop why d => simp only [hs] at h; cases h

/-- spec 050 FR1: a state the search visits is a configuration the machine reaches from the start by
the same choices, up to the step that ends the run. -/
theorem machine_reachable {budget : Nat} {start : Config M H} {p q : (system step e).State}
    {cs : List (system step e).Choice} (hw : ∀ c, ∀ ch ∈ e.offers c, within c ch)
    (hp : advance step budget start = .state p) (h : (system step e).Run p cs q) :
    match q with
    | .waits d => Reaches step within start cs d
    | .ended v d => ∃ c', Reaches step within start cs c' ∧ step c' = .done v d := by
  -- from a pause on, along the search's run
  have along : ∀ {p q : (system step e).State} {cs : List (system step e).Choice},
      (system step e).Run p cs q →
      ∀ {c : Config M H}, p = .waits c →
        match q with
        | .waits d => Reaches step within c cs d
        | .ended v d => ∃ c', Reaches step within c cs c' ∧ step c' = .done v d := by
    intro p q cs h
    induction h with
    | nil p => rintro c rfl; exact .refl _
    | @cons p t u ch cs hch hn hrun ih =>
      rintro c rfl
      simp only [system] at hn hch
      cases hs : step c with
      | next _ => simp [hs] at hn
      | done _ _ => simp [hs] at hn
      | stop _ _ => simp [hs] at hn
      | needs c₀ k =>
        simp only [hs] at hn
        cases hk : k ch with
        | none => simp [hk] at hn
        | some c' =>
          simp only [hk] at hn
          have ha := advance_reaches (within := within) hn
          cases t with
          | ended v d =>
            -- nothing follows the end of a run
            obtain ⟨rfl, rfl⟩ := hrun.of_no_choices rfl
            exact ⟨ha.choose, .choose hs (hw c ch hch) hk ha.choose_spec.1, ha.choose_spec.2⟩
          | waits d =>
            have := ih rfl
            cases u with
            | waits u => exact .choose hs (hw c ch hch) hk (ha.1.trans this)
            | ended v u =>
              exact ⟨this.choose, .choose hs (hw c ch hch) hk (ha.1.trans this.choose_spec.1),
                this.choose_spec.2⟩
  have ha := advance_reaches (within := within) hp
  cases p with
  | waits c =>
    have := along h rfl
    cases q with
    | waits d => exact ha.1.trans this
    | ended v d => exact ⟨this.choose, ha.1.trans this.choose_spec.1, this.choose_spec.2⟩
  | ended v c =>
    obtain ⟨rfl, rfl⟩ := h.of_no_choices rfl
    exact ha

/-- What a violation test needs so that looking only where runs pause misses nothing: a violation
stays one as the run goes on. Tests on the effects log have it, since the log only grows. `inv` is
what is true of every configuration of a run and makes it so. -/
structure Lasting (step : Config M H → StepResult M H) (inv : Config M H → Prop)
    (bad : Config M H → Bool) : Prop where
  next : ∀ {c c'}, inv c → step c = .next c' → inv c' ∧ (bad c = true → bad c' = true)
  choose : ∀ {c c₀ k ch c'}, inv c → step c = .needs c₀ k → k ch = some c' → inv c'
  done : ∀ {c v c'}, inv c → step c = .done v c' → bad c = true → bad c' = true

/-- A configuration is no violation when the next pause is not. -/
theorem good_before {inv : Config M H → Prop} (hl : Lasting step inv e.bad) :
    ∀ {budget : Nat} {c : Config M H} {p : Paused M H}, inv c → advance step budget c = .state p →
      e.bad p.config = false → e.bad c = false
  | 0, _, _, _, h, _ => by simp [advance] at h
  | budget + 1, c, p, hi, h, hb => by
    simp only [advance] at h
    cases hs : step c with
    | next c' =>
      simp only [hs] at h
      have hc' := good_before hl (hl.next hi hs).1 h hb
      cases hbc : e.bad c with
      | false => rfl
      | true => rw [(hl.next hi hs).2 hbc] at hc'; cases hc'
    | needs c₀ k => simp only [hs] at h; cases h; exact hb
    | done v c' =>
      simp only [hs] at h
      cases h
      cases hbc : e.bad c with
      | false => rfl
      | true => rw [Paused.config, hl.done hi hs hbc] at hb; cases hb
    | stop why c' => simp only [hs] at h; cases h

/-- spec 050 FR2, for the machine: when no run of the system breaks the property or gets stuck (which is
what `Check.sound` and `Check.certificate_sound` give), no configuration the machine reaches within the
scenario breaks it, in the middle of a task included. -/
theorem machine_sound {inv : Config M H → Prop} (hl : Lasting step inv e.bad)
    (hoffers : ∀ {c c₀ k ch}, step c = .needs c₀ k → within c ch → (k ch).isSome → ch ∈ e.offers c)
    {budget : Nat} {start : Config M H} {p : Paused M H} (hi : inv start)
    (hp : advance step budget start = .state p)
    (hpass : ∀ q, (system step e).Reachable p q → (system step e).bad q = false ∧
      ∀ ch ∈ (system step e).choices q, ∃ t, (system step e).next q ch = .state t)
    {cs : List H.Choice} {d : Config M H} (hd : Reaches step within start cs d) :
    e.bad d = false := by
  -- a configuration whose next pause is a state of the search
  have from_pause : ∀ {c d : Config M H} {cs : List H.Choice}, Reaches step within c cs d → inv c →
      ∀ {budget : Nat} {q : Paused M H}, advance step budget c = .state q →
        (system step e).Reachable p q → e.bad d = false := by
    intro c d cs h
    induction h with
    | refl c =>
      intro hi budget q hq hr
      exact good_before hl hi hq (hpass q hr).1
    | @next c c' d cs hs _ ih =>
      intro hi budget q hq hr
      cases budget with
      | zero => simp [advance] at hq
      | succ budget =>
        simp only [advance, hs] at hq
        exact ih (hl.next hi hs).1 hq hr
    | @choose c c₀ c' d cs ch k hs hw hk _ ih =>
      intro hi budget q hq hr
      cases budget with
      | zero => simp [advance] at hq
      | succ budget =>
        simp only [advance, hs] at hq
        cases hq
        have hch : ch ∈ (system step e).choices (.waits c) := hoffers hs hw (by simp [hk])
        obtain ⟨t, ht⟩ := (hpass _ hr).2 ch hch
        obtain ⟨cs', hrun⟩ := hr
        have hr' : (system step e).Reachable p t := ⟨_, hrun.snoc hch ht⟩
        have ht' : advance step e.budget c' = .state t := by
          simpa [system, hs, hk] using ht
        exact ih (hl.choose hi hs hk) ht' hr'
  exact from_pause hd hi hp ⟨[], .nil _⟩

end Theorems
end Check.Machine
