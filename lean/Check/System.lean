/-!
# Systems with choices

What the checker explores (spec 050): states where something outside the program has to be chosen,
the choices to try there, and what each one leads to. The JavaScript machine is one such system
(`Check.Machine`); the search and its theorems are about any of them.
-/

namespace Check

/-- What a choice leads to. -/
inductive Next (State : Type) where
  /-- the next state that needs a choice, or the end of the run (a state without choices) -/
  | state (s : State)
  /-- the run cannot go on, and why: it ran out of steps, hit a limit, or reached something that is
  not modeled. A search that meets one never reports a pass (spec 002 FR13). -/
  | stuck (why : String)
deriving Repr, Inhabited

/-- A system whose runs depend on choices, and the property to check. -/
structure System where
  State   : Type
  Choice  : Type
  /-- the choices the scenario allows in a state, within its bounds; none when the run is over -/
  choices : State → List Choice
  next    : State → Choice → Next State
  /-- whether a state breaks the property -/
  bad     : State → Bool

namespace System
variable {sys : System}

/-- `sys.Run s cs t`: from `s`, the choices `cs` lead to `t`, each one allowed where it is made. -/
inductive Run (sys : System) : sys.State → List sys.Choice → sys.State → Prop
  | nil (s : sys.State) : Run sys s [] s
  | cons {s t u : sys.State} {ch : sys.Choice} {cs : List sys.Choice} :
      ch ∈ sys.choices s → sys.next s ch = .state t → Run sys t cs u → Run sys s (ch :: cs) u

/-- `s` is reached by some run from `start`. -/
def Reachable (sys : System) (start s : sys.State) : Prop := ∃ cs, sys.Run start cs s

/-- One more choice at the end of a run. -/
theorem Run.snoc {s t u : sys.State} {cs : List sys.Choice} {ch : sys.Choice} (h : sys.Run s cs t)
    (hch : ch ∈ sys.choices t) (hn : sys.next t ch = .state u) : sys.Run s (cs ++ [ch]) u := by
  induction h with
  | nil => exact .cons hch hn (.nil _)
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ (ih hch hn)

/-- A run is its last choice after a shorter run. -/
theorem Run.eq_snoc {s u : sys.State} {cs : List sys.Choice} {ch : sys.Choice}
    (h : sys.Run s (cs ++ [ch]) u) :
    ∃ t, sys.Run s cs t ∧ ch ∈ sys.choices t ∧ sys.next t ch = .state u := by
  induction cs generalizing s with
  | nil =>
    cases h with
    | cons h₁ h₂ h₃ =>
      cases h₃
      exact ⟨s, .nil s, h₁, h₂⟩
  | cons c cs ih =>
    cases h with
    | cons h₁ h₂ h₃ =>
      obtain ⟨t, ht, h⟩ := ih h₃
      exact ⟨t, .cons h₁ h₂ ht, h⟩

/-- Nothing follows a state without choices. -/
theorem Run.of_no_choices {s t : sys.State} {cs : List sys.Choice} (h : sys.Run s cs t)
    (hs : sys.choices s = []) : cs = [] ∧ t = s := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hch _ _ => rw [hs] at hch; cases hch

/-- A choice stream determines the state it leads to (spec 001 FR2). -/
theorem Run.deterministic {s t u : sys.State} {cs : List sys.Choice} (h₁ : sys.Run s cs t)
    (h₂ : sys.Run s cs u) : t = u := by
  induction h₁ with
  | nil => cases h₂; rfl
  | cons _ hn _ ih =>
    cases h₂ with
    | cons _ hn' h => rw [hn] at hn'; cases hn'; exact ih h

/-- Replay a choice stream: the state it leads to, or why it does not. -/
def replay [DecidableEq sys.Choice] : sys.State → List sys.Choice → Except String sys.State
  | s, [] => .ok s
  | s, ch :: cs =>
    if ch ∈ sys.choices s then
      match sys.next s ch with
      | .state t => replay t cs
      | .stuck why => .error why
    else .error "a choice that is not allowed here"

/-- spec 050 FR8: replaying a choice stream finds exactly the runs of the system. -/
theorem replay_iff_run [DecidableEq sys.Choice] {s t : sys.State} {cs : List sys.Choice} :
    sys.replay s cs = .ok t ↔ sys.Run s cs t := by
  induction cs generalizing s with
  | nil =>
    simp only [replay]
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | cons ch cs ih =>
    simp only [replay]
    split
    · rename_i hch
      cases hn : sys.next s ch with
      | state u =>
        simp only [ih]
        constructor
        · exact .cons hch hn
        · intro h
          cases h with
          | cons _ hn' h => rw [hn] at hn'; cases hn'; exact h
      | stuck why =>
        simp only [reduceCtorEq, false_iff]
        intro h
        cases h with
        | cons _ hn' _ => rw [hn] at hn'; cases hn'
    · rename_i hch
      simp only [reduceCtorEq, false_iff]
      intro h
      cases h with
      | cons h _ _ => exact hch h

/-- Two outcomes that a canonical form `key` cannot tell apart. -/
def SameNext {K : Type} (sys : System) (key : sys.State → K) : Next sys.State → Next sys.State → Prop
  | .state s, .state t => key s = key t ∧ sys.bad s = sys.bad t
  | .stuck _, .stuck _ => True
  | _, _ => False

/-- What makes a canonical form safe to search with (spec 050 FR5): from two states with the same
canonical form that are not violations, matching choices lead to states with the same canonical
form, and one is a violation when the other is. -/
structure Canonical {K : Type} (sys : System) (key : sys.State → K) : Prop where
  step : ∀ {s t : sys.State}, key s = key t → sys.bad s = false → sys.bad t = false →
    ∀ ch ∈ sys.choices s, ∃ ch' ∈ sys.choices t, sys.SameNext key (sys.next s ch) (sys.next t ch')

/-- States as they are are always a safe canonical form. -/
theorem Canonical.id (sys : System) : sys.Canonical (fun s => s) where
  step := by
    rintro s t rfl _ _ ch hch
    refine ⟨ch, hch, ?_⟩
    show sys.SameNext (fun s => s) (sys.next s ch) (sys.next s ch)
    cases sys.next s ch with
    | state => exact ⟨rfl, rfl⟩
    | stuck => trivial

end System
end Check
