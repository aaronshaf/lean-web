import Host.Cause

/-!
# The ledger

What every environment keeps in its state besides its own queues (spec 014 FR10): the causes so
far, the cause of the code that is running, the effects log, and the errors nobody caught. An
environment changes them only through the functions here, so an entry always has a cause that is in
the table.
-/

namespace Host

/-- An effect with why and when it happened (spec 014 FR5). -/
structure EffectEntry where
  effect : Effect
  cause  : CauseId
  step   : Nat
deriving DecidableEq, Repr, Hashable, Inhabited

/-- How an error reached the environment. -/
inductive ErrorKind where
  /-- a script, a callback or a listener threw and nothing caught it -/
  | exception
  /-- a promise was rejected and nothing handled it (`HostPromiseRejectionTracker`) -/
  | rejection
deriving DecidableEq, Repr, Hashable, Inhabited

/-- An error nothing caught (spec 001 FR3, spec 041 FR8). -/
structure ErrorReport where
  kind    : ErrorKind
  /-- the error's class, such as `TypeError`; empty when the thrown value is not an Error object -/
  name    : String
  /-- the thrown value as text -/
  message : String
  cause   : CauseId
  step    : Nat
deriving DecidableEq, Repr, Hashable, Inhabited

/-- What every environment keeps in its state (spec 014 FR10). -/
structure Ledger where
  causes  : Causes
  /-- the cause of the code that is running -/
  current : CauseId
  /-- newest first -/
  effects : List EffectEntry := []
  /-- newest first -/
  errors  : List ErrorReport := []
deriving DecidableEq, Repr, Hashable, Inhabited

namespace Ledger

/-- A run starts with one cause, the load, and it is running. -/
def start : Ledger :=
  { causes := ({} : Causes).add .load [], current := 0 }

/-- Record a new cause; its number is `l.causes.next`. The running code's cause does not change. -/
def spawn (l : Ledger) (origin : Origin) (parents : List CauseId) : Ledger :=
  { l with causes := l.causes.add origin parents }

/-- From here on, code runs because of `c`. -/
def enter (l : Ledger) (c : CauseId) : Ledger :=
  { l with current := c }

/-- Record a new cause and run because of it. -/
def begin (l : Ledger) (origin : Origin) (parents : List CauseId) : Ledger :=
  (l.spawn origin parents).enter l.causes.next

/-- Log an effect of the running code (spec 014 FR5). -/
def log (l : Ledger) (step : Nat) (e : Effect) : Ledger :=
  { l with effects := ⟨e, l.current, step⟩ :: l.effects }

/-- Record an error nothing caught. -/
def report (l : Ledger) (step : Nat) (kind : ErrorKind) (name message : String) : Ledger :=
  { l with errors := ⟨kind, name, message, l.current, step⟩ :: l.errors }

/-- What the functions above keep true: the causes are well formed, and every cause mentioned is
in the table. -/
structure WF (l : Ledger) : Prop where
  causes  : l.causes.WF
  current : l.current < l.causes.next
  effects : ∀ e ∈ l.effects, e.cause < l.causes.next
  errors  : ∀ e ∈ l.errors, e.cause < l.causes.next

theorem WF.start : start.WF where
  causes := Causes.WF.empty.add .load (by simp)
  current := Nat.lt_succ_self _
  effects := by simp [Ledger.start]
  errors := by simp [Ledger.start]

theorem WF.spawn {l : Ledger} (h : l.WF) (origin : Origin) {parents : List CauseId}
    (hp : ∀ p ∈ parents, p < l.causes.next) : (l.spawn origin parents).WF where
  causes := h.causes.add origin hp
  current := Nat.lt_succ_of_lt h.current
  effects e he := Nat.lt_succ_of_lt (h.effects e he)
  errors e he := Nat.lt_succ_of_lt (h.errors e he)

theorem WF.enter {l : Ledger} (h : l.WF) {c : CauseId} (hc : c < l.causes.next) :
    (l.enter c).WF where
  causes := h.causes
  current := hc
  effects := h.effects
  errors := h.errors

theorem WF.begin {l : Ledger} (h : l.WF) (origin : Origin) {parents : List CauseId}
    (hp : ∀ p ∈ parents, p < l.causes.next) : (l.begin origin parents).WF :=
  (h.spawn origin hp).enter (Nat.lt_succ_self _)

theorem WF.log {l : Ledger} (h : l.WF) (step : Nat) (e : Effect) : (l.log step e).WF where
  causes := h.causes
  current := h.current
  effects e' he := by
    cases he with
    | head => exact h.current
    | tail _ he => exact h.effects e' he
  errors := h.errors

theorem WF.report {l : Ledger} (h : l.WF) (step : Nat) (kind : ErrorKind) (name message : String) :
    (l.report step kind name message).WF where
  causes := h.causes
  current := h.current
  effects := h.effects
  errors e he := by
    cases he with
    | head => exact h.current
    | tail _ he => exact h.errors e he

/-- spec 014 FR5: every logged effect has a cause, and it is in the table. -/
theorem effect_has_cause {l : Ledger} (h : l.WF) :
    ∀ e ∈ l.effects, ∃ r ∈ l.causes.rows, r.cause.id = e.cause :=
  fun e he => h.causes.exists_row e.cause (h.effects e he)

/-- spec 014 FR5: an effect is logged with the cause of the code that is running. -/
theorem log_cause (l : Ledger) (step : Nat) (e : Effect) :
    (l.log step e).effects = ⟨e, l.current, step⟩ :: l.effects := rfl

end Ledger
end Host
