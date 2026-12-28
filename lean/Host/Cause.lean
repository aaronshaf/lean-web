import Host.Choice

/-!
# Causes

Why a piece of code is running (spec 014 FR4, FR6). Every task, job, timer callback, listener call
and response has a cause, and a cause names every cause it follows from, so "no request because of
this click" is a statement about the ancestors of the requests' causes.
-/

namespace Host

/-- A cause's number: how many causes the run had before it. -/
abbrev CauseId := Nat

/-- What a cause is: the event that came from outside, or the kind of work that code set up. -/
inductive Origin where
  /-- the page or the program was loaded; every run's first cause -/
  | load
  | moduleEvaluation
  | userEvent (ev : UserEvent)
  | timer (timerId : Nat)
  | response (requestId : Nat)
  /-- a message arrived on a port -/
  | message (port : Nat)
  /-- a promise job: its parents are the code that settled the promise and the code that registered
  the reaction -/
  | promiseJob
  /-- a `queueMicrotask` callback -/
  | microtask
  /-- a task an algorithm of the environment queued -/
  | task
  /-- a call of an event listener: its parents are the dispatch and the registration -/
  | listener
  | animationFrame
  /-- a file or socket operation in Node finished -/
  | io (op : Nat)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Why code is running: what started it and every cause it follows from. A user event and the load
have no parents. -/
structure Cause where
  id      : CauseId
  origin  : Origin
  parents : List CauseId
deriving DecidableEq, Repr, Hashable, Inhabited

/-- A cause in a run's table, with the set of its ancestors (itself included) as the bits of a
number, so "is `b` an ancestor of `a`" is one bit test. -/
structure CauseRow where
  cause     : Cause
  ancestors : Nat
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The causes of a run so far, newest first, and the number the next one gets. -/
structure Causes where
  rows : List CauseRow := []
  next : CauseId := 0
deriving DecidableEq, Repr, Hashable, Inhabited


/-- `causedBy t a b`: `b` is `a` or one of its ancestors through any contributor (spec 014 FR6).
"Caused by X" means this and nothing else, everywhere in the project. -/
inductive causedBy (t : Causes) : CauseId → CauseId → Prop
  | refl (a : CauseId) : causedBy t a a
  | parent {a p b : CauseId} {r : CauseRow} :
      r ∈ t.rows → r.cause.id = a → p ∈ r.cause.parents → causedBy t p b → causedBy t a b

/-- spec 014 FR6: causes chain. -/
theorem causedBy_trans {t : Causes} {a b c : CauseId} (h₁ : causedBy t a b) (h₂ : causedBy t b c) :
    causedBy t a c := by
  induction h₁ with
  | refl => exact h₂
  | parent hr ha hp _ ih => exact .parent hr ha hp (ih h₂)

namespace Causes

/-- The ancestors of the cause numbered `a`, itself included, as bits. -/
def ancestorsIn : List CauseRow → CauseId → Nat
  | [], _ => 0
  | r :: rs, a => match Nat.beq r.cause.id a with
    | true => r.ancestors
    | false => ancestorsIn rs a

/-- The union of the ancestors of several causes. -/
def unionIn (rows : List CauseRow) : List CauseId → Nat
  | [] => 0
  | p :: ps => Nat.lor (ancestorsIn rows p) (unionIn rows ps)

/-- Add a cause; its number is `t.next`. -/
def add (t : Causes) (origin : Origin) (parents : List CauseId) : Causes :=
  { rows := ⟨⟨t.next, origin, parents⟩,
      Nat.lor (Nat.shiftLeft 1 t.next) (unionIn t.rows parents)⟩ :: t.rows
    next := Nat.succ t.next }

/-- Whether `b` is `a` or one of its ancestors: the test the checker runs. -/
def isCausedBy (t : Causes) (a b : CauseId) : Bool :=
  match Nat.beq a b with
  | true => true
  | false => Nat.testBit (ancestorsIn t.rows a) b

/-- A cause and all its ancestors, newest first: the chain a report prints. -/
def chain (t : Causes) (a : CauseId) : List Cause :=
  (t.rows.filter fun r => t.isCausedBy a r.cause.id).map (·.cause)

/-- What `add` keeps true when the parents already exist: numbers count down to 0, parents are
older, and the bits are the ancestors. -/
inductive WellFormed : List CauseRow → Nat → Prop
  | nil : WellFormed [] 0
  | cons {rows : List CauseRow} {n : Nat} {origin : Origin} {parents : List CauseId} :
      WellFormed rows n → (∀ p ∈ parents, p < n) →
      WellFormed (⟨⟨n, origin, parents⟩,
        Nat.lor (Nat.shiftLeft 1 n) (unionIn rows parents)⟩ :: rows) (n + 1)

/-- The table is well formed. -/
def WF (t : Causes) : Prop := WellFormed t.rows t.next

theorem WF.empty : WF {} := .nil

/-- Adding a cause whose parents exist keeps the table well formed. -/
theorem WF.add {t : Causes} (h : t.WF) (origin : Origin) {parents : List CauseId}
    (hp : ∀ p ∈ parents, p < t.next) : (t.add origin parents).WF :=
  .cons h hp

theorem WellFormed.id_lt {rows : List CauseRow} {n : Nat} (h : WellFormed rows n) :
    ∀ r ∈ rows, r.cause.id < n := by
  induction h with
  | nil => intro r hr; cases hr
  | cons _ _ ih =>
    intro r hr
    cases hr with
    | head => exact Nat.lt_succ_self _
    | tail _ hr => exact Nat.lt_succ_of_lt (ih r hr)

theorem WellFormed.parent_lt {rows : List CauseRow} {n : Nat} (h : WellFormed rows n) :
    ∀ r ∈ rows, ∀ p ∈ r.cause.parents, p < r.cause.id := by
  induction h with
  | nil => intro r hr; cases hr
  | cons _ hp ih =>
    intro r hr
    cases hr with
    | head => exact hp
    | tail _ hr => exact ih r hr

/-- A number has one row. -/
theorem WellFormed.row_unique {rows : List CauseRow} {n : Nat} (h : WellFormed rows n)
    {r r' : CauseRow} (hr : r ∈ rows) (hr' : r' ∈ rows) (hid : r.cause.id = r'.cause.id) : r = r' := by
  induction h with
  | nil => cases hr
  | cons hw _ ih =>
    cases hr with
    | head =>
      cases hr' with
      | head => rfl
      | tail _ hr' => exact absurd hid (Nat.ne_of_gt (hw.id_lt r' hr'))
    | tail _ hr =>
      cases hr' with
      | head => exact absurd hid (Nat.ne_of_lt (hw.id_lt r hr))
      | tail _ hr' => exact ih hr hr'

/-- Older rows give the same ancestors in a longer table. -/
theorem ancestorsIn_cons_of_lt {rows : List CauseRow} {n a : Nat} (origin : Origin)
    (parents : List CauseId) (m : Nat) (ha : a < n) :
    ancestorsIn (⟨⟨n, origin, parents⟩, m⟩ :: rows) a = ancestorsIn rows a := by
  have : Nat.beq n a = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  simp [ancestorsIn, this]

theorem testBit_unionIn {rows : List CauseRow} {ps : List CauseId} {b : Nat} :
    (unionIn rows ps).testBit b = true ↔ ∃ p ∈ ps, (ancestorsIn rows p).testBit b = true := by
  induction ps with
  | nil => simp [unionIn]
  | cons p ps ih =>
    have : (unionIn rows (p :: ps)).testBit b =
        ((ancestorsIn rows p).testBit b || (unionIn rows ps).testBit b) := Nat.testBit_or ..
    simp [this, ih]

/-- What a row's bits mean: itself, and the bits of its parents. -/
theorem WellFormed.bits {rows : List CauseRow} {n : Nat} (h : WellFormed rows n) :
    ∀ r ∈ rows, ancestorsIn rows r.cause.id = r.ancestors ∧
      ∀ b, r.ancestors.testBit b = true ↔
        b = r.cause.id ∨ ∃ p ∈ r.cause.parents, (ancestorsIn rows p).testBit b = true := by
  induction h with
  | nil => intro r hr; cases hr
  | @cons rows n origin parents hw hp ih =>
    -- the bits of an older cause do not change when a row is added
    have older : ∀ a, a < n → ancestorsIn (⟨⟨n, origin, parents⟩,
        Nat.lor (Nat.shiftLeft 1 n) (unionIn rows parents)⟩ :: rows) a = ancestorsIn rows a :=
      fun a ha => ancestorsIn_cons_of_lt origin parents _ ha
    intro r hr
    cases hr with
    | head =>
      refine ⟨by simp [ancestorsIn], fun b => ?_⟩
      have h₁ : (Nat.lor (Nat.shiftLeft 1 n) (unionIn rows parents)).testBit b =
          ((Nat.shiftLeft 1 n).testBit b || (unionIn rows parents).testBit b) := Nat.testBit_or ..
      have h₂ : (Nat.shiftLeft 1 n).testBit b = decide (n = b) := by
        have : Nat.shiftLeft 1 n = 2 ^ n := by
          show 1 <<< n = 2 ^ n
          rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [this, Nat.testBit_two_pow]
      simp only [h₁, h₂, Bool.or_eq_true, decide_eq_true_eq, testBit_unionIn]
      constructor
      · rintro (rfl | ⟨p, hpm, hb⟩)
        · exact .inl rfl
        · exact .inr ⟨p, hpm, by rw [older p (hp p hpm)]; exact hb⟩
      · rintro (rfl | ⟨p, hpm, hb⟩)
        · exact .inl rfl
        · exact .inr ⟨p, hpm, by rw [older p (hp p hpm)] at hb; exact hb⟩
    | tail _ hr =>
      have hlt := hw.id_lt r hr
      obtain ⟨h₁, h₂⟩ := ih r hr
      refine ⟨by rw [older _ hlt]; exact h₁, fun b => ?_⟩
      rw [h₂ b]
      constructor
      · rintro (rfl | ⟨p, hpm, hb⟩)
        · exact .inl rfl
        · exact .inr ⟨p, hpm, by
            rw [older p (Nat.lt_trans (hw.parent_lt r hr p hpm) hlt)]; exact hb⟩
      · rintro (rfl | ⟨p, hpm, hb⟩)
        · exact .inl rfl
        · exact .inr ⟨p, hpm, by
            rw [older p (Nat.lt_trans (hw.parent_lt r hr p hpm) hlt)] at hb; exact hb⟩

/-- A number below the next one has a row. -/
theorem WellFormed.exists_row {rows : List CauseRow} {n : Nat} (h : WellFormed rows n) :
    ∀ a < n, ∃ r ∈ rows, r.cause.id = a := by
  induction h with
  | nil => intro a ha; cases ha
  | @cons rows n origin parents _ _ ih =>
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · obtain ⟨r, hr, h⟩ := ih a ha
      exact ⟨r, .tail _ hr, h⟩
    · exact ⟨_, .head _, rfl⟩

/-- A number the table does not have has no ancestors. -/
theorem WellFormed.ancestorsIn_eq_zero {rows : List CauseRow} {n : Nat} (h : WellFormed rows n)
    {a : Nat} (ha : n ≤ a) : ancestorsIn rows a = 0 := by
  induction h with
  | nil => rfl
  | @cons rows n origin parents _ _ ih =>
    have : Nat.beq n a = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    simp only [ancestorsIn, this]
    exact ih (by omega)

/-- spec 014 FR6: the bit test the checker and the kernel run says exactly what `causedBy` says. -/
theorem causedBy_iff_isCausedBy {t : Causes} (h : t.WF) (a b : CauseId) :
    causedBy t a b ↔ t.isCausedBy a b = true := by
  have test : ∀ a b, t.isCausedBy a b = true ↔
      a = b ∨ (ancestorsIn t.rows a).testBit b = true := by
    intro a b
    unfold isCausedBy
    cases hab : Nat.beq a b with
    | true => simp [Nat.eq_of_beq_eq_true hab]
    | false =>
      have : a ≠ b := Nat.ne_of_beq_eq_false hab
      simp [this]
  rw [test]
  constructor
  · intro hc
    induction hc with
    | refl => exact .inl rfl
    | @parent a p b r hr ha hp hc ih =>
      subst ha
      obtain ⟨h₁, h₂⟩ := h.bits r hr
      refine .inr ?_
      rw [h₁, h₂]
      refine .inr ⟨p, hp, ?_⟩
      rcases ih with rfl | ih
      · -- the parent itself: its own bit is set
        have hlt : p < t.next := Nat.lt_trans (h.parent_lt r hr p hp) (h.id_lt r hr)
        obtain ⟨r', hr', hid⟩ := h.exists_row p hlt
        obtain ⟨h₁', h₂'⟩ := h.bits r' hr'
        rw [hid] at h₁' h₂'
        rw [h₁', h₂']
        exact .inl rfl
      · exact ih
  · rintro (rfl | hb)
    · exact .refl a
    · induction a using Nat.strongRecOn with
      | ind a ih =>
        by_cases hlt : a < t.next
        · obtain ⟨r, hr, hid⟩ := h.exists_row a hlt
          obtain ⟨h₁, h₂⟩ := h.bits r hr
          rw [hid] at h₁ h₂
          rw [h₁, h₂] at hb
          rcases hb with rfl | ⟨p, hp, hb⟩
          · exact .refl _
          · exact .parent hr hid hp (ih p (hid ▸ h.parent_lt r hr p hp) hb)
        · rw [h.ancestorsIn_eq_zero (Nat.le_of_not_lt hlt)] at hb
          simp at hb

end Causes
end Host
