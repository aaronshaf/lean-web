import Check.System

/-!
# Covered states

A proof that no run from a state breaks the property or gets stuck, put together from the states that its choices
lead to (spec 050 FR10). Each state of a finished search is one theorem, so no single one needs the kernel to follow
more than one part of the runs.
-/

namespace Check

/-- No run from this state breaks the property or gets stuck: what `Check.sound` and `Check.certificate_sound` say of
the start of a finished search. -/
def Covered (sys : System) (s : sys.State) : Prop :=
  ∀ t, sys.Reachable s t → sys.bad t = false ∧ ∀ ch ∈ sys.choices t, ∃ u, sys.next t ch = .state u

/-- Each of these choices leads from `s` to a covered state. -/
def Follows (sys : System) (s : sys.State) : List sys.Choice → Prop
  | [] => True
  | ch :: chs => (∃ t, sys.next s ch = .state t ∧ Covered sys t) ∧ Follows sys s chs

variable {sys : System}

theorem Follows.mem {s : sys.State} : ∀ {chs : List sys.Choice}, Follows sys s chs →
    ∀ ch ∈ chs, ∃ t, sys.next s ch = .state t ∧ Covered sys t
  | c :: chs, h, ch, hch => by
    cases hch with
    | head => exact h.1
    | tail _ hch => exact h.2.mem ch hch

/-- spec 050 FR2, FR10: a state is covered when it does not break the property and all of its choices, as a list
written out, lead to covered states. -/
theorem Covered.of_follows {s : sys.State} {chs : List sys.Choice} (good : sys.bad s = false)
    (hchs : sys.choices s = chs) (h : Follows sys s chs) : Covered sys s := by
  intro t ⟨cs, hr⟩
  cases hr with
  | nil => exact ⟨good, fun ch hch => (h.mem ch (hchs ▸ hch)).imp fun _ h => h.1⟩
  | cons hch hn hr =>
    obtain ⟨u, hu, hx⟩ := h.mem _ (hchs ▸ hch)
    rw [hn] at hu
    cases hu
    exact hx t ⟨_, hr⟩

end Check
