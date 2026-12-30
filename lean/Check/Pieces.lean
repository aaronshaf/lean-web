import Check.Covered
import Check.Machine
import Ecma.Machine.Step
import EcmaEngine.Model

/-!
# Runs in pieces

What the kernel evaluates to follow a run of the machine (spec 050 FR10): a number of steps without a choice, the
step that takes a choice, and whether a run waits for one. A theorem about a long run is a chain of theorems about
pieces of it, each between two configurations that are written out, because the kernel keeps everything it computes
until it is done with a theorem.
-/

namespace Check.Pieces

open Ecma Ecma.Machine Check.Machine EcmaEngine

variable {p : Profile} {H : HostOps (model p)}

/-- `n` steps without a choice; `none` when there is one on the way, or the run ends or stops. The parts of each
configuration are taken apart, so that the kernel does not keep unfinished computations inside others. -/
def steps (P : Program) : (n : Nat) → Config (model p) H → Option (Config (model p) H)
  | 0, c => some c
  | n + 1, c => match Machine.step P H c with
    | .next ⟨frames, context, agent, ⟨_, cells, _, _⟩, host, k⟩ => match k with
      | 0 => none
      | k + 1 => steps P n ⟨frames, context, agent, .of cells, host, k + 1⟩
    | _ => none

/-- The configuration after a choice; `none` where the choice is not allowed or the run does not wait. -/
def resume (P : Program) (c : Config (model p) H) (ch : H.Choice) : Option (Config (model p) H) :=
  match Machine.step P H c with
  | .needs _ k => k ch
  | _ => none

/-- Whether the next step needs a choice. -/
def waits (P : Program) (c : Config (model p) H) : Bool :=
  match Machine.step P H c with
  | .needs _ _ => true
  | _ => false

/-- With every budget of more than `n` steps, a run from `c` pauses at `q`. -/
def Pauses (step : Config (model p) H → StepResult (model p) H) (c : Config (model p) H) (n : Nat)
    (q : Paused (model p) H) : Prop :=
  ∀ b, n < b → advance step b c = .state q

variable {P : Program} {c d : Config (model p) H} {q : Paused (model p) H} {n m : Nat}

theorem Pauses.here (h : waits P c = true) : Pauses (Machine.step P H) c 0 (.waits c) := by
  intro b hb
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  unfold waits at h
  unfold advance
  split at h
  · next hs => simp only [hs]
  · cases h

theorem advance_steps {P : Program} : ∀ {n : Nat} {c d : Config (model p) H}, steps P n c = some d →
    ∀ b, advance (Machine.step P H) (n + b) c = advance (Machine.step P H) b d
  | 0, _, _, h, b => by
    simp only [steps, Option.some.injEq] at h
    rw [h, Nat.zero_add]
  | n + 1, c, d, h, b => by
    rw [Nat.add_right_comm]
    simp only [steps] at h
    split at h
    · next known texts _ _ hs =>
      split at h
      · cases h
      · simp only [advance, hs]
        rw [← Store.knowing known texts]
        exact advance_steps h b
    · cases h

/-- A piece of a run, in front of the rest of it. -/
theorem Pauses.after (h : steps P n c = some d) (hq : Pauses (Machine.step P H) d m q) :
    Pauses (Machine.step P H) c (n + m) q := by
  intro b hb
  obtain ⟨b, rfl⟩ : ∃ b', b = n + b' := ⟨b - n, by omega⟩
  rw [advance_steps h]
  exact hq b (by omega)

/-- Where a choice leads. -/
theorem next_of_pauses {e : Exploration (model p) H} {ch : H.Choice} (h : resume P c ch = some d)
    (hq : Pauses (Machine.step P H) d n q) (hn : Nat.blt n e.budget = true) :
    (system (Machine.step P H) e).next (.waits c) ch = .state q := by
  unfold resume at h
  simp only [system]
  split at h
  · next hs => simp only [hs, h]; exact hq _ (by simpa using hn)
  · cases h

/-- The state a run waits in is covered: it does not break the property, and its choices, written out, were
followed. -/
theorem covered_of {e : Exploration (model p) H} {chs : List H.Choice} (good : e.bad c = false)
    (hchs : e.offers c = chs) (h : Follows (system (Machine.step P H) e) (.waits c) chs) :
    Covered (system (Machine.step P H) e) (.waits c) :=
  .of_follows good hchs h

/-! ## With copies

The kernel runs copies of the functions above that it evaluates in fewer steps (`kernel_copy`); `f` stands for one, and
`hf` is its equation. -/

theorem Pauses.piece {f : Program → Nat → Config (model p) H → Option (Config (model p) H)}
    (hf : @steps p H = f) (h : f P n c = some d) (hq : Pauses (Machine.step P H) d m q) :
    Pauses (Machine.step P H) c (n + m) q := by
  subst hf
  exact hq.after h

theorem Pauses.wait {f : Program → Config (model p) H → Bool} (hf : @waits p H = f) (h : f P c = true) :
    Pauses (Machine.step P H) c 0 (.waits c) := by
  subst hf
  exact .here h

theorem next_of_piece {f : Program → Config (model p) H → H.Choice → Option (Config (model p) H)}
    (hf : @resume p H = f) {e : Exploration (model p) H} {ch : H.Choice} (h : f P c ch = some d)
    (hq : Pauses (Machine.step P H) d n q) (hn : Nat.blt n e.budget = true) :
    (system (Machine.step P H) e).next (.waits c) ch = .state q := by
  subst hf
  exact next_of_pauses h hq hn

/-! ## What a proof is about -/

/-- A configuration that the runs of a program start from, and what to explore of them. The configuration is a function
of the program, because the kernel runs a literal copy of the program. -/
structure Scenario (p : Profile) (H : HostOps (model p)) where
  start   : Program → Config (model p) H
  explore : Exploration (model p) H

/-- Every run of the program in the scenario was followed: it gets to a first pause, and none breaks the property or
gets stuck from there on. This says something about the configurations where a run pauses. `Check.Machine.machine_sound` has the
rest: it takes this, a property that stays broken once it is (`Lasting`) and a scenario that offers every choice that it allows,
and says that no configuration on the way breaks the property. -/
def Scenario.Passes (S : Scenario p H) (P : Program) : Prop :=
  ∃ n first, Pauses (Machine.step P H) (S.start P) n (.waits first) ∧
    Covered (system (Machine.step P H) S.explore) (.waits first)

end Check.Pieces
