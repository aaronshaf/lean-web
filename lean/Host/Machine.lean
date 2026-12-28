import Ecma.Machine.Run
import Host.Interface

/-!
# The machine changes the host only through its operations

`Machine.host_only_through_op` (spec 014 FR10): a step leaves the host's state alone unless it is a call
of a host-defined operation, and then the new state is the one the operation answered. What every
operation of an environment keeps, every run of the machine keeps, so facts about effects and causes
are proved once, about the operations.
-/

namespace Ecma.Machine

open Notation Host

variable {M : Model} {P : Program} {H : HostOps M}

theorem startProc_host {p : Proc} {args : List (Value M)} {lenient : Bool}
    {frames : List (Frame M.toSorts)} {dst : Nat} {c c' : Config M H}
    (h : startProc p args lenient frames dst c = .ok c') : c'.host = c.host := by
  unfold startProc at h
  split at h
  · cases h; rfl
  · cases h

/-- spec 014 FR10: a step changes the host's state only through `HostOps.op`. -/
theorem host_only_through_op {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') :
    c'.host = c.host ∨ ∃ alg args σ, Leads c'.host (H.op alg args (c.steps + 1) σ c.host) := by
  cases h with
  | host _ _ _ _ _ ho => exact .inr ⟨_, _, _, by rw [ho]; rfl⟩
  | hostCall _ _ _ _ _ ho _ hc =>
    have hh := startProc_host hc
    exact .inr ⟨_, _, _, by rw [ho]; exact hh⟩
  | hostChoice _ _ _ _ _ ho hx => exact .inr ⟨_, _, _, by rw [ho]; exact ⟨_, _, _, hx⟩⟩
  | call _ _ _ _ _ hc =>
    have hh := startProc_host hc
    exact .inl hh
  | _ => exact .inl rfl

theorem returnTo_done {fs : List (Frame M.toSorts)} {dst : Nat} {v w : Value M} {c c' : Config M H}
    (h : returnTo fs dst v c = .done w c') : deliver fs dst v = none ∧ c'.host = c.host := by
  unfold returnTo at h
  split at h
  · cases h
  · next hd => cases h; exact ⟨hd, rfl⟩

/-- The step that ends a run does not change the host's state. -/
theorem done_host {c c' : Config M H} {v : Value M} (h : step P H c = .done v c') :
    c'.host = c.host := by
  unfold step at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  next l _ =>
  obtain ⟨p, i⟩ := l
  cases i with
  | ret e =>
    simp only [exec] at h
    split at h
    · exact (returnTo_done h).2
    · cases h
  | returnIfAbrupt d e =>
    simp only [exec] at h
    split at h
    · split at h
      · cases h
      · exact (returnTo_done h).2
    · cases h
    · cases h
  | call d f args =>
    -- a call returns to the activation that made it, so it never ends the run
    simp only [exec] at h
    split at h
    case h_2 => cases h
    split at h
    · split at h
      · exact absurd (returnTo_done h).1 (by simp [deliver])
      · cases h
    split at h
    case h_2 => cases h
    unfold enter at h
    split at h
    · split at h <;> cases h
    · split at h
      · exact absurd (returnTo_done h).1 (by simp [deliver])
      · split at h
        · split at h <;> cases h
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
  | _ =>
    simp only [exec] at h
    repeat' (first | (cases h; done) | split at h)

/-- A step that asks for a choice is a call of a host operation that does, and the machine allows exactly
the choices the operation allows. -/
theorem needs_from_op {c : Config M H} {k : H.Choice → Option (Config M H)} (h : step P H c = .needs k) :
    ∃ alg args σ answer, H.op alg args (c.steps + 1) σ c.host = .choose answer ∧
      ∀ x, (k x).isSome = (answer x).isSome := by
  unfold step at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  next l _ =>
  obtain ⟨p, i⟩ := l
  cases i with
  | call d f args =>
    simp only [exec] at h
    split at h
    case h_2 => cases h
    split at h
    · split at h
      · exact absurd h returnTo_not_needs
      · cases h
    split at h
    case h_2 => cases h
    unfold enter at h
    split at h
    · split at h <;> cases h
    · split at h
      · exact absurd h returnTo_not_needs
      · split at h
        · split at h <;> cases h
        · cases h
        · cases h
      · next answer ho =>
        cases h
        refine ⟨_, _, _, answer, ho, fun x => ?_⟩
        cases ha : answer x with
        | none => simp only [ha]; rfl
        | some r =>
          obtain ⟨v, σ, s⟩ := r
          simp only [ha, returnChoice, deliver]
          rfl
      · cases h
    · cases h
  | _ =>
    exfalso
    simp only [exec] at h
    repeat' (first | (cases h; done) | exact returnTo_not_needs h | split at h)

/-- spec 014 FR3: a choice the configuration does not allow ends the run there. -/
theorem invalid_choice_ends_run {c : Config M H} {k : H.Choice → Option (Config M H)} {x : H.Choice}
    {cs : List H.Choice} {n : Nat} (h : step P H c = .needs k) (hx : k x = none) :
    run (n + 1) P H c (x :: cs) = .stop .invalidChoice c cs := by
  simp only [run, h, hx]

/-- What every host operation keeps, every step keeps. -/
theorem Step.host_induction {motive : H.State → H.State → Prop} (refl : ∀ s, motive s s)
    (op : ∀ alg args step σ s s', Leads s' (H.op alg args step σ s) → motive s s')
    {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') : motive c.host c'.host := by
  rcases host_only_through_op h with h | ⟨alg, args, σ, h⟩
  · rw [h]; exact refl _
  · exact op alg args _ σ _ _ h

end Ecma.Machine
