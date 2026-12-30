import Ecma.Machine.Walk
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

/-- spec 014 FR10: a step changes the host's state only through `HostOps.op`. -/
theorem host_only_through_op {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') :
    c'.host = c.host ∨ ∃ alg args σ, Leads c'.host (H.op alg args (c.steps + 1) σ c.host) := by
  cases h with
  | host _ _ _ _ _ ho => exact .inr ⟨_, _, _, by rw [ho]; rfl⟩
  | hostCall _ _ _ _ _ ho _ _ => exact .inr ⟨_, _, _, by rw [ho]; rfl⟩
  | hostChoice _ _ _ _ _ ho hx => exact .inr ⟨_, _, _, by rw [ho]; exact ⟨_, _, _, hx⟩⟩
  | limit _ h _ _ => exact .inl (exec_limit_host h :)
  | _ => exact .inl rfl

theorem returnValue_done {dst : Nat} {fs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref}
    {s : H.State} {k : Nat} {v w : Value M} {σ : M.Store} {c' : Config M H}
    (h : returnValue dst fs cx ag s k v σ = .done w c') : c'.host = s := by
  unfold returnValue at h
  split at h
  · cases h
  · cases h; rfl

/-- The step that ends a run does not change the host's state. -/
theorem done_host {c c' : Config M H} {v : Value M} (h : step P H c = .done v c') :
    c'.host = c.host := by
  unfold step at h
  split at h
  case h_2 => cases h
  next alg pc L dst fs cx ag σ s k =>
  generalize fetch P alg pc = l at h
  cases l with
  | none => cases h
  | some l =>
  obtain ⟨p, i⟩ := l
  simp only [runLine] at h
  -- an error at a limit that no algorithm is left to catch ends the run too
  unfold seenByProgram at h
  split at h
  · next hs =>
    split at h
    · exact (returnValue_done h).trans (exec_limit_host hs)
    · cases h
  cases i with
  | ret e =>
    simp only [exec, returned] at h
    split at h
    · exact returnValue_done h
    · cases h
  | returnIfAbrupt d e =>
    simp only [exec, unwrapped] at h
    split at h
    · split at h
      · cases h
      · exact returnValue_done h
    · cases h
    · cases h
  | call d f args =>
    -- a call returns to the activation that made it, so it never ends the run
    simp only [exec, callWith] at h
    split at h
    case h_2 => cases h
    split at h
    · unfold refused at h; split at h <;> cases h
    unfold enter at h
    split at h
    case h_2 => cases h
    split at h
    · rcases asked_cases (H := H) alg pc L dst fs cx ag s (k + 1) p _ _ d (bindArgs _ _ _ _) with ⟨_, he⟩ | ⟨_, _, _, he⟩ <;> (rw [he] at h; cases h)
    · unfold answered at h
      split at h
      · cases h
      · split at h
        · unfold started at h; split at h <;> cases h
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
  | suspend d e₁ e₂ e₃ =>
    simp only [exec, suspendWith] at h
    repeat' (first | exact returnValue_done h | (cases h; done) | split at h)
  | _ =>
    simp only [exec, putIn, putInField, putInList, actOn, acted, normalOnly, branchOn, nextOf, nextFound, firstFound,
      searched, assertThat, resumeWith, runContext] at h
    repeat' (first | (cases h; done) | split at h)

/-- A step that asks for a choice is a call of a host operation that does, and the machine allows exactly
the choices the operation allows. -/
theorem needs_from_op {c c₀ : Config M H} {k : H.Choice → Option (Config M H)}
    (h : step P H c = .needs c₀ k) :
    ∃ alg args σ answer, H.op alg args (c.steps + 1) σ c.host = .choose answer ∧
      ∀ x, (k x).isSome = (answer x).isSome := by
  unfold step at h
  split at h
  case h_2 => cases h
  next alg pc L dst fs cx ag σ₀ s n =>
  generalize fetch P alg pc = l at h
  cases l with
  | none => cases h
  | some l =>
  obtain ⟨p, i⟩ := l
  simp only [runLine] at h
  have h := seenByProgram_needs h
  cases i with
  | call d f args =>
    simp only [exec, callWith] at h
    split at h
    case h_2 => cases h
    split at h
    · unfold refused at h; split at h <;> cases h
    unfold enter at h
    split at h
    case h_2 => cases h
    split at h
    · rcases asked_cases (H := H) alg pc L dst fs cx ag s (n + 1) p _ _ d (bindArgs _ _ _ _) with ⟨_, he⟩ | ⟨_, _, _, he⟩ <;> (rw [he] at h; cases h)
    · unfold answered at h
      split at h
      · cases h
      · split at h
        · unfold started at h; split at h <;> cases h
        · cases h
        · cases h
      · next answer ho =>
        cases h
        refine ⟨_, _, _, answer, ho, fun x => ?_⟩
        cases ha : answer x with
        | none => simp only [ha]; rfl
        | some r => simp only [ha]; rfl
      · cases h
    · cases h
  | _ =>
    exfalso
    simp only [exec, putIn, putInField, putInList, actOn, acted, returned, unwrapped, normalOnly, branchOn,
      nextOf, nextFound, firstFound, searched, assertThat, resumeWith, runContext, suspendWith] at h
    repeat' (first | (cases h; done) | exact returnValue_not_needs h | split at h)

/-- spec 014 FR3: a choice the configuration does not allow ends the run there. -/
theorem invalid_choice_ends_run {c c₀ : Config M H} {k : H.Choice → Option (Config M H)} {x : H.Choice}
    {cs : List H.Choice} {n : Nat} (h : step P H c = .needs c₀ k) (hx : k x = none) :
    run (n + 1) P H c (x :: cs) = .stop .invalidChoice c₀ cs := by
  simp only [run, h, hx]

/-- What every host operation keeps, every step keeps. -/
theorem Step.host_induction {motive : H.State → H.State → Prop} (refl : ∀ s, motive s s)
    (op : ∀ alg args step σ s s', Leads s' (H.op alg args step σ s) → motive s s')
    {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') : motive c.host c'.host := by
  rcases host_only_through_op h with h | ⟨alg, args, σ, h⟩
  · rw [h]; exact refl _
  · exact op alg args _ σ _ _ h

end Ecma.Machine
