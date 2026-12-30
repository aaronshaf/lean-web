import Host.Waiting
import Host.Cluster

/-!
# Which agents go on (§9.6 to §9.8)

"For an agent to _make forward progress_ is for it to perform an evaluation step according to this specification" (§9.8), which is a step of a cluster that this agent takes
(`Cluster.Step`). In a run of a cluster a choice says for every step who takes it, so a run can also be one in which an agent never gets a turn. What §9.6 to §9.8 ask of an
implementation is about runs that go on for ever: here is what they say, for the check of a program that only looks at fair runs (spec 014 FR3).
-/

namespace Host

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M}

namespace Cluster

/-- A run that goes on for ever: the cluster before each step, the agent that takes the step, and the choice that its operation asks for. -/
structure Endless (P : Program) (A : Agents H) where
  before : Nat → Cluster H
  agent : Nat → Nat
  choice : Nat → Option H.Choice
  step : ∀ n, Step P A (before n) (agent n) (choice n) (before (n + 1))

/-- The configuration of the machine that an agent is in, whoever takes the next step: `config` without the question whether another agent is in the middle of an event of shared
memory. `none` when there is no such agent, or it is over. -/
def own (A : Agents H) (C : Cluster H) (k : Nat) : Option (Config M H) :=
  match nth? C.agents k with
  | some ⟨f :: fs, cx, ag⟩ => some ⟨f :: fs, cx, ag, C.store, A.enter k C.host, C.steps⟩
  | _ => none

theorem config_iff {A : Agents H} {C : Cluster H} {k : Nat} {c : Config M H} : config A C k = some c ↔ mayStep A C k = true ∧ own A C k = some c := by
  unfold config own
  cases mayStep A C k with
  | false => simp
  | true => cases nth? C.agents k with
    | none => simp
    | some a => obtain ⟨_ | ⟨f, fs⟩, cx, ag⟩ := a <;> simp

/-- The next step waits: it asks for a choice, and none is allowed yet. -/
def Waits (P : Program) (c : Config M H) : Prop := ∃ c₁ f, Machine.step P H c = .needs c₁ f ∧ ∀ x, f x = none

/-- §9.8: "An agent becomes _blocked_ when its running execution context waits synchronously and indefinitely for an external event", and "An _unblocked_ agent is one that is not
blocked". That is a matter of the agent alone: here its next step doesn't wait, or the host has started it and it has not begun yet. One that waits for a time is not blocked, for the
clock may go on to that time; one that waits for another agent is, until that one wakes it. An agent whose turn has to wait until an event of another one is whole is not blocked. -/
def IsUnblocked (P : Program) (A : Agents H) (C : Cluster H) (k : Nat) : Prop :=
  (∃ c, own A C k = some c ∧ ¬Waits P c) ∨ C.agents.length ≤ k ∧ k ≤ (A.started C.host).length

/-- spec 014 FR15 (§9.8): an agent that takes a step was not blocked, and is one of the cluster after it. -/
theorem unblocked_of_step {P : Program} {A : Agents H} {C C' : Cluster H} {k : Nat} {x : Option H.Choice} (h : Step P A C k x C') :
    IsUnblocked P A C k ∧ k < C'.agents.length := by
  have here {c : Config M H} (hc : config A C k = some c) : k < C.agents.length := by
    have h := (config_spec hc).2
    rw [nth?_eq] at h
    exact (List.getElem?_eq_some_iff.mp h).1
  have ends {c c' : Config M H} (hc : config A C k = some c) : k < (put C.agents k c').agents.length := by
    simp only [put, List.length_set]; exact here hc
  cases h with
  | next h =>
    unfold step at h
    split at h
    · next c hc =>
      cases hm : Machine.step P H c with
      | next c' =>
        rw [hm] at h; cases h
        exact ⟨.inl ⟨c, (config_iff.mp hc).2, fun ⟨_, _, hw, _⟩ => by rw [hm] at hw; cases hw⟩, ends hc⟩
      | needs c' f => rw [hm] at h; cases h
      | stop why c' => rw [hm] at h; cases h
      | done v c' =>
        have hu : IsUnblocked P A C k := .inl ⟨c, (config_iff.mp hc).2, fun ⟨_, _, hw, _⟩ => by rw [hm] at hw; cases hw⟩
        rw [hm] at h
        cases k with
        | zero => cases h
        | succ k => cases h; exact ⟨hu, ends hc⟩
    · unfold begin at h
      split at h
      · next i hb =>
        rw [Bool.and_eq_true, Nat.beq_eq] at hb
        split at h
        · next alg args hs =>
          split at h
          split at h
          · cases h
            rw [nth?_eq] at hs
            have hi := (List.getElem?_eq_some_iff.mp hs).1
            refine ⟨.inr ⟨Nat.le_of_eq hb.2.symm, hi⟩, ?_⟩
            rw [List.length_append, ← hb.2]; exact Nat.lt_succ_self _
          · cases h
        · cases h
      · cases h
  | choice h hx =>
    unfold step at h
    split at h
    · next c hc =>
      cases hm : Machine.step P H c with
      | needs c' f =>
        rw [hm] at h; cases h
        obtain ⟨c'', hf, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact ⟨.inl ⟨c, (config_iff.mp hc).2, fun ⟨_, _, hw, hn⟩ => by rw [hm] at hw; cases hw; rw [hn] at hf; cases hf⟩, ends hc⟩
      | next c' => rw [hm] at h; cases h
      | stop why c' => rw [hm] at h; cases h
      | done v c' => rw [hm] at h; cases k <;> cases h
    · unfold begin at h
      split at h
      · split at h
        · split at h
          split at h <;> cases h
        · cases h
      · cases h

/-- spec 014 FR15 (§9.8): and an agent of the cluster that isn't blocked can take its step as soon as no other one is in the middle of an event: with some choice where the step asks for one. -/
theorem step_of_unblocked {P : Program} {A : Agents H} {C : Cluster H} {k : Nat} (h : IsUnblocked P A C k) (hk : k < C.agents.length) (hm : mayStep A C k = true) :
    ∃ o, step P A C k = some o ∧ ∀ f, o = .needs f → ∃ x C', f x = some C' := by
  rcases h with ⟨c, hc, hw⟩ | ⟨h, _⟩
  · refine ⟨outcome C.agents k (Machine.step P H c), by unfold step; rw [config_iff.mpr ⟨hm, hc⟩], fun f hf => ?_⟩
    cases hs : Machine.step P H c with
    | needs c₁ g =>
      rw [hs] at hf; cases hf
      refine Classical.byContradiction fun hn => hw ⟨c₁, g, hs, fun x => ?_⟩
      cases hg : g x with
      | none => rfl
      | some c' => exact absurd ⟨x, put C.agents k c', Option.map_eq_some_iff.mpr ⟨c', hg, rfl⟩⟩ hn
    | next c' => rw [hs] at hf; cases hf
    | stop why c' => rw [hs] at hf; cases hf
    | done v c' => rw [hs] at hf; cases k <;> cases hf
  · exact absurd hk (Nat.not_lt.mpr h)

/-- §9.8: "every unblocked agent with a dedicated executing thread eventually makes forward progress": there is no time from which on it could always go on and never does.
Every agent of a cluster has a thread of its own (§9.6 lets agents that can't block share one). -/
def Endless.IsFair {P : Program} {A : Agents H} (run : Endless P A) : Prop :=
  ∀ k n, (∀ m, n ≤ m → IsUnblocked P A (run.before m) k) → ∃ m, n ≤ m ∧ run.agent m = k

/-- §9.8: "in a set of agents that share an executing thread, one agent eventually makes forward progress". -/
def Endless.IsFairTo {P : Program} {A : Agents H} (run : Endless P A) (sharing : Nat → Prop) : Prop :=
  ∀ n, (∀ m, n ≤ m → ∃ k, sharing k ∧ IsUnblocked P A (run.before m) k) → ∃ m, n ≤ m ∧ sharing (run.agent m)

/-- spec 014 FR15 (§9.8): when each agent has a thread of its own, the second sentence is the first one, for the set of that agent alone. -/
theorem Endless.isFair_iff {P : Program} {A : Agents H} (run : Endless P A) : run.IsFair ↔ ∀ k, run.IsFairTo (· = k) := by
  constructor
  · intro h k n hu
    exact h k n fun m hm => let ⟨_, hk, hu⟩ := hu m hm; hk ▸ hu
  · intro h k n hu
    exact h k n fun m hm => ⟨k, rfl, hu m hm⟩

/-- §9.7: "An embedding may deactivate … an agent … If the embedding does so, it must not leave some agents in the cluster active while other agents in the cluster are deactivated
indefinitely." An agent that is not active takes no step. When an agent of the cluster is inactive from some time on for good, all of them are. -/
def Endless.LeavesNoneBehind {P : Program} {A : Agents H} (run : Endless P A) (isActive : Nat → Nat → Prop) : Prop :=
  (∀ n, isActive (run.agent n) n) ∧
    ∀ k n, k < (run.before n).agents.length → (∀ m, n ≤ m → ¬isActive k m) → ∃ n', ∀ m, n' ≤ m → ∀ j, j < (run.before (m + 1)).agents.length → ¬isActive j m

/-- spec 014 FR15 (§9.7): where the embedding leaves no agent behind, none of the cluster is inactive for good, because a run that goes on for ever has an active one at every step. -/
theorem Endless.active_again {P : Program} {A : Agents H} (run : Endless P A) {isActive : Nat → Nat → Prop} (h : run.LeavesNoneBehind isActive) {k n : Nat}
    (hk : k < (run.before n).agents.length) : ∃ m, n ≤ m ∧ isActive k m := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨n', h'⟩ := h.2 k n hk fun m hm ha => hn ⟨m, hm, ha⟩
  exact h' n' (Nat.le_refl _) _ (unblocked_of_step (run.step n')).2 (h.1 n')

/-- §9.7: "If an agent is terminated not by programmatic action of its own or of another agent in the cluster but by forces external to the cluster, then the embedding must choose one of two
strategies: Either terminate all the agents in the cluster, or provide reliable APIs that allow the agents in the cluster to coordinate so that at least one remaining member of the cluster
will be able to detect the termination". `terminated` are the agents that forces from outside have ended, and `tells k j` says that the agent `j` can find out about the agent `k`. -/
def TerminatesWell (C : Cluster H) (terminated : Nat → Prop) (tells : Nat → Nat → Prop) : Prop :=
  (∀ k, k < C.agents.length → terminated k) ∨ ∀ k, terminated k → ∃ j, j < C.agents.length ∧ ¬terminated j ∧ tells k j

/-- §9.7, spec 013 FR6: no agent of a cluster ends by a force from outside: only a run that stops ends agents, and it ends them all. A step leaves every other agent as it is. -/
theorem terminatesWell_of_none (C : Cluster H) (tells : Nat → Nat → Prop) : C.TerminatesWell (fun _ => False) tells := .inr fun _ h => h.elim

/-- spec 014 FR15 (§9.6): "An agent's _executing thread_ executes algorithmic steps on the agent's execution contexts independently of other agents": what a step does with the activations, the
execution contexts and the Agent Record of an agent is what a step of the machine does with those of that agent alone, and it leaves those of the others as they are. -/
theorem step_is_its_own {P : Program} {A : Agents H} {C : Cluster H} {k : Nat} {c c' : Config M H} {x : Option H.Choice}
    (hc : config A C k = some c) (h : Machine.Step P H c x c') :
    Step P A C k x (put C.agents k c') ∧ ∀ j, j ≠ k → nth? (put C.agents k c').agents j = nth? C.agents j := by
  refine ⟨step_of_config hc h, fun j hj => ?_⟩
  simp only [put, nth?_eq, List.getElem?_set_ne (Ne.symm hj)]

end Cluster

namespace Waiting

variable {State : Type} (L : In State)

/-- spec 014 FR15 (§9.8): an agent that suspends itself "indefinitely" is blocked: with the time +∞, there is no choice with which its operation gives a value, as long as nobody has woken it. -/
theorem suspended_is_blocked {step : Nat} {σ : M.Store} {s : State} (h : L.running s ∉ (L.get s).woken) :
    suspendAgent L (.math .posInf) step σ s = .choose fun _ => none := by
  unfold suspendAgent
  have hn : has (L.running s) (L.get s).woken = false := by
    cases hb : has (L.running s) (L.get s).woken with
    | false => rfl
    | true => exact absurd (has_iff.mp hb) h
  rw [hn]
  rfl

/-- spec 014 FR15 (§9.8): with a time it can go on, by a choice for the clock. -/
theorem suspended_until_goes_on {step : Nat} {σ : M.Store} {s : State} {t : Math} {ns : Nat} (ht : nanoseconds t = some ns) :
    (∃ v σ' s', suspendAgent L (M := M) (.math t) step σ s = .value v σ' s') ∨
      ∃ answer x r, suspendAgent L (M := M) (.math t) step σ s = .choose answer ∧ answer x = some r := by
  unfold suspendAgent
  split
  · exact .inl ⟨_, _, _, rfl⟩
  · rename_i heq
    cases heq
    simp only [waitUntil, ht]
    exact .inr ⟨_, .now (Nat.max ns (L.get s).now), _, rfl, choose_valid.mpr ⟨Nat.ble_eq_true_of_le (Nat.le_refl _), rfl⟩⟩
  · rename_i h1 h2
    cases hb : has (L.running s) (L.get s).woken with
    | false => exact absurd rfl (h2 t hb)
    | true => exact absurd rfl (h1 t hb)

end Waiting
end Host
