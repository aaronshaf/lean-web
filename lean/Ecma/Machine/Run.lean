import Ecma.Machine.Relation

/-!
# Runs

A run is a sequence of steps from a configuration, with a stream of choices (spec 011). `Machine.run`
computes one within a budget of steps; `Machine.Runs` is the relation proofs use.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- Run at most `budget` steps from `c`, taking choices from `cs` (spec 011 FR5). -/
def run (budget : Nat) (P : Program) (H : HostOps M) (c : Config M H) (cs : List H.Choice) :
    RunResult M H :=
  match budget with
  | 0 => .outOfSteps c cs
  | n + 1 => match step P H c with
    | .next c' => run n P H c' cs
    | .needs c k => match cs with
      | [] => .needsChoice c
      | x :: cs => match k x with
        | some c' => run n P H c' cs
        | none => .stop .invalidChoice c cs
    | .done v c' => .done v c' cs
    | .stop why c' => .stop why c' cs

/-- The run from `c` with the choices `cs` ends in `r`. -/
inductive Runs (P : Program) (H : HostOps M) : Config M H → List H.Choice → RunResult M H → Prop where
  /-- A step that takes no choice. -/
  | next {c c' cs r} (h : Step P H c none c') (hr : Runs P H c' cs r) : Runs P H c cs r
  /-- A step that takes the first choice. -/
  | choice {c c' x cs r} (h : Step P H c (some x) c') (hr : Runs P H c' cs r) : Runs P H c (x :: cs) r
  /-- The main algorithm returns. -/
  | done {c v c' cs} (h : step P H c = .done v c') : Runs P H c cs (.done v c' cs)
  /-- The machine stops. -/
  | stop {c why c' cs} (h : step P H c = .stop why c') : Runs P H c cs (.stop why c' cs)
  /-- The step needs a choice and there is none left. -/
  | needsChoice {c k} (h : step P H c = .needs c k) : Runs P H c [] (.needsChoice c)
  /-- The first choice is not allowed here. -/
  | invalidChoice {c k x cs} (h : step P H c = .needs c k) (hx : k x = none) :
      Runs P H c (x :: cs) (.stop .invalidChoice c cs)

variable {P : Program} {H : HostOps M}

theorem step_of_none {c c' : Config M H} (h : Step P H c none c') : step P H c = .next c' := by
  rcases step_spec.1 h with ⟨h, _⟩ | ⟨_, _, _, h, _⟩
  · exact h
  · cases h

theorem step_of_some {c c' : Config M H} {x} (h : Step P H c (some x) c') :
    ∃ k, step P H c = .needs c k ∧ k x = some c' := by
  rcases step_spec.1 h with ⟨_, h⟩ | ⟨k, _, h, hx, hk⟩
  · cases h
  · cases hx; exact ⟨k, h, hk⟩

/-- spec 011 FR7, spec 001 FR2: a configuration and a stream of choices determine the run. -/
theorem Run.deterministic {c : Config M H} {cs r₁ r₂} (h₁ : Runs P H c cs r₁)
    (h₂ : Runs P H c cs r₂) : r₁ = r₂ := by
  induction h₁ with
  | next h _ ih =>
    have hs := step_of_none h
    cases h₂ with
    | next h' hr' => rw [step_of_none h'] at hs; cases hs; exact ih hr'
    | choice h' _ => obtain ⟨k, hk, _⟩ := step_of_some h'; rw [hk] at hs; cases hs
    | done h' | stop h' | needsChoice h' | invalidChoice h' => rw [h'] at hs; cases hs
  | choice h _ ih =>
    obtain ⟨k, hs, hx⟩ := step_of_some h
    cases h₂ with
    | next h' _ => rw [step_of_none h'] at hs; cases hs
    | choice h' hr' =>
      obtain ⟨k', hs', hx'⟩ := step_of_some h'
      rw [hs'] at hs; cases hs; rw [hx'] at hx; cases hx; exact ih hr'
    | done h' | stop h' => rw [h'] at hs; cases hs
    | invalidChoice h' hx' => rw [h'] at hs; cases hs; rw [hx'] at hx; cases hx
  | done hs =>
    cases h₂ with
    | next h' _ => rw [step_of_none h'] at hs; cases hs
    | choice h' _ => obtain ⟨k, hk, _⟩ := step_of_some h'; rw [hk] at hs; cases hs
    | done h' => rw [h'] at hs; cases hs; rfl
    | stop h' | needsChoice h' | invalidChoice h' => rw [h'] at hs; cases hs
  | stop hs =>
    cases h₂ with
    | next h' _ => rw [step_of_none h'] at hs; cases hs
    | choice h' _ => obtain ⟨k, hk, _⟩ := step_of_some h'; rw [hk] at hs; cases hs
    | stop h' => rw [h'] at hs; cases hs; rfl
    | done h' | needsChoice h' | invalidChoice h' => rw [h'] at hs; cases hs
  | needsChoice hs =>
    cases h₂ with
    | next h' _ => rw [step_of_none h'] at hs; cases hs
    | needsChoice h' => rfl
    | done h' | stop h' => rw [h'] at hs; cases hs
  | invalidChoice hs hx =>
    cases h₂ with
    | next h' _ => rw [step_of_none h'] at hs; cases hs
    | choice h' _ =>
      obtain ⟨k, hk, hx'⟩ := step_of_some h'; rw [hk] at hs; cases hs; rw [hx'] at hx; cases hx
    | invalidChoice h' _ => rfl
    | done h' | stop h' => rw [h'] at hs; cases hs

/-- Whether a run ended for a reason other than its budget. -/
def RunResult.ended : RunResult M H → Bool
  | .outOfSteps .. => false
  | _ => true

/-- spec 011 FR5, FR6: what `run` computes within its budget is the run the relation describes. -/
theorem run_spec {n : Nat} {c : Config M H} {cs r} (h : run n P H c cs = r) (he : r.ended = true) :
    Runs P H c cs r := by
  induction n generalizing c cs with
  | zero => subst h; simp [run, RunResult.ended] at he
  | succ n ih =>
    unfold run at h
    split at h
    · next hs => exact .next (Step_of_next hs) (ih h)
    · next hs =>
      obtain rfl := needs_config hs
      split at h
      · subst h; exact .needsChoice hs
      · split at h
        · next hx => exact .choice (Step_of_needs hs hx) (ih h)
        · next hx => subst h; exact .invalidChoice hs hx
    · next hs => subst h; exact .done hs
    · next hs => subst h; exact .stop hs

/-- Every run that ends is computed by `run` with some budget. -/
theorem run_complete {c : Config M H} {cs r} (h : Runs P H c cs r) :
    ∃ n, run n P H c cs = r ∧ r.ended = true := by
  induction h with
  | next h _ ih =>
    obtain ⟨n, hn, he⟩ := ih
    exact ⟨n + 1, by simp only [run, step_of_none h, hn], he⟩
  | choice h _ ih =>
    obtain ⟨n, hn, he⟩ := ih
    obtain ⟨k, hs, hx⟩ := step_of_some h
    exact ⟨n + 1, by simp only [run, hs, hx, hn], he⟩
  | done h => exact ⟨1, by simp only [run, h], rfl⟩
  | stop h => exact ⟨1, by simp only [run, h], rfl⟩
  | needsChoice h => exact ⟨1, by simp only [run, h], rfl⟩
  | invalidChoice h hx => exact ⟨1, by simp only [run, h, hx], rfl⟩

/-- A budget only decides whether a run ends, not how: two budgets that are both enough give the same
result. -/
theorem run_budget {n m : Nat} {c : Config M H} {cs} (hn : (run n P H c cs).ended = true)
    (hm : (run m P H c cs).ended = true) : run n P H c cs = run m P H c cs :=
  Run.deterministic (run_spec rfl hn) (run_spec rfl hm)

/-- `c'` comes after `c` with the choices `cs`, which the steps between them take. -/
inductive Reaches (P : Program) (H : HostOps M) : Config M H → List H.Choice → Config M H → Prop where
  | refl {c} : Reaches P H c [] c
  | step {c c' c'' x cs} (h : Step P H c x c') (hr : Reaches P H c' cs c'') : Reaches P H c (x.toList ++ cs) c''

/-- A run whose budget ran out has come as far as its last configuration. -/
theorem reaches_of_outOfSteps {n : Nat} {c c' : Config M H} {cs rest} (h : run n P H c cs = .outOfSteps c' rest) :
    ∃ used, cs = used ++ rest ∧ Reaches P H c used c' := by
  induction n generalizing c cs with
  | zero => cases h; exact ⟨[], rfl, .refl⟩
  | succ n ih =>
    unfold run at h
    split at h
    · next hs =>
      obtain ⟨used, rfl, hr⟩ := ih h
      exact ⟨used, rfl, .step (x := none) (Step_of_next hs) hr⟩
    · next hs =>
      obtain rfl := needs_config hs
      split at h
      · cases h
      · split at h
        · next hx =>
          obtain ⟨used, rfl, hr⟩ := ih h
          exact ⟨_ :: used, rfl, .step (x := some _) (Step_of_needs hs hx) hr⟩
        · cases h
    · cases h
    · cases h

/-- A run that needs a choice has come as far as the configuration that asks for it, with all choices taken. -/
theorem reaches_of_needsChoice {n : Nat} {c c' : Config M H} {cs} (h : run n P H c cs = .needsChoice c') :
    Reaches P H c cs c' := by
  induction n generalizing c cs with
  | zero => cases h
  | succ n ih =>
    unfold run at h
    split at h
    · next hs => exact .step (x := none) (Step_of_next hs) (ih h)
    · next hs =>
      obtain rfl := needs_config hs
      split at h
      · cases h; exact .refl
      · split at h
        · next hx => exact .step (x := some _) (Step_of_needs hs hx) (ih h)
        · cases h
    · cases h
    · cases h

/-! ## Watching a run (spec 011 FR10) -/

/-- `run`, while `f` collects something from every configuration it goes through: a trace, the steps it
reached, how often each algorithm ran. -/
def watch {τ : Type} (budget : Nat) (P : Program) (H : HostOps M) (f : Config M H → τ → τ)
    (c : Config M H) (cs : List H.Choice) (t : τ) : RunResult M H × τ :=
  match budget with
  | 0 => (.outOfSteps c cs, t)
  | n + 1 => match step P H c with
    | .next c' => watch n P H f c' cs (f c t)
    | .needs c k => match cs with
      | [] => (.needsChoice c, t)
      | x :: cs => match k x with
        | some c' => watch n P H f c' cs (f c t)
        | none => (.stop .invalidChoice c cs, t)
    | .done v c' => (.done v c' cs, f c t)
    | .stop why c' => (.stop why c' cs, f c t)

/-- spec 011 FR10 (`trace_does_not_change_results`): watching a run does not change it. -/
theorem trace_does_not_change_results {τ : Type} (f : Config M H → τ → τ) (n : Nat)
    (c : Config M H) (cs : List H.Choice) (t : τ) :
    (watch n P H f c cs t).1 = run n P H c cs := by
  induction n generalizing c cs t with
  | zero => rfl
  | succ n ih =>
    unfold watch run
    cases step P H c with
    | next c' => exact ih ..
    | needs c k => cases cs with
      | nil => rfl
      | cons x cs =>
        simp only
        cases k x with
        | some c' => exact ih ..
        | none => rfl
    | done v c' => rfl
    | stop why c' => rfl

/-- Where a configuration is: the algorithm and step it is about to run, and how many activations there
are. -/
def location (P : Program) (c : Config M H) : Option (AlgId × StepPath × Nat) :=
  match c.frames with
  | .alg id pc _ _ :: fs => (fetch P id pc).map fun l => (id, l.at, fs.length)
  | _ => none

/-- The algorithm that the next step calls by name, with its arguments: for a step that needs a choice, the operation of the
host that asks for it. -/
def nextCall (P : Program) (c : Config M H) : Option (AlgId × List (Value M)) :=
  match c.frames with
  | .alg id pc L _ :: fs => match fetch P id pc with
    | some ⟨_, .call _ (.alg a) args⟩ => match evalArgs ⟨P, fs, c.context, c.agent⟩ L args c.store with
      | .ok vs _ => some (a, vs)
      | .fail .. => none
    | _ => none
  | _ => none

/-! ## Starting -/

/-- Creates the well-known symbols (§6.1.5.1): "built-in Symbol values that are explicitly referenced by
algorithms of this specification". Each is a field of the Agent Record, because all realms share
them. -/
def createSymbols (agent : Ref) : List Name → M.Store → M.Store
  | [], σ => σ
  | n :: ns, σ =>
    match M.alloc σ n%"Symbol" [(n%"Description", .str (M.strOfUnits (Name.bytes n)))] with
    | (r, σ) => createSymbols agent ns (M.setField σ agent n (.sym r))

/-- A Record whose fields are new Lists. -/
def allocLists (kind : Name) (more : List (Name × Value M)) : (lists : List Name) → M.Store → Ref × M.Store
  | [], σ => M.alloc σ kind more
  | f :: fs, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => allocLists kind (more ++ [(f, .list r)]) fs σ

/-- The candidate execution that the agent `first` has, or a new one: "An _empty candidate execution_ is a candidate execution Record
whose fields are empty Lists" (§29.4). The agents of a cluster have one together. -/
def executionOf (first : Option Ref) (σ : M.Store) : Ref × M.Store :=
  match first.map fun a => M.field σ a n%"CandidateExecution" with
  | some (.record execution) => (execution, σ)
  | _ => allocLists n%"candidate execution Record" [] [n%"EventsRecords", n%"ChosenValues"] σ

/-- The Agent Record of an agent (§9.6), and the store with it, its Agent Events Record in the candidate execution of its cluster
(§9.7, §29.2), and the well-known symbols. `first` is an agent that the cluster has already. The fields that an implementation
chooses say what every profile's engine answers; [[EventsRecord]] and [[IsInEvent]] are the machine's own
(`Ecma.Machine.Memory`, `Ecma.Lower.setInEvent`). -/
def createAgent (P : Program) (M : Model) (signifier : Name) (first : Option Ref) (σ : M.Store) : Ref × M.Store :=
  match executionOf first σ with
  | (execution, σ) =>
  let index := match M.field σ execution n%"EventsRecords" with
    | .list r => M.length σ r
    | _ => 0
  match allocLists n%"Agent Events Record"
      [(n%"AgentSignifier", .enum signifier), (n%"Index", Prim.nat index), (n%"Seen", .rest [])]
      [n%"EventList", n%"AgentSynchronizesWith"] σ with
  | (events, σ) =>
  let σ := match M.field σ execution n%"EventsRecords" with
    | .list r => M.push σ r (.record events)
    | _ => σ
  match allocLists n%"Agent Record" [
      (n%"LittleEndian", .bool true), (n%"CanBlock", .bool true), (n%"Signifier", .enum signifier),
      (n%"IsLockFree1", .bool true), (n%"IsLockFree2", .bool true), (n%"IsLockFree8", .bool true),
      (n%"CandidateExecution", .record execution), (n%"EventsRecord", .record events), (n%"IsInEvent", .bool false),
      (n%"ModuleAsyncEvaluationCount", Prim.int 0)] [n%"KeptAlive", n%"GlobalSymbolRegistry"] σ with
  | (agent, σ) => (agent, createSymbols agent P.symbols σ)

/-- The activation of an algorithm that nothing calls, with its arguments. The stop says why it cannot start. -/
def activate (P : Program) (alg : AlgId) (args : List (Value M)) (σ : M.Store) :
    Except Stop (Frame M.toSorts × M.Store) :=
  match P.def? alg with
  | some (.proc p) => match bindArgs false p.params args σ with
    | .ok vs σ => .ok (.alg alg 0 (initialLocals vs p.size) 0, σ)
    | .fail why _ => .error (why.stop alg 0)
  | _ => .error (.unsupported alg)

/-- The configuration in which a run starts: the host's main algorithm `main` is called with `args`, the
execution context stack is empty, and there are an Agent Record and the well-known symbols. The stop says
why `main` cannot start. -/
def start (P : Program) (H : HostOps M) (main : AlgId) (args : List (Value M)) (host : H.State) :
    Except Stop (Config M H) :=
  match createAgent P M 0 none M.empty with
  | (agent, σ) => match activate P main args σ with
    | .ok (frame, σ) => .ok ⟨[frame], [], agent, σ, host, 0⟩
    | .error why => .error why

end Ecma.Machine
