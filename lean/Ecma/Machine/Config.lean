import Ecma.HostOps

/-!
# Configurations

The machine's whole state (spec 011), and what one step and one run give.
-/

namespace Ecma.Machine

/-- A configuration: first-order data (spec 011 FR13). -/
structure Config (M : Model) (H : HostOps M) where
  /-- The activations of algorithms, the innermost first. -/
  frames : List (Frame M.toSorts)
  /-- The execution context stack (§9.4), the running execution context first. An execution context has
  identity, so it is an address; its components are fields. -/
  context : List Ref
  /-- The Agent Record of the surrounding agent (§9.6). -/
  agent : Ref
  /-- Every value with identity. -/
  store : M.Store
  /-- The host's state. -/
  host : H.State
  /-- How many steps the run has taken. -/
  steps : Nat

/-- What one step gives. -/
inductive StepResult (M : Model) (H : HostOps M) where
  /-- The next configuration. -/
  | next (c : Config M H)
  /-- The next configuration depends on a choice; `none` where the choice is not allowed. `c` is the
  configuration that asks: the one the step was made from (`needs_config`). A run gets it back here, so that
  it does not have to keep a second reference to the state while a step changes it in place. -/
  | needs (c : Config M H) (k : H.Choice → Option (Config M H))
  /-- The main algorithm returned `v`. -/
  | done (v : Value M) (c : Config M H)
  /-- The run cannot go on. -/
  | stop (why : Stop) (c : Config M H)

/-- What a run gives. Each case has the configuration the run ended in, and `rest`, the choices it did not
take. -/
inductive RunResult (M : Model) (H : HostOps M) where
  /-- The main algorithm returned `v`. -/
  | done (v : Value M) (c : Config M H) (rest : List H.Choice)
  /-- The run cannot go on. -/
  | stop (why : Stop) (c : Config M H) (rest : List H.Choice)
  /-- The next step needs a choice, and the stream has none left. -/
  | needsChoice (c : Config M H)
  /-- The budget ran out (spec 011 FR5). -/
  | outOfSteps (c : Config M H) (rest : List H.Choice)

section Eq
variable {M : Model} {H : HostOps M}
  [DecidableEq M.Number] [DecidableEq M.BigInt] [DecidableEq M.Str] [DecidableEq M.Store]
  [DecidableEq H.State]

/-- spec 011 FR13 (`config_has_decidable_eq`): configurations can be compared. -/
instance config_has_decidable_eq : DecidableEq (Config M H) := fun a b =>
  decidable_of_iff (a.steps = b.steps ∧ a.context = b.context ∧ a.agent = b.agent ∧
      a.frames = b.frames ∧ a.host = b.host ∧ a.store = b.store) <| by
    cases a; cases b; simp only [Config.mk.injEq]; constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h4, h2, h3, h6, h5, h1⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h6, h2, h3, h1, h5, h4⟩

end Eq

end Ecma.Machine
