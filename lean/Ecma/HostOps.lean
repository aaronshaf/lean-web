import Ecma.Laws
import Ecma.Notation.Algorithm

/-!
# The host seam

All the machine knows about its host (spec 011 FR12, DEC-3). `Ecma` imports nothing, so spec 014's
types do not appear here; `Host.Host` fills this structure (spec 014 FR10).
-/

namespace Ecma

open Notation (StepPath)

/-- Why a run stopped before its main algorithm returned. None of these is something a correct
program shows: an observation comes only from a run that ends (spec 011 FR9). -/
inductive Stop where
  /-- An `Assert` step was false: the algorithm and the step (spec 011 FR9). -/
  | assertionFailed (alg : AlgId) (step : StepPath)
  /-- An implementation limit was reached that has no error in the language (spec 011 FR8). -/
  | limit (which : Name)
  /-- The choice stream gave a choice that is not allowed here (spec 014 FR3). -/
  | invalidChoice
  /-- The run reached something that is not implemented yet (spec 004 FR17). -/
  | unsupported (what : Name)
  /-- A step asked for something the specification gives no meaning to, such as a field a Record does
  not have. An error in the transcription, the machine or the host. -/
  | stuck (alg : AlgId) (step : StepPath) (why : Name)
deriving DecidableEq, Repr

/-- How a host-defined operation answers: one atomic step (spec 011 FR12). -/
inductive HostAnswer (M : Model) (State Choice : Type) where
  /-- It returns a value. An operation declared to return a Completion Record returns one. -/
  | value (v : Value M) (σ : M.Store) (s : State)
  /-- It goes on as the algorithm `alg` of the program, whose result is its result. -/
  | call (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State)
  /-- What it returns depends on a choice; `none` where the choice is not allowed. -/
  | choose (answer : Choice → Option (Value M × M.Store × State))
  /-- It ends the run. -/
  | stop (why : Stop)

/-- All the machine knows about its host. -/
structure HostOps (M : Model) where
  /-- The host's state: queues, effects log, causes, environment state (spec 014 FR10). It is
  first-order data (spec 011 FR13). -/
  State : Type
  /-- What a run takes from outside (spec 014 FR3). -/
  Choice : Type
  /-- Runs the host-defined operation `alg` with its arguments. `step` is how many steps the run has
  taken. The machine calls this for every algorithm the program declares without steps, and changes
  the host's state in no other way. -/
  op : (alg : AlgId) → (args : List (Value M)) → (step : Nat) → M.Store → State →
    HostAnswer M State Choice

end Ecma
