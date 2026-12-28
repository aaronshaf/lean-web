import Host.Ledger

/-!
# Observations

What a run shows to the outside (spec 001 FR3, spec 014 FR8). Two runs behave the same exactly when
their observations are equal: every equivalence theorem and every differential test compares these
and nothing else.
-/

namespace Host

/-- How a run ended. Only `completed` and `exited` are ends of a program; the others say why the
run could not go on, and none of them is ever a pass (spec 002 FR13). -/
inductive Exit where
  /-- nothing is left to do: the program returned, or the page is idle -/
  | completed
  /-- the program ended itself, with an exit code -/
  | exited (code : Int)
  /-- the step budget ran out (spec 011 FR5) -/
  | outOfSteps
  /-- the choice stream gave a choice that was not allowed, or ended early (spec 014 FR3) -/
  | invalidChoice
  /-- the run reached something the semantics does not implement yet (spec 004 FR17) -/
  | unsupported (what : String)
  /-- an implementation limit or a failed assertion, named -/
  | stopped (why : String)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- What a run shows to the outside. -/
structure Observation where
  /-- the effects log in order; console and standard output are effects -/
  effects : List EffectEntry
  /-- uncaught errors and unhandled rejections, in order -/
  errors  : List ErrorReport
  /-- the causes the entries above mention and all their ancestors, oldest first -/
  causes  : List Cause
  /-- the final environment, written by the environment's serializer: the DOM (spec 020 FR13), the
  file system (spec 021), empty when the environment has neither -/
  final   : String
  exit    : Exit
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The observation of a run, from the ledger it ended with. -/
def Observation.ofLedger (l : Ledger) (final : String) (exit : Exit) : Observation :=
  let mentioned := l.effects.map (·.cause) ++ l.errors.map (·.cause)
  { effects := l.effects.reverse
    errors := l.errors.reverse
    causes := (l.causes.rows.filter fun r => mentioned.any (l.causes.isCausedBy · r.cause.id)).reverse.map
      (·.cause)
    final
    exit }

/-- The bytes a run wrote to one stream, in order. -/
def Observation.written (o : Observation) (stream : Stream) : ByteArray :=
  o.effects.foldl (init := .empty) fun out e => match e.effect with
    | .write s bytes => if s = stream then out ++ bytes else out
    | _ => out

/-- The console messages of a run, in order. -/
def Observation.console (o : Observation) : List (Level × String) :=
  o.effects.filterMap fun e => match e.effect with
    | .console level text => some (level, text)
    | _ => none

end Host
