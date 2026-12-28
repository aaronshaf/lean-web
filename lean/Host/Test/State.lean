import Host.Jobs

/-!
# The test host's state and atomic operations

The state is what every environment keeps (`Ledger`) and a FIFO queue of promise jobs (spec 014 FR9).
What `print` is given goes to the effects log as a line of standard output.
-/

namespace Host.Test
open Ecma

variable {M : Model}

/-- The state of the test host. -/
structure State (M : Model) where
  ledger : Ledger := .start
  /-- The promise jobs that have not run yet, the next one first. -/
  jobs : List (PendingJob M) := []
deriving Inhabited

/-! ## Text for the outside -/

/-- The characters of a String: a lone surrogate, which no character can stand for, is U+FFFD
(spec 004 FR18). -/
def characters : List Nat → List Char
  | [] => []
  | [u] => [Char.ofNat (if Nat.ble 0xD800 u && Nat.ble u 0xDFFF then 0xFFFD else u)]
  | u :: v :: us =>
    if Nat.ble 0xD800 u && Nat.ble u 0xDBFF && Nat.ble 0xDC00 v && Nat.ble v 0xDFFF then
      Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: characters us
    else Char.ofNat (if Nat.ble 0xD800 u && Nat.ble u 0xDFFF then 0xFFFD else u) :: characters (v :: us)

/-- A String as text. -/
def textOf (s : M.Str) : String := .ofList (characters (M.strUnits s))

/-- The property with a String key that an object has or inherits, when it is a data property; no getter
runs. `fuel` bounds the prototype chain. -/
def dataProperty (σ : M.Store) (key : M.Str) : (fuel : Nat) → Ref → Option (Value M)
  | 0, _ => none
  | f + 1, o => match M.prop σ o (.str key) with
    | some (.data v ..) => some v
    | some _ => none
    | none => match M.field σ o n%"Prototype" with
      | .obj p => dataProperty σ key f p
      | _ => none

/-- A thrown value as text, without running any of the program: its class, which is the name of its
constructor, and its message. The class is empty when the value is not an object. -/
def describe (σ : M.Store) : Value M → String × String
  | .obj o =>
    let property (o : Ref) (key : Utf16) : Option String :=
      match dataProperty σ (M.strLit key) 1000 o with
      | some (.str s) => some (textOf s)
      | _ => none
    let name := match dataProperty σ (M.strLit u%"constructor") 1000 o with
      | some (.obj c) => (property c u%"name").getD ""
      | _ => ""
    (name, (property o u%"message").getD "")
  | .str s => ("", textOf s)
  | .undefined => ("", "undefined")
  | .null => ("", "null")
  | .bool true => ("", "true")
  | .bool false => ("", "false")
  | .num _ => ("", "a Number")
  | .big _ => ("", "a BigInt")
  | .sym _ => ("", "a Symbol")
  | _ => ("", "not a language value")

/-! ## The operations -/

/-- `HostPrint ( _text_ )`: one line of standard output. -/
def printLine (text : Value M) : Op M (State M) := fun step σ s =>
  match text with
  | .str t => .value unused σ
      { s with ledger := s.ledger.log step (.write .stdout (textOf t ++ "\n").toUTF8) }
  | _ => .stop (.stuck n%"HostPrint" 0 n%"not a String")

/-- `HostHasJob ( )`: is there a job to run? -/
def hasJob : Op M (State M) := fun _ σ s => .value (.bool !s.jobs.isEmpty) σ s

/-- `HostTakeJob ( )`: the job that was enqueued first, as a Record with the fields [[Job]] and [[Realm]].
What runs from here on runs because of what enqueued it. -/
def takeJob : Op M (State M) := fun _ σ s =>
  match Jobs.dequeue s.ledger s.jobs with
  | some (job, ledger, jobs) =>
    match M.alloc σ n%"Record" [(n%"Job", job.job), (n%"Realm", job.realm)] with
    | (r, σ) => .value (.record r) σ { s with ledger, jobs }
  | none => .stop (.stuck n%"HostTakeJob" 0 n%"no job")

/-- `HostReportError ( _error_ )`: an error that a job threw and nothing caught. -/
def reportError (error : Value M) : Op M (State M) := fun step σ s =>
  let (name, message) := describe σ error
  .value unused σ { s with ledger := s.ledger.report step .exception name message }

/-- The operations that `Program.lean` declares. -/
def own (alg : AlgId) (args : List (Value M)) : Option (Op M (State M)) :=
  match args with
  | [] =>
    if Nat.beq alg n%"HostHasJob" then some hasJob
    else if Nat.beq alg n%"HostTakeJob" then some takeJob
    else none
  | [a] =>
    if Nat.beq alg n%"HostPrint" then some (printLine a)
    else if Nat.beq alg n%"HostReportError" then some (reportError a)
    else none
  | _ => none

/-- HostEnqueuePromiseJob ( _job_, _realm_ ) (§9.5.5): the job joins the queue at its end. -/
def enqueuePromiseJob (job realm : Value M) : Op M (State M) := fun _ σ s =>
  .value unused σ { s with jobs := Jobs.enqueue s.ledger s.jobs job realm }

/-- The state with another ledger. -/
def State.setLedger (s : State M) (ledger : Ledger) : State M := { s with ledger }

/-- The host-defined operations of ECMA-262. -/
def hooks : Hooks M (State M) where
  makeJobCallback := Jobs.makeJobCallback State.ledger
  callJobCallback := Jobs.callJobCallback State.ledger State.setLedger
  enqueuePromiseJob := enqueuePromiseJob

/-- The test host (spec 014 FR9). -/
def environment (M : Model) : Environment M where
  State := State M
  hooks := hooks
  own := own
  ledger := State.ledger
  jobs s := s.jobs.map (·.job)
  final _ _ := ""

/-- What was printed, a string for each call. -/
def printed (l : Ledger) : List String :=
  l.effects.reverse.filterMap fun e => match e.effect with
    | .write .stdout bytes => (String.fromUTF8? bytes).map fun s => (s.dropEnd 1).toString
    | _ => none

end Host.Test
