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
  /-- How many files the run has asked for. -/
  reads : Nat := 0
  /-- The file it is waiting for: the number of the read, and the path. -/
  reading : Option (Nat × String) := none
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

/-! ## Files -/

/-- The parts of a path between its slashes. -/
def parts : (path part : List Nat) → List (List Nat)
  | [], part => [part.reverse]
  | u :: us, part => if Nat.beq u 0x2F then part.reverse :: parts us [] else parts us (u :: part)

/-- Go from the directory `dir`, whose parts are latest first, along a path: `.` stays and `..` goes up, but
not out of the root, whose only part is empty. -/
def walk : (dir path : List (List Nat)) → List (List Nat)
  | dir, [] => dir
  | dir, p :: ps =>
    if decide (p = [0x2E]) then walk dir ps
    else if decide (p = [0x2E, 0x2E]) then match dir with
      | [] | [0x2E, 0x2E] :: _ => walk (p :: dir) ps
      | [[]] => walk [[]] ps
      | _ :: dir => walk dir ps
    else walk (p :: dir) ps

/-- The path that a module specifier means in the file `base`: "All module specifiers used by Test262 begin
with the character sequence `./`", and are relative to the file's directory (INTERPRETING.md). -/
def resolve (base specifier : List Nat) : List Nat :=
  let dir := (parts base []).reverse.tail
  let path := walk (match specifier with | 0x2F :: _ => [] | _ => dir) (parts specifier [])
  [0x2F].intercalate path.reverse

/-- `HostResolveSpecifier ( _base_, _specifier_ )`: `resolve` for a String; a _base_ of *undefined* is the
directory the runner is in. -/
def resolveSpecifier (base specifier : Value M) : Op M (State M) := fun _ σ s =>
  match base, specifier with
  | .str b, .str n => .value (.str (M.strOfUnits (resolve (M.strUnits b) (M.strUnits n)))) σ s
  | .undefined, .str n => .value (.str (M.strOfUnits (resolve [] (M.strUnits n)))) σ s
  | _, _ => .stop (.stuck n%"HostResolveSpecifier" 0 n%"not a String")

/-- `HostStartRead ( _path_ )`: asks for a file; the value is the number of the read. -/
def startRead (path : Value M) : Op M (State M) := fun _ σ s =>
  match path with
  | .str p => .value (.math (.int s.reads)) σ
      { s with reads := s.reads + 1, reading := some (s.reads, textOf p) }
  | _ => .stop (.stuck n%"HostStartRead" 0 n%"not a String")

/-- Is this choice the result of the read that the host is waiting for? -/
def isResult (s : State M) : Choice → Bool
  | .io n _ => (s.reading.map fun r => Nat.beq r.1 n).getD false
  | _ => false

/-- The text of a file, as a String; *null* when it could not be read, or is not UTF-8. -/
def textValue : Choice → Value M
  | .io _ (.ok bytes) => match String.fromUTF8? bytes with
    | some text => .str (M.strOfUnits (Utf16.unitsOfString text))
    | none => .null
  | _ => .null

/-- `HostFinishRead ( _read_ )`: the text of the file asked for, which comes from outside: it is a choice of
the run (spec 014 FR3). -/
def finishRead (_read : Value M) : Op M (State M) := fun _ σ s =>
  .choose (choose (isResult s) fun ch => (textValue ch, σ, { s with reading := none }))

/-- The operations that `Program.lean` declares, and those of every program. -/
def own (alg : AlgId) (args : List (Value M)) : Option (Op M (State M)) :=
  match args with
  | [] =>
    if Nat.beq alg n%"HostHasJob" then some hasJob
    else if Nat.beq alg n%"HostTakeJob" then some takeJob
    else if Nat.beq alg n%"#currentTime" then some currentTime
    else if Nat.beq alg n%"#random" then some random
    else none
  | [a] =>
    if Nat.beq alg n%"HostPrint" then some (printLine a)
    else if Nat.beq alg n%"HostReportError" then some (reportError a)
    else if Nat.beq alg n%"HostStartRead" then some (startRead a)
    else if Nat.beq alg n%"HostFinishRead" then some (finishRead a)
    else none
  | [a, b] =>
    if Nat.beq alg n%"HostResolveSpecifier" then some (resolveSpecifier a b)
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
