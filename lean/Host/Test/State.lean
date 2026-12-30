import Ecma.Machine.Memory
import Host.Cluster
import Host.Jobs
import Host.Waiting

/-!
# The test host's state and atomic operations

The state is what every environment keeps (`Ledger`), FIFO queues of jobs (spec 014 FR9), and what `$262.agent` needs: the
agents that were started, what they wait for (`Waiting`), and the messages between them. What `print` is given goes to the
effects log as a line of standard output.
-/

namespace Host.Test
open Ecma

variable {M : Model}

/-- What the host keeps of an agent while another one runs. -/
structure Resting (M : Model) where
  /-- The cause of the code that it runs. -/
  cause : CauseId := 0
  /-- Its promise jobs. -/
  jobs : List (PendingJob M) := []
  /-- The file it is waiting for. -/
  reading : Option (Nat × String) := none

/-- A job that HostEnqueueTimeoutJob scheduled. -/
structure Timer (M : Model) where
  /-- The number of the agent that it runs in. -/
  agent : Nat
  /-- Its own number. -/
  id : Nat
  /-- The first nanosecond at which it may run. -/
  due : Nat
  job : PendingJob M

/-! A message from one agent to another orders shared memory too: “The host provides a host-synchronizes-with Relation”
(§29.7.5). So it has with it the `past` of the agent that sent it, all that it had done and seen (`Ecma.Machine.Memory`), and
that happens before what the agent does which gets it. -/

/-- What an agent runs that another one started. -/
structure Script (M : Model) where
  /-- The source text, as a String. -/
  sourceText : Value M
  /-- The path of the script that started it. -/
  path : Value M
  past : List Nat

/-- A broadcast that an agent has not retrieved yet. -/
structure Mail (M : Model) where
  agent : Nat
  buffer : Value M
  value : Value M
  /-- The cause of the code that sent it. -/
  cause : CauseId
  past : List Nat

/-- A report that the first agent has not read yet. -/
structure Report (M : Model) where
  /-- A String. -/
  text : Value M
  past : List Nat

/-- The state of the test host. -/
structure State (M : Model) where
  ledger : Ledger := .start
  /-- The promise jobs of the agent that runs, the next one first. -/
  jobs : List (PendingJob M) := []
  /-- How many files the run has asked for. -/
  reads : Nat := 0
  /-- The file that the agent that runs is waiting for: the number of the read, and the path. -/
  reading : Option (Nat × String) := none
  /-- The number of the agent that runs. -/
  running : Nat := 0
  /-- The agents by their numbers, each as it was when another one went on. -/
  resting : List (Resting M) := [{}]
  /-- What the agents from 1 on run. -/
  scripts : List (Script M) := []
  /-- The agents that have begun with their script. -/
  begun : List Nat := []
  /-- Those that said they are leaving. -/
  left : List Nat := []
  waiting : Waiting := {}
  /-- The jobs that HostEnqueueGenericJob scheduled, each with the number of its agent. -/
  tasks : List (Nat × PendingJob M) := []
  timers : List (Timer M) := []
  /-- How many timers there have been. -/
  timerCount : Nat := 0
  /-- The broadcasts that are on their way. -/
  mail : List (Mail M) := []
  reports : List (Report M) := []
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

/-- `characters` in a loop. -/
def charactersLoop : (done : List Char) → List Nat → List Char
  | done, [] => done.reverse
  | done, [u] => (Char.ofNat (if Nat.ble 0xD800 u && Nat.ble u 0xDFFF then 0xFFFD else u) :: done).reverse
  | done, u :: v :: us =>
    if Nat.ble 0xD800 u && Nat.ble u 0xDBFF && Nat.ble 0xDC00 v && Nat.ble v 0xDFFF then
      charactersLoop (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: done) us
    else charactersLoop (Char.ofNat (if Nat.ble 0xD800 u && Nat.ble u 0xDFFF then 0xFFFD else u) :: done) (v :: us)

theorem charactersLoop_eq : ∀ (done : List Char) (us : List Nat), charactersLoop done us = done.reverse ++ characters us
  | done, [] => by simp [charactersLoop, characters]
  | done, [u] => by simp [charactersLoop, characters]
  | done, u :: v :: us => by
    rw [charactersLoop, characters]
    split <;> rw [charactersLoop_eq] <;> simp

def charactersByLoop (us : List Nat) : List Char := charactersLoop [] us

@[csimp] theorem characters_eq : @characters = @charactersByLoop := by
  funext us; rw [charactersByLoop, charactersLoop_eq]; rfl

/-- A String as text. -/
def textOf (s : M.Str) : String := .ofList (characters (M.strUnits s))

/-- The property with a String key that an object has or inherits, when it is a data property; no getter
runs. `fuel` bounds the prototype chain. -/
def dataProperty (σ : M.Store) (key : M.Str) : (fuel : Nat) → Ref → Option (Value M)
  | 0, _ => none
  | f + 1, o => match M.prop σ o (.str key) with
    | some (.data v ..) => some v.val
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

/-- A job for the program: a Record with the fields [[Job]], [[Realm]] and [[ScriptOrModule]]. -/
def jobRecord (job : PendingJob M) (σ : M.Store) : Ref × M.Store :=
  M.alloc σ n%"Record" [(n%"Job", job.job), (n%"Realm", job.realm), (n%"ScriptOrModule", job.scriptOrModule)]

/-- `HostTakeJob ( )`: the job that was enqueued first. What runs from here on runs because of what enqueued it. -/
def takeJob : Op M (State M) := fun _ σ s =>
  match Jobs.dequeue s.ledger s.jobs with
  | some (job, ledger, jobs) =>
    match jobRecord job σ with
    | (r, σ) => .value (.record r) σ { s with ledger, jobs }
  | none => .stop (.stuck n%"HostTakeJob" 0 n%"no job")

/-- `HostSchedulePromiseJob ( _job_, _realm_, _scriptOrModule_ )`: a job joins the queue at its end, with the script or module that has to be active
again when it is invoked. The steps of HostEnqueuePromiseJob (§9.5.5) call it. -/
def schedulePromiseJob (job realm scriptOrModule : Value M) : Op M (State M) := fun _ σ s =>
  .value unused σ { s with jobs := Jobs.enqueue s.ledger s.jobs job realm scriptOrModule }

/-- `HostReportError ( _error_ )`: an error that a job threw and nothing caught. -/
def reportError (error : Value M) : Op M (State M) := fun step σ s =>
  let (name, message) := describe σ error
  .value unused σ { s with ledger := s.ledger.report step .exception name message }

/-! ## Files -/

/-- The parts of a path between its slashes. -/
def parts : (path part : List Nat) → List (List Nat)
  | [], part => [part.reverse]
  | u :: us, part => if Nat.beq u 0x2F then part.reverse :: parts us [] else parts us (u :: part)

/-- `parts` in a loop. -/
def partsLoop : (done : List (List Nat)) → (path part : List Nat) → List (List Nat)
  | done, [], part => (part.reverse :: done).reverse
  | done, u :: us, part => if Nat.beq u 0x2F then partsLoop (part.reverse :: done) us [] else partsLoop done us (u :: part)

theorem partsLoop_eq : ∀ (path : List Nat) (done : List (List Nat)) (part : List Nat), partsLoop done path part = done.reverse ++ parts path part
  | [], done, part => by simp [partsLoop, parts]
  | u :: us, done, part => by
    rw [partsLoop, parts]
    split <;> rw [partsLoop_eq us] <;> simp

def partsByLoop (path part : List Nat) : List (List Nat) := partsLoop [] path part

@[csimp] theorem parts_eq : @parts = @partsByLoop := by
  funext path part; rw [partsByLoop, partsLoop_eq]; rfl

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

/-- Is this choice the result of the read that the agent is waiting for? -/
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

/-! ## Agents -/

/-- The agent `k` runs from here on: what the host keeps of the one before is put away, and that of `k` is taken out. -/
def State.enter (k : Nat) (s : State M) : State M :=
  match Nat.beq k s.running with
  | true => s
  | false => match Machine.nth {} s.resting k with
    | r => { s with
        ledger := s.ledger.enter r.cause, jobs := r.jobs, reading := r.reading, running := k,
        resting := Machine.setNth { cause := s.ledger.current, jobs := s.jobs, reading := s.reading } s.resting s.running }

/-- Where the `Waiting` is. -/
def waitingIn : Waiting.In (State M) where
  get := State.waiting
  set s w := { s with waiting := w }
  running := State.running

/-- The Agent Events Record of an agent, whose Agent Record an operation gets from the algorithm that calls it (§29.2). -/
def eventsOf (σ : M.Store) : Value M → Option Ref
  | .record agent => match M.field σ agent n%"EventsRecord" with
    | .record events => some events
    | _ => none
  | _ => none

/-- Go on when `ready` holds. -/
def awaitThat (ready : State M → Bool) : Op M (State M) := fun step σ s =>
  match ready s with
  | true => .value unused σ s
  | false => Op.wait step σ s

/-- `HostIsFirstAgent ( )`: is it the agent that the run started with? -/
def isFirstAgent : Op M (State M) := fun _ σ s => .value (.bool (Nat.beq s.running 0)) σ s

/-- `HostStartAgent ( _AR_, _sourceText_, _path_ )`: a new agent, whose number is the value. What it does is caused by the code
that started it. _AR_ is the Agent Record of the agent that calls, here and below. -/
def startAgent (AR sourceText path : Value M) : Op M (State M) := fun _ σ s =>
  match eventsOf σ AR with
  | some events => .value (.math (.int (s.scripts.length + 1))) σ { s with
      ledger := s.ledger.spawn .task [s.ledger.current]
      resting := s.resting ++ [{ cause := s.ledger.causes.next }]
      scripts := s.scripts ++ [{ sourceText, path, past := Machine.Memory.past σ events }] }
  | none => .stop (.stuck n%"HostStartAgent" 0 n%"argument types")

/-- `HostAwaitAgent ( _agent_ )`: waits until an agent has begun. -/
def awaitAgent (agent : Value M) : Op M (State M) := fun step σ s =>
  match agent with
  | .math (.int (.ofNat k)) => awaitThat (fun s => Waiting.has k s.begun) step σ s
  | _ => .stop (.stuck n%"HostAwaitAgent" 0 n%"argument types")

/-- `HostBegin ( _AR_ )`: the agent has a realm and begins with its script. -/
def begin (AR : Value M) : Op M (State M) := fun _ σ s =>
  match eventsOf σ AR, Machine.nth? s.scripts (s.running - 1) with
  | some events, some script => .value unused (Machine.Memory.follow events script.past σ) { s with begun := s.running :: s.begun }
  | _, _ => .stop (.stuck n%"HostBegin" 0 n%"argument types")

/-- `HostLeave ( )`: the agent retrieves no more broadcasts. -/
def leave : Op M (State M) := fun _ σ s =>
  .value unused σ { s with left := s.running :: s.left, mail := s.mail.filter fun m => !Nat.beq m.agent s.running }

/-- `HostBroadcast ( _AR_, _buffer_, _value_ )`: sends the two to every agent that was started and has not left. -/
def broadcast (AR buffer value : Value M) : Op M (State M) := fun _ σ s =>
  match eventsOf σ AR with
  | some events => .value unused σ { s with mail := s.mail ++
      ((List.range' 1 s.scripts.length).filter fun k => !Waiting.has k s.left).map fun agent =>
        { agent, buffer, value, cause := s.ledger.current, past := Machine.Memory.past σ events } }
  | none => .stop (.stuck n%"HostBroadcast" 0 n%"argument types")

/-- `HostAwaitRetrieval ( )`: waits until every broadcast was retrieved. -/
def awaitRetrieval : Op M (State M) := awaitThat fun s => s.mail.isEmpty

/-- The first of these that `p` holds of, and the others. -/
def takeFirst {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: as => match p a with
    | true => some (a, as)
    | false => (takeFirst p as).map fun (b, bs) => (b, a :: bs)

/-- `takeFirst` in a loop. -/
@[specialize] def takeFirstLoop {α : Type} (p : α → Bool) : (done : List α) → List α → Option (α × List α)
  | _, [] => none
  | done, a :: as => match p a with
    | true => some (a, done.reverseAux as)
    | false => takeFirstLoop p (a :: done) as

theorem takeFirstLoop_eq {α : Type} (p : α → Bool) : ∀ (as done : List α),
    takeFirstLoop p done as = (takeFirst p as).map fun (b, bs) => (b, done.reverse ++ bs)
  | [], _ => rfl
  | a :: as, done => by
    rw [takeFirstLoop, takeFirst]
    split
    · simp [List.reverseAux_eq]
    · rw [takeFirstLoop_eq p as]; cases takeFirst p as <;> simp

@[specialize] def takeFirstByLoop {α : Type} (p : α → Bool) (as : List α) : Option (α × List α) := takeFirstLoop p [] as

@[csimp] theorem takeFirst_eq : @takeFirst = @takeFirstByLoop := by
  funext α p as; rw [takeFirstByLoop, takeFirstLoop_eq]; cases takeFirst p as <;> rfl

/-- `HostRetrieve ( _AR_ )`: waits for a broadcast, which is a Record with the fields [[Buffer]] and [[Value]]. The agent goes
on because of the one that sent it, too. -/
def retrieve (AR : Value M) : Op M (State M) := fun step σ s =>
  match eventsOf σ AR, takeFirst (fun m => Nat.beq m.agent s.running) s.mail with
  | none, _ => .stop (.stuck n%"HostRetrieve" 0 n%"argument types")
  | some events, some (m, mail) => match M.alloc σ n%"Record" [(n%"Buffer", m.buffer), (n%"Value", m.value)] with
    | (r, σ) => .value (.record r) (Machine.Memory.follow events m.past σ) { s with
        mail, ledger := s.ledger.begin (.message 0) [s.ledger.current, m.cause] }
  | some _, none => Op.wait step σ s

/-- `HostReport ( _AR_, _text_ )`: a report, for the first agent to read. -/
def report (AR text : Value M) : Op M (State M) := fun _ σ s =>
  match eventsOf σ AR with
  | some events => .value unused σ { s with reports := s.reports ++ [{ text, past := Machine.Memory.past σ events }] }
  | none => .stop (.stuck n%"HostReport" 0 n%"argument types")

/-- `HostTakeReport ( _AR_ )`: the report that came first of those that are left, or *null*. -/
def takeReport (AR : Value M) : Op M (State M) := fun _ σ s =>
  match eventsOf σ AR, s.reports with
  | some _, [] => .value .null σ s
  | some events, r :: reports => .value r.text (Machine.Memory.follow events r.past σ) { s with reports }
  | none, _ => .stop (.stuck n%"HostTakeReport" 0 n%"argument types")

/-- `HostMonotonicNow ( )`: the time in milliseconds, with its fraction. -/
def monotonicNow : Op M (State M) :=
  Waiting.readClock waitingIn fun ns => .num (M.numOf (.ofRat (mkRat ns 1000000)))

/-- A duration in milliseconds that a program gave: one that is not a number, or negative, is none at all. -/
def duration (x : M.Number) : Math :=
  match M.numMath x with
  | some t => match Math.lt t 0 with
    | true => 0
    | false => t
  | none => match M.numLt (M.numOf 0) x with
    | true => .posInf
    | false => 0

/-- `HostTimeAfter ( _milliseconds_ )`: the time in milliseconds when a duration that starts now is over. -/
def timeAfter (milliseconds : Value M) : Op M (State M) := fun step σ s =>
  match milliseconds with
  | .num x => Waiting.readClock waitingIn
      (fun ns => .math (((Math.ofRat (mkRat ns 1000000)).add (duration x)).getD .posInf)) step σ s
  | _ => .stop (.stuck n%"HostTimeAfter" 0 n%"argument types")

/-- `HostSleepUntil ( _time_ )`: waits for a time. -/
def sleepUntil (time : Value M) : Op M (State M) := fun step σ s =>
  match time with
  | .math t => Waiting.waitUntil waitingIn t step σ s
  | _ => .stop (.stuck n%"HostSleepUntil" 0 n%"argument types")

/-! ## Jobs that are no promise jobs -/

/-- The number of the agent that a realm belongs to: “the agent signified by _realm_.[[AgentSignifier]]” (§9.5.4). -/
def agentOf (σ : M.Store) : Value M → Option Nat
  | .record r => match M.field σ r n%"AgentSignifier" with
    | .enum k => some k
    | _ => none
  | _ => none

/-- HostEnqueueGenericJob ( _job_, _realm_ ) (§9.5.4) -/
def enqueueGenericJob (job realm : Value M) : Op M (State M) := fun _ σ s =>
  match agentOf σ realm with
  | some k => .value unused σ { s with tasks := s.tasks ++ [(k, { job, realm, cause := s.ledger.current })] }
  | none => .stop (.stuck n%"HostEnqueueGenericJob" 0 n%"argument types")

/-- HostEnqueueTimeoutJob ( _timeoutJob_, _realm_, _milliseconds_ ) (§9.5.6): “to be performed after at least _milliseconds_
milliseconds”, from the latest time that an agent knows. -/
def enqueueTimeoutJob (job realm milliseconds : Value M) : Op M (State M) := fun _ σ s =>
  match agentOf σ realm, milliseconds with
  | some agent, .num x => match Waiting.nanoseconds (duration x) with
    | some ns => .value unused σ { s with
        timerCount := s.timerCount + 1
        timers := s.timers ++ [⟨agent, s.timerCount, s.waiting.now + ns, { job, realm, cause := s.ledger.current }⟩] }
    | none => .stop (.stuck n%"HostEnqueueTimeoutJob" 0 n%"argument types")
  | _, _ => .stop (.stuck n%"HostEnqueueTimeoutJob" 0 n%"argument types")

/-- The timer of an agent that is due first; of two that are due at the same time, the one that was set first. -/
def firstDue (k : Nat) : List (Timer M) → Option (Timer M)
  | [] => none
  | t :: ts => match Nat.beq t.agent k, firstDue k ts with
    | true, some u => match Nat.blt u.due t.due with
      | true => some u
      | false => some t
    | true, none => some t
    | false, u => u

/-- `firstDue` in a loop, from the last one on: `u` is the first that is due of those after. -/
def firstDueLoop (k : Nat) (ts : List (Timer M)) : Option (Timer M) :=
  ts.reverse.foldl (init := none) fun u t => match Nat.beq t.agent k, u with
    | true, some u => match Nat.blt u.due t.due with
      | true => some u
      | false => some t
    | true, none => some t
    | false, u => u

@[csimp] theorem firstDue_eq : @firstDue = @firstDueLoop := by
  funext M k ts
  rw [firstDueLoop, List.foldl_reverse]
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [firstDue, List.foldr_cons, ← ih]

/-- Whether an agent waits for a promise that `Atomics.waitAsync` gave: a Waiter Record of it whose [[PromiseCapability]] is
not ~blocking~ (§25.4.1). -/
def awaitsNotification (σ : M.Store) (s : State M) : Bool :=
  s.waiting.lists.any fun (_, _, wl) => match M.field σ wl n%"Waiters" with
    | .list waiters => (M.elems σ waiters).any fun
      | .record w => match M.field σ w n%"AgentSignifier", M.field σ w n%"PromiseCapability" with
        | .enum k, .record _ => Nat.beq k s.running
        | _, _ => false
      | _ => false
    | _ => false

/-- `HostHasTask ( )`: is a job ready for the agent that is no promise job? A timer is, when its time is not after the latest
one that an agent knows. -/
def hasTask : Op M (State M) := fun _ σ s =>
  .value (.bool (s.tasks.any (fun t => Nat.beq t.1 s.running) || match firstDue s.running s.timers with
    | some t => Nat.ble t.due s.waiting.now
    | none => false)) σ s

/-- `HostAwaitsTask ( )`: is there a job for the agent that is no promise job, or can there be one? -/
def awaitsTask : Op M (State M) := fun _ σ s =>
  .value (.bool (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome ||
    awaitsNotification σ s)) σ s

/-- `HostTakeTask ( )`: waits for a job that is no promise job. One that is scheduled already goes first, then a timer when its
time has come. -/
def takeTask : Op M (State M) := fun step σ s =>
  match takeFirst (fun t => Nat.beq t.1 s.running) s.tasks with
  | some ((_, job), tasks) => match jobRecord job σ with
    | (r, σ) => .value (.record r) σ { s with tasks, ledger := s.ledger.enter job.cause }
  | none => match firstDue s.running s.timers with
    | some t => match jobRecord t.job σ with
      | (r, σ) => Waiting.goOnFrom waitingIn t.due (fun _ => .record r) step σ { s with
          timers := s.timers.filter fun u => !Nat.beq u.id t.id
          ledger := s.ledger.begin (.timer t.id) [t.job.cause] }
    | none => Op.wait step σ s

/-! ## Garbage collection (spec 013 FR5) -/

/-- Everything that the host refers to for the agent that runs: its jobs, and what it waits for. The jobs of other agents are left
out, because they would lead to WeakRefs whose targets those agents still use, in frames that are not looked at. A WaiterList Record
has the Waiter Records of all agents, and the search does not go into those of others (`Garbage.isForeign`). The host collects garbage
only when a program asks for it, with `$262.gc`. -/
def State.values (s : State M) : List (Value M) :=
  let ofJob (j : PendingJob M) : List (Value M) := [j.job, j.realm, j.scriptOrModule]
  s.jobs.flatMap ofJob ++ (s.tasks.filter fun t => Nat.beq t.1 s.running).flatMap (fun t => ofJob t.2) ++
    (s.timers.filter fun t => Nat.beq t.agent s.running).flatMap (fun t => ofJob t.job) ++
    s.waiting.lists.flatMap fun (block, _, wl) => [.record block, .record wl]

/-! ## The environment -/

/-- What an agent whose operation asks for a choice needs to go on. -/
inductive Need where
  /-- The text of a file. -/
  | file (read : Nat) (path : String)
  | random
  /-- This time, in nanoseconds, or a later one. -/
  | time (t : Nat)
  /-- Which of these objects and symbols, which nothing refers to, are taken. -/
  | garbage (objs : List Ref)
  /-- Something that another agent does. -/
  | others
deriving DecidableEq, Repr

/-- Whether a choice is what an agent needs, when the host is in the state `s`. -/
def Need.allows (s : State M) : Need → Choice → Bool
  | .file read _, .io n _ => Nat.beq read n
  | .random, .random _ => true
  | .garbage objs, ch => isCollection objs ch
  | .time t, .now ns => Nat.ble (Nat.max t s.waiting.now) ns
  | _, _ => false

/-- An operation that the host does in one step, and what the agent that calls it needs if it asks for a choice. -/
structure Atom (M : Model) where
  op : Op M (State M)
  need : M.Store → State M → Need := fun _ _ => .others

/-- What an agent needs that waits for a time in milliseconds. -/
def needOfTime (time : Math) : Need :=
  match Waiting.nanoseconds time with
  | some t => .time t
  | none => .others

/-- The same for a time that is an argument. -/
def needOfArgument : Value M → Need
  | .math time => needOfTime time
  | _ => .others

/-- What an agent needs that waits for a file. -/
def needOfRead (s : State M) : Need :=
  match s.reading with
  | some (read, path) => .file read path
  | none => .others

/-- What an agent needs that waits for a job, when none is there. -/
def needOfTask (s : State M) : Need :=
  match firstDue s.running s.timers with
  | some t => .time t.due
  | none => .others

/-- The operation with a name. -/
def named (alg : AlgId) : List (Name × Atom M) → Option (Atom M)
  | [] => none
  | (n, a) :: as => match Nat.beq alg n with
    | true => some a
    | false => named alg as

/-- The operations that every program has. -/
def ofEveryProgram : (args : List (Value M)) → List (Name × Atom M)
  | [] => [
    (n%"#currentTime", ⟨Waiting.currentTime waitingIn, fun _ _ => .time 0⟩),
    (n%"#currentTimeInNanoseconds", ⟨Waiting.currentTimeInNanoseconds waitingIn, fun _ _ => .time 0⟩),
    (n%"#random", ⟨random, fun _ _ => .random⟩),
    (n%"#isInCriticalSection", { op := Waiting.isInCriticalSection waitingIn none }),
    (n%"#registersForCleanup", { op := registersForCleanup }),
    (n%"#additionalTimeout", { op := Waiting.additionalTimeout })]
  | [a] => [
    (n%"#enterCriticalSection", { op := Waiting.enterCriticalSection waitingIn a }),
    (n%"#leaveCriticalSection", { op := Waiting.leaveCriticalSection waitingIn a }),
    (n%"#isInCriticalSection", { op := Waiting.isInCriticalSection waitingIn (some a) }),
    (n%"#suspendAgent", ⟨Waiting.suspendAgent waitingIn a, fun _ _ => needOfArgument a⟩),
    (n%"#wakeAgent", { op := Waiting.wakeAgent waitingIn a }),
    (n%"#hostReferences", { op := hostReferences State.values a }),
    (n%"#garbageToTake", ⟨garbageToTake a, fun σ _ => .garbage (addressesIn σ a)⟩)]
  | [a, b] => [(n%"#waiterList", { op := Waiting.waiterList waitingIn a b })]
  | _ => []

/-- The operations that `Program.lean` declares. -/
def ofTestHost : (args : List (Value M)) → List (Name × Atom M)
  | [] => [
    (n%"HostHasJob", { op := hasJob }),
    (n%"HostTakeJob", { op := takeJob }),
    (n%"HostHasTask", { op := hasTask }),
    (n%"HostAwaitsTask", { op := awaitsTask }),
    (n%"HostTakeTask", ⟨takeTask, fun _ => needOfTask⟩),
    (n%"HostIsFirstAgent", { op := isFirstAgent }),
    (n%"HostLeave", { op := leave }),
    (n%"HostAwaitRetrieval", { op := awaitRetrieval }),
    (n%"HostMonotonicNow", ⟨monotonicNow, fun _ _ => .time 0⟩)]
  | [a] => [
    (n%"HostPrint", { op := printLine a }),
    (n%"HostReportError", { op := reportError a }),
    (n%"HostStartRead", { op := startRead a }),
    (n%"HostFinishRead", ⟨finishRead a, fun _ => needOfRead⟩),
    (n%"HostAwaitAgent", { op := awaitAgent a }),
    (n%"HostBegin", { op := begin a }),
    (n%"HostRetrieve", { op := retrieve a }),
    (n%"HostTakeReport", { op := takeReport a }),
    (n%"HostTimeAfter", ⟨timeAfter a, fun _ _ => .time 0⟩),
    (n%"HostSleepUntil", ⟨sleepUntil a, fun _ _ => needOfArgument a⟩)]
  | [a, b] => [
    (n%"HostResolveSpecifier", { op := resolveSpecifier a b }),
    (n%"HostReport", { op := report a b })]
  | [a, b, c] => [
    (n%"HostSchedulePromiseJob", { op := schedulePromiseJob a b c }),
    (n%"HostStartAgent", { op := startAgent a b c }),
    (n%"HostBroadcast", { op := broadcast a b c })]
  | _ => []

/-- An operation that is not one of ECMA-262's hooks. -/
def atom? (alg : AlgId) (args : List (Value M)) : Option (Atom M) :=
  match named alg (ofTestHost args) with
  | some a => some a
  | none => named alg (ofEveryProgram args)

/-- What an agent needs that calls an operation of the host, if it asks for a choice (`need_exact`). -/
def need (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State M) : Need :=
  match atom? alg args with
  | some a => a.need σ s
  | none => .others


/-- The state with another ledger. -/
def State.setLedger (s : State M) (ledger : Ledger) : State M := { s with ledger }

/-- The host-defined operations of ECMA-262. -/
def hooks : Hooks M (State M) where
  makeJobCallback := Jobs.makeJobCallback State.ledger
  callJobCallback := Jobs.callJobCallback State.ledger State.setLedger
  enqueueGenericJob := enqueueGenericJob
  enqueueTimeoutJob := enqueueTimeoutJob

/-- The test host (spec 014 FR9). -/
def environment (M : Model) : Environment M where
  State := State M
  hooks := hooks
  own alg args := (atom? alg args).map (·.op)
  ledger := State.ledger
  jobs s := s.jobs.map (·.job)
  final _ _ := ""

/-- What was printed, a string for each call. -/
def printed (l : Ledger) : List String :=
  l.effects.reverse.filterMap fun e => match e.effect with
    | .write .stdout bytes => (String.fromUTF8? bytes).map fun s => (s.dropEnd 1).toString
    | _ => none

end Host.Test
