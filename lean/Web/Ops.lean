import Ecma.Machine.Eval
import Web.State

/-!
# The atomic operations of a page

What the web environment does in one step (spec 011 FR12): the choice point of the event loop, the effect
points, the queues, and the causes. Everything with several steps is an algorithm of the program that
calls these by name. Each operation's comment quotes the step of the standard it carries out.
-/

namespace Web

open Ecma Host

variable {M : Model}

/-- An operation that changes the state and returns a value. -/
def act (v : Value M) (f : State M → State M) : Op M (State M) := fun _ σ s => .value v σ (f s)

/-- The arguments are not what the operation takes. -/
def badArgs (op : Name) : Op M (State M) := fun _ _ _ => .stop (.stuck op 0 n%"argument types")

/-- A String of the algorithms, from Lean's. -/
def str (s : String) : Value M := .str (M.strOfUnits (Utf16.unitsOfString s))

/-- A String of the algorithms, packed. -/
def packed (s : M.Str) : Utf16 := .ofUnits (M.strUnits s)

/-- The characters of a sequence of code units; a lone surrogate is U+FFFD, as when it is encoded
(Encoding §4.2, “convert” to scalar values). -/
def characters : List Nat → List Char
  | [] => []
  | u :: us => match Nat.ble 0xD800 u && Nat.ble u 0xDFFF with
    | false => Char.ofNat u :: characters us
    | true => match us with
      | v :: vs => match Nat.ble u 0xDBFF && Nat.ble 0xDC00 v && Nat.ble v 0xDFFF with
        | true => Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: characters vs
        | false => Char.ofNat 0xFFFD :: characters (v :: vs)
      | [] => [Char.ofNat 0xFFFD]

/-- A String as text, for the effects log and reports. -/
def text (s : M.Str) : String := .ofList (characters (M.strUnits s))

/-! ## Taking work out -/

/-- The first task of a source, and the others. -/
def takeTask (source : Name) : List (Task M) → Option (Task M × List (Task M))
  | [] => none
  | t :: ts => match Nat.beq t.source source with
    | true => some (t, ts)
    | false => match takeTask source ts with
      | some (u, ts) => some (u, t :: ts)
      | none => none

/-- The timer with a key, and the others. -/
def takeTimer (key : Nat) : List (Timer M) → Option (Timer M × List (Timer M))
  | [] => none
  | t :: ts => match Nat.beq t.key key with
    | true => some (t, ts)
    | false => match takeTimer key ts with
      | some (u, ts) => some (u, t :: ts)
      | none => none

/-- The request with a number, and the others. -/
def takeRequest (id : Nat) : List (OpenRequest M) → Option (OpenRequest M × List (OpenRequest M))
  | [] => none
  | r :: rs => match Nat.beq r.id id with
    | true => some (r, rs)
    | false => match takeRequest id rs with
      | some (q, rs) => some (q, r :: rs)
      | none => none

/-- One occurrence of an event fewer. -/
def spend (ev : UserEvent) : List (UserEvent × Nat) → List (UserEvent × Nat)
  | [] => []
  | (e, n) :: es => match decide (e = ev) with
    | true => (e, n - 1) :: es
    | false => (e, n) :: spend ev es

/-- A closure with one more argument given. -/
def give (v : Value M) : Value M → Value M
  | .closure alg captured => .closure alg (captured ++ [v])
  | f => f

/-! ## The choice point -/

/-- A response as the Fetch standard's struct (Fetch §2.2.6): “A network error is a response whose type
is "error", status is 0, status message is the empty byte sequence, header list is « », body is null”. -/
def response (r : ResponseSpec) (σ : M.Store) : Value M × M.Store :=
  let fields : List (Name × Value M) := match r with
    | .networkError => [(n%"type", str "error"), (n%"status", .math 0), (n%"status message", str ""),
        (n%"body", .null)]
    | .response r => [(n%"type", str "default"), (n%"status", .math (.int r.status)),
        (n%"status message", match String.fromUTF8? r.statusText with | some s => str s | none => .absent),
        (n%"body", match String.fromUTF8? r.body with | some s => str s | none => .absent)]
  match M.alloc σ n%"response" fields with
  | (r, σ) => (.record r, σ)

/-- The algorithm that carries out a user event, with what it needs. -/
def userEvent : UserEvent → Value M
  | .click target => .closure n%"user event: click" [str target]
  | .input target value => .closure n%"user event: input" [str target, str value]
  | .press key => .closure n%"user event: press" [str key]
  | .focus target => .closure n%"user event: focus" [str target]
  | .blur => .closure n%"user event: blur" []

/-- ~nothing~: a choice that leaves nothing to run. -/
def nothing : Value M := .enum n%"nothing"

/-- What a choice of the event loop does: the work to run now, and the state it runs in. Whatever comes
from outside is a new cause (spec 014 FR4); a timer and a response follow from the code that set the
timer or made the request. -/
def happen (σ : M.Store) (s : State M) : Choice → Value M × M.Store × State M
  | .nextTask i => (.closure n%"run a task" [], σ, { s with chosen := State.sources[i]? })
  | .timerFires key => match takeTimer key s.timers with
    | some (t, timers) =>
      (t.item, σ, { s with timers, ledger := s.ledger.begin (.timer key) [t.cause] })
    | none => (nothing, σ, s)
  | .response id r => match takeRequest id s.requests with
    | some (q, requests) => match response r σ with
      | (v, σ) => (give v q.item, σ,
          { s with requests, ledger := s.ledger.begin (.response id) [q.cause] })
    | none => (nothing, σ, s)
  | .userEvent ev => (userEvent ev, σ,
      { s with events := spend ev s.events, ledger := s.ledger.begin (.userEvent ev) [] })
  | .now t => (nothing, σ, { s with clock := t })
  | _ => (nothing, σ, s)

/-- `next work ( )`: what the page does next (spec 020 FR5). The one choice point of the event loop
(spec 014 FR3): the choice has to be one that `State.offers` lists. -/
def nextWork : Op M (State M) := fun _ σ s =>
  .choose (Host.choose (fun ch => decide (ch ∈ s.offers)) (happen σ s))

/-! ## The task queues (HTML §8.1.7) -/

/-- `append to the task queue ( source, task )`: “Append task to queue.” (HTML, queue a task, step 10),
where the queue is “the task queue to which source is associated”. -/
def appendTask (source : Name) (task : Value M) : Op M (State M) := act Host.unused fun s =>
  { s with tasks := s.tasks ++ [⟨⟨task, s.ledger.current⟩, source, none⟩] }

/-- `take the task ( )`: “Set oldestTask to the first runnable task in taskQueue, and remove it from
taskQueue.” (HTML, event loop processing model, step 2.3), for the queue the choice named. -/
def takeTheTask : Op M (State M) := fun _ σ s =>
  match s.chosen with
  | none => .stop (.stuck n%"take the task" 0 n%"no task queue chosen")
  | some source => match takeTask source s.tasks with
    | none => .stop (.stuck n%"take the task" 0 n%"the task queue is empty")
    | some (t, tasks) =>
      .value t.item σ { s with tasks, chosen := none, ledger := s.ledger.begin .task [t.cause] }

/-- `enqueue the microtask ( task )`: “Enqueue microtask on eventLoop's microtask queue.” (HTML, queue a
microtask, step 9) -/
def enqueueMicrotask (task : Value M) : Op M (State M) := act Host.unused fun s =>
  { s with microtasks := s.microtasks ++ [⟨⟨task, s.ledger.current⟩, n%"microtask task source", none⟩] }

/-- `has a microtask ( )`: “While the event loop's microtask queue is not empty” (HTML, perform a
microtask checkpoint, step 3) -/
def hasMicrotask : Op M (State M) := fun _ σ s => .value (.bool !s.microtasks.isEmpty) σ s

/-- `dequeue a microtask ( )`: “the result of dequeuing from the event loop's microtask queue” (HTML,
perform a microtask checkpoint, step 3.1). A promise job runs because of the code that settled the
promise; HostCallJobCallback joins the code that registered the reaction (`Host.Jobs`). -/
def dequeueMicrotask : Op M (State M) := fun _ σ s =>
  match s.microtasks with
  | [] => .stop (.stuck n%"dequeue a microtask" 0 n%"the microtask queue is empty")
  | t :: microtasks =>
    .value t.item σ { s with microtasks, ledger := match t.job with
      | some _ => s.ledger.enter t.cause
      | none => s.ledger.begin .microtask [t.cause] }

/-- HostEnqueuePromiseJob ( _job_, _realm_ ) (HTML §8.1.6.6.4): “Queue a microtask to perform the
following steps”. The steps are the algorithm `run a promise job`. -/
def enqueuePromiseJob (job realm : Value M) : Op M (State M) := fun _ σ s =>
  match M.alloc σ n%"task" [(n%"steps", .closure n%"run a promise job" [job, realm]),
      (n%"source", .enum n%"microtask task source"), (n%"document", .null)] with
  | (r, σ) => .value Host.unused σ { s with microtasks := s.microtasks ++
      [⟨⟨.record r, s.ledger.current⟩, n%"microtask task source", some job⟩] }

/-! ## Timers and requests -/

/-- `start a timer ( orderingIdentifier, milliseconds, completionSteps )`: the steps of “run steps after a
timeout” that run in parallel (HTML §8.7, step 4). Returns the *timerKey*. -/
def startTimer (ordering : M.Str) (milliseconds : Nat) (steps : Value M) : Op M (State M) := fun _ σ s =>
  .value (.math (.int s.made)) σ { s with
    made := s.made + 1
    timers := s.timers ++
      [⟨⟨steps, s.ledger.current⟩, s.made, packed ordering, s.clock, milliseconds⟩] }

/-- `start a request ( method, url, processResponse )`: the request leaves the page (spec 020 FR8,
spec 014 FR5), and *processResponse* waits for its response. -/
def startRequest (kind : RequestKind) (method url : M.Str) (steps : Value M) : Op M (State M) :=
  fun step σ s => .value Host.unused σ { s with
    made := s.made + 1
    requests := s.requests ++ [⟨⟨steps, s.ledger.current⟩, s.made, packed method, packed url⟩]
    ledger := s.ledger.log step (.request kind (text method) (text url)) }

/-! ## Callbacks and their causes -/

/-- `the incumbent settings object ( )` (HTML §8.1.3.5.2). A page of M1 has one settings object, so the
value stands for it, with the cause of the code that asks. Web IDL stores it as the callback context of
every callback (Web IDL §3.2.19, §3.2.20), which is when the callback is registered. -/
def incumbentSettings : Op M (State M) := fun _ σ s =>
  .value (Jobs.causeValue s.ledger.current) σ s

/-- `prepare to run a callback ( settings )` (HTML §8.1.4.4): from here to `clean up after running a
callback`, the code runs because of what called the callback and of what registered it
(spec 014 FR6). -/
def prepareCallback (settings : Value M) : Op M (State M) := fun _ σ s =>
  match Jobs.cause? settings with
  | none => .stop (.stuck n%"prepare to run a callback" 0 n%"not a settings object")
  | some registered => match decide (registered < s.ledger.causes.next) with
    | false => .stop (.stuck n%"prepare to run a callback" 0 n%"not a settings object")
    | true => .value Host.unused σ { s with
        returning := s.ledger.current :: s.returning
        ledger := match s.ledger.causes.isCausedBy s.ledger.current registered with
          | true => s.ledger
          | false => s.ledger.begin .listener [s.ledger.current, registered] }

/-- `clean up after running a callback ( )` (HTML §8.1.4.4) -/
def cleanUpCallback : Op M (State M) := fun _ σ s =>
  match s.returning with
  | [] => .stop (.stuck n%"clean up after running a callback" 0 n%"no callback is running")
  | c :: returning => .value Host.unused σ { s with returning, ledger := s.ledger.enter c }

/-! ## Errors nothing caught -/

/-- The String value of an own data property, and `none` when there is none. -/
def ownString (σ : M.Store) (o : Ref) (key : Utf16) : Option M.Str :=
  match M.prop σ o (.str (M.strLit key)) with
  | some (.data (.str s) _ _ _) => some s
  | _ => none

/-- The nearest String value of a data property along the prototype chain; no code runs. `fuel` bounds
the length of the chain. -/
def nearestString (σ : M.Store) (key : Utf16) : (fuel : Nat) → Ref → Option M.Str
  | 0, _ => none
  | fuel + 1, o => match ownString σ o key with
    | some s => some s
    | none => match M.field σ o n%"Prototype" with
      | .obj p => nearestString σ key fuel p
      | _ => none

/-- A thrown value for a report: its error class and its text. Reading them runs no code of the page. -/
def describeThrown (σ : M.Store) : Value M → String × String
  | .obj o => match M.field σ o n%"ErrorData" with
    | .absent => ("", "an object")
    | _ => (((nearestString σ u%"name" 100 o).map text).getD "Error",
        ((nearestString σ u%"message" 100 o).map text).getD "")
  | .undefined => ("", "undefined")
  | .null => ("", "null")
  | .bool b => ("", toString b)
  | .str s => ("", text s)
  | .sym _ => ("", "a symbol")
  | .num _ => ("", "a number")
  | .big _ => ("", "a bigint")
  | _ => ("", "")

/-- `report the exception ( value )`: “report the exception to the developer” (HTML, report an exception)
-/
def reportException (v : Value M) : Op M (State M) := fun step σ s =>
  let (name, message) := describeThrown σ v
  .value Host.unused σ { s with ledger := s.ledger.report step .exception name message }

/-- HostPromiseRejectionTracker ( _promise_, _operation_ ) (HTML §8.1.6.6.2) -/
def trackRejection (promise operation : Value M) : Op M (State M) :=
  match operation with
  | .str op => match M.strIs op (M.strLit u%"reject") with
    | true => act Host.unused fun s => { s with rejected := s.rejected ++ [promise] }
    | false => act Host.unused fun s =>
        { s with rejected := s.rejected.filter fun p => !Ecma.Machine.isSame p promise }
  | _ => badArgs n%"HostPromiseRejectionTracker"

/-- Report each promise that is still rejected without a handler. -/
def reportEach (step : Nat) (σ : M.Store) (l : Ledger) : List (Value M) → Ledger
  | [] => l
  | p :: ps =>
    let reason := match p with
      | .obj o => M.field σ o n%"PromiseResult"
      | _ => .absent
    let (name, message) := describeThrown σ reason
    reportEach step σ (l.report step .rejection name message) ps

/-- `report the rejected promises ( )`: “notify about rejected promises” (HTML §8.1.4.7), without its
events. -/
def reportRejections : Op M (State M) := fun step σ s =>
  .value Host.unused σ { s with rejected := [], ledger := reportEach step σ s.ledger s.rejected }

/-! ## The page -/

/-- `the next script ( )`: the source text of the page's next script, and ~nothing~ after the last. -/
def nextScript : Op M (State M) := fun _ σ s =>
  match s.scripts with
  | [] => .value nothing σ s
  | t :: scripts => .value (.str (M.strLit t)) σ { s with scripts }

/-! ## By name -/

/-- The operations without arguments. -/
def noArgs : List (Name × Op M (State M)) :=
  [(n%"next work", nextWork), (n%"has a microtask", hasMicrotask),
   (n%"dequeue a microtask", dequeueMicrotask), (n%"take the task", takeTheTask),
   (n%"the incumbent settings object", incumbentSettings),
   (n%"clean up after running a callback", cleanUpCallback),
   (n%"report the rejected promises", reportRejections), (n%"the next script", nextScript)]

/-- The operation with a name. -/
def named (alg : AlgId) : List (Name × Op M (State M)) → Option (Op M (State M))
  | [] => none
  | (n, f) :: fs => match Nat.beq alg n with
    | true => some f
    | false => named alg fs

/-- The environment's own operations. -/
def own (alg : AlgId) (args : List (Value M)) : Option (Op M (State M)) :=
  match args with
  | [] => named alg noArgs
  | [a] => named alg [(n%"enqueue the microtask", enqueueMicrotask a),
      (n%"prepare to run a callback", prepareCallback a), (n%"report the exception", reportException a)]
  | [.enum source, task] => named alg [(n%"append to the task queue", appendTask source task)]
  | [.str a, .math (.int (.ofNat n)), steps] => named alg [(n%"start a timer", startTimer a n steps)]
  | [.str a, .str b, steps] => named alg [(n%"start a request", startRequest (.fetch "" "fetch") a b steps)]
  | _ => none

/-- The hooks of ECMA-262 the page carries out itself. The others have their defaults, or steps in the
program. -/
def hooks : Hooks M (State M) where
  makeJobCallback := Jobs.makeJobCallback (·.ledger)
  callJobCallback := Jobs.callJobCallback (·.ledger) fun s ledger => { s with ledger }
  enqueuePromiseJob := enqueuePromiseJob
  promiseRejectionTracker := trackRejection

end Web
