import Host.Jobs

/-!
# The state of a page

What the web environment keeps besides the store (spec 014 FR10, spec 020 FR5–FR7): the task queues, the
microtask queue, the timers, the requests that wait for an answer, the clock, and what the scenario still
allows. Every piece of work that waits remembers why it was set up.

The state is first-order data (spec 011 FR13), and everything here reduces in the kernel
(spec 011 FR14).
-/

namespace Web

open Ecma Host

/-- Work that waits for its turn: what to run when it comes, and the cause of the code that set it up. -/
structure Work (M : Model) where
  /-- the Record of a task, or an Abstract Closure -/
  item  : Value M
  cause : CauseId

/-- A task (HTML §8.1.7.1, “Definitions”) and its source. A microtask is one whose source is the
microtask task source. -/
structure Task (M : Model) extends Work M where
  source : Name
  /-- the Job Abstract Closure it runs, when HostEnqueuePromiseJob queued it -/
  job    : Option (Value M) := none

/-- An invocation of “run steps after a timeout” (HTML §8.7) that has not completed: its *completionSteps*
wait. -/
structure Timer (M : Model) extends Work M where
  /-- its *timerKey*, “a new unique internal value” -/
  key          : Nat
  /-- its *orderingIdentifier* -/
  ordering     : Utf16
  /-- its *startTime*, in nanoseconds of the clock -/
  start        : Nat
  milliseconds : Nat

/-- A request that waits for its response: a closure that takes the response. -/
structure OpenRequest (M : Model) extends Work M where
  id     : Nat
  method : Utf16
  url    : Utf16

/-- What the scenario's server answers to a request (spec 041 FR6): the check tries each response. -/
structure Route where
  method    : Utf16
  url       : Utf16
  responses : List ResponseSpec
deriving DecidableEq

/-- The state of a page. -/
structure State (M : Model) where
  ledger     : Ledger := .start
  /-- the tasks of all queues, in the order they were queued; a queue is the tasks of one source -/
  tasks      : List (Task M) := []
  microtasks : List (Task M) := []
  /-- in the order they were set -/
  timers     : List (Timer M) := []
  /-- in the order they were made -/
  requests   : List (OpenRequest M) := []
  /-- the clock, in nanoseconds -/
  clock      : Nat := 0
  /-- how many timers and requests were made: the number of the next one -/
  made       : Nat := 0
  /-- the source of the task queue this turn of the event loop takes its task from -/
  chosen     : Option Name := none
  /-- the causes to go back to when the running callbacks return, the innermost first -/
  returning  : List CauseId := []
  /-- the promises rejected without a handler since the last report -/
  rejected   : List (Value M) := []
  /-- the page's scripts that have not run yet -/
  scripts    : List Utf16 := []
  /-- the user events the scenario still allows, each with how many times -/
  events     : List (UserEvent × Nat) := []
  server     : List Route := []

namespace State

variable {M : Model}

/-- The task sources a window event loop has queues for, each with its own queue (HTML §8.1.7.1: “each
task source must be associated with a specific task queue”, and which queue goes next is the
implementation's choice). A choice names a queue by its place here. -/
def sources : List Name :=
  [n%"DOM manipulation task source", n%"user interaction task source", n%"networking task source",
   n%"timer task source"]

/-- Whether a source has a task to run. -/
def hasTask (source : Name) : List (Task M) → Bool
  | [] => false
  | t :: ts => match Nat.beq t.source source with
    | true => true
    | false => hasTask source ts

/-- The queues with a task to run, by their places in `sources`. -/
def runnable (tasks : List (Task M)) : List Name → (index : Nat) → List Choice
  | [], _ => []
  | source :: rest, i => match hasTask source tasks with
    | true => .nextTask i :: runnable tasks rest (i + 1)
    | false => runnable tasks rest (i + 1)

/-- When a timer's time comes, in nanoseconds: *startTime* plus *milliseconds*. -/
def Timer.due (t : Timer M) : Nat := t.start + t.milliseconds * 1000000

/-- Whether an older timer goes first: “Wait until any invocations of this algorithm that had the same
global and orderingIdentifier, that started before this one, and whose milliseconds is less than or equal
to this one's, have completed.” (HTML §8.7) -/
def waitsFor (t : Timer M) : List (Timer M) → Bool
  | [] => false
  | o :: older => match decide (o.ordering = t.ordering) && Nat.ble o.milliseconds t.milliseconds with
    | true => true
    | false => waitsFor t older

/-- The timers that may fire now. `older` are the ones set before those that are left. -/
def firing (clock : Nat) : (older : List (Timer M)) → List (Timer M) → List Choice
  | _, [] => []
  | older, t :: ts => match Nat.ble (Timer.due t) clock && !waitsFor t older with
    | true => .timerFires t.key :: firing clock (t :: older) ts
    | false => firing clock (t :: older) ts

/-- The responses the scenario's server has for a request; none when no route is for it. -/
def answers (method url : Utf16) : List Route → List ResponseSpec
  | [] => []
  | r :: rs => match decide (r.method = method) && decide (r.url = url) with
    | true => r.responses
    | false => answers method url rs

/-- The responses that may arrive now. -/
def arriving (server : List Route) : List (OpenRequest M) → List Choice
  | [] => []
  | r :: rs => (answers r.method r.url server).map (.response r.id) ++ arriving server rs

/-- The user events that may happen now. -/
def happening : List (UserEvent × Nat) → List Choice
  | [] => []
  | (ev, n) :: evs => match n with
    | 0 => happening evs
    | _ + 1 => .userEvent ev :: happening evs

/-- The first time after the clock at which a waiting timer comes due. -/
def nextDue (clock : Nat) : List (Timer M) → Option Nat
  | [] => none
  | t :: ts => match Nat.ble (Timer.due t) clock, nextDue clock ts with
    | true, next => next
    | false, none => some (Timer.due t)
    | false, some n => some (match Nat.ble (Timer.due t) n with | true => Timer.due t | false => n)

/-- The times the clock may move to: it goes from one timer's time to the next. It may move on while a
timer that is due has not fired: “Optionally, wait a further implementation-defined length of time.”
(HTML §8.7, run steps after a timeout, step 4.3) -/
def ticking (clock : Nat) (timers : List (Timer M)) : List Choice :=
  match nextDue clock timers with
  | none => []
  | some n => [.now n]

/-- What may happen when the event loop looks for work (spec 020 FR5, spec 014 FR3): a queue with a task
goes next, a timer fires, a response arrives, the user does something, or the clock moves. When nothing
may happen, the page is idle and the run is over. -/
def offers (s : State M) : List Choice :=
  runnable s.tasks sources 0 ++ firing s.clock [] s.timers ++ arriving s.server s.requests ++
    happening s.events ++ ticking s.clock s.timers

/-- Every cause that waiting work remembers is in the ledger. -/
structure Valid (s : State M) : Prop where
  ledger     : s.ledger.WF
  tasks      : ∀ t ∈ s.tasks, t.cause < s.ledger.causes.next
  microtasks : ∀ t ∈ s.microtasks, t.cause < s.ledger.causes.next
  timers     : ∀ t ∈ s.timers, t.cause < s.ledger.causes.next
  requests   : ∀ r ∈ s.requests, r.cause < s.ledger.causes.next
  returning  : ∀ c ∈ s.returning, c < s.ledger.causes.next

end State
end Web
