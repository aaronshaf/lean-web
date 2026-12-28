**ID**: `014-host-choices-causes-effects` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: host · **Builds on**: spec 001, spec 011

# Host interface, choices, causes and effects

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The seam between JavaScript and the world. ECMA-262 leaves some operations to its host (`HostEnqueuePromiseJob`, `HostLoadImportedModule`, …); the web platform and Node are hosts. This spec defines that interface once for every environment, plus the three things every environment shares: **choices** (everything the program does not decide), **effects** (everything the program does to the world) and **causes** (why a piece of code is running). A property like "no request because of this click" (spec 041, 051) is stated in these terms.

## The shape in Lean

```lean
namespace Host

/-- Why code is running: the event or task at the root, and the chain of tasks, jobs and
    callbacks that led from it to the current one. -/
structure Cause where
  id     : CauseId
  origin : Origin                 -- .load, .userEvent ev, .timer id, .response req,
                                  -- .message port, .moduleEvaluation, .nodeIo op, …
  parents : List CauseId          -- every contributor (FR6)

/-- Something the run does to the world. -/
inductive Effect where
  | request (kind : RequestKind) (method : String) (url : String)  -- a request of Fetch with its
                                                                   -- destination and initiator type,
                                                                   -- WebSocket, Node's sockets,
                                                                   -- cssMaybe (spec 020 FR8)
  | connection (origin : String)                                   -- preconnect, dns-prefetch: it
                                                                   -- reaches the network without a
                                                                   -- request (spec 020 FR8)
  | navigation (url : String)
  | storageWrite (area : StorageArea) (key : String)
  | console (level : Level) (text : String)
  | write (stream : Stream) (bytes : ByteArray)                    -- stdout, stderr, files
  | fsChange (op : FsOp) (path : String)
  | processExit (code : Int)
  | other (name : String) (detail : String)
  | forcedLayout (api : String)                                    -- a read that brought style and
                                                                   -- layout up to date (spec 020 FR15)
  | layoutShift (score : Rat)                                      -- as Layout Instability scores it
                                                                   -- (spec 022 FR17)
  | draw (target : Nat) (op : String)                              -- canvas, WebGL, WebGPU, frames,
                                                                   -- playback (spec 023)
  | send (channel : Nat) (bytes : ByteArray)                       -- WebSocket, WebTransport, data
                                                                   -- channels (spec 024 FR5, FR6)
  | blocked (policy : String) (what : String)                      -- a policy stopped something
                                                                   -- (spec 029 FR3)

structure EffectEntry where
  effect : Effect
  cause  : CauseId
  step   : Nat

/-- Everything a run takes from outside. -/
inductive Choice where
  | nextTask    (queueIndex : Nat)            -- which runnable task goes next, within the rules
  | timerFires  (timerId : Nat)
  | goesOn      (id : Nat)                    -- steps that run in parallel go on, and queue their task
  | response    (requestId : Nat) (r : ResponseSpec)  -- status, headers, body, or a network error
  | userEvent   (ev : UserEvent)              -- click, input, key, focus …, from the harness's set
  | now         (ns : Nat)                    -- the clock, in whole nanoseconds; Date.now,
                                              -- performance.now and process.hrtime derive from it
  | random      (bits : UInt64)               -- Math.random, crypto.getRandomValues
  | collect     (objs : List ObjId)           -- garbage collection, for WeakRef and FinalizationRegistry
  | openPoint   (point : OpenPointId) (answer : Nat)  -- spec 012 FR8
  | interleave  (agent : Nat)                 -- multiple agents
  | io          (op : Nat) (result : IoResult) -- file and socket results in Node

/-- What an environment (web, Node, test262) fills in: its state and what the machine may ask it. -/
structure Environment (M : Model) where
  State  : Type
  hooks  : Hooks M State                     -- FR1: one typed field per host-defined operation,
                                             -- defaults as the standard states them
  own    : AlgId → List (Value M) → Option (Op M State)  -- the environment's own operations
  ledger : State → Ledger                    -- effects and causes (FR5, FR6)
  jobs   : State → List (Value M)            -- the pending jobs
  final  : M.Store → State → String          -- the final state's observation

def Environment.toOps (e : Environment M) : Ecma.HostOps M   -- FR10: what the machine sees (spec 011 FR12)

structure Host (M : Model) extends Environment M where
  valid : State → Prop                       -- true of every state a run reaches
  laws  : Laws toEnvironment valid           -- FR2: every operation keeps `valid`, and more
```

## Requirements

- **FR1 — The hooks.** `Host.Hooks` MUST provide every host-defined operation of the pinned ECMA-262, with the signature the spec gives it: `HostEnqueuePromiseJob`, `HostEnqueueGenericJob`, `HostEnqueueTimeoutJob`, `HostMakeJobCallback`, `HostCallJobCallback`, `HostPromiseRejectionTracker`, `HostLoadImportedModule`, `HostGetImportMetaProperties`, `HostFinalizeImportMeta`, `HostGetSupportedImportAttributes`, `HostEnsureCanCompileStrings`, `HostHasSourceTextAvailable`, `HostEnqueueFinalizationRegistryCleanupJob`, `HostGrowSharedArrayBuffer`, `HostResizeArrayBuffer`, `InitializeHostDefinedRealm`'s host steps, the agent and agent cluster operations, and the host-defined global object and `this` value.
- **FR2 — Host laws.** The requirements ECMA-262 places on hosts (for example: jobs enqueued by `HostEnqueuePromiseJob` run in FIFO order relative to each other; a job runs only when the execution context stack is empty; `HostLoadImportedModule` eventually calls `FinishLoadingImportedModule` exactly once per request with the same result for the same specifier and referrer) MUST be stated as `Host.Laws`, each quoting its sentence, and every environment MUST prove them (`theorem Web.hostLaws`, `theorem Node.hostLaws`, `theorem TestHost.hostLaws`).
- **FR3 — Choices.** Every point where a run's next step does not follow from the configuration MUST draw a `Choice` from the run's choice stream, through one function (`Host.choose`) that checks the choice is allowed in the current configuration (a timer can fire only if it is pending and its delay has passed on the chosen clock; a response must answer an open request; a user event must be in the harness's set; steps go on only while they wait). A `goesOn` choice names steps that a standard runs in parallel, by a number that the environment gave them when they started. Every "in parallel" of a transcribed standard that waits neither for a timer (`timerFires`) nor for an answer (`response`) goes on by this choice, and an environment that lets such steps run only between tasks MUST show that this loses no order of tasks that the standard allows. A run in which steps never go on is a run that a checker may explore; a property that something happens (spec 041) MUST NOT count it as fair. An invalid choice ends the run with `invalidChoice`; the checker only generates valid ones (spec 050 FR3).
- **FR4 — Causes.** Every task, job, timer, callback and event listener invocation MUST carry a `Cause`: a new one when the harness injects an event, a load or a response; otherwise the cause of the code that created it (a promise job takes the cause of the code that resolved the promise and the cause of the code that registered the reaction, both recorded; FR6). The current cause is part of the host state (FR10).
- **FR5 — Effects.** Every operation of an environment that acts on the world outside the program MUST append an `EffectEntry` with the current cause and step, and MUST do so in the environment's algorithm at the point its standard says the effect happens (for `fetch`, when the request is started per the Fetch standard; for `img.src`, when the image's update-the-image-data steps start a fetch). An environment MUST NOT have a way to reach the outside that does not log an effect (spec 052 relies on it).
- **FR6 — Cause chains for joins.** Where code runs because of two things (a promise reaction: who resolved it, who registered the reaction; a React effect: the render and the state update), the cause MUST record every contributor, and "caused by X" MUST mean "X is an ancestor through any contributor". `Host.causedBy (t : Causes) : CauseId → CauseId → Prop`, over the run's table of causes, is defined once, here, and the bit test the checker and the kernel run (`Causes.isCausedBy`) is proved to decide it.
- **FR7 — Replay.** A run MUST be replayable from its starting configuration and its choice stream alone (spec 001 FR2), and the runner MUST be able to print and read choice streams (`*.choices` files), which are the traces of spec 050.
- **FR8 — The observation type.** `Host.Observation` (spec 001 FR3) MUST be defined here: the effects log in order (console and standard output are effects), uncaught errors and unhandled rejections reported through `HostPromiseRejectionTracker`, the causes those mention with their ancestors, the final environment state through the environment's serializer, and how the run ended: `completed`, `exited code`, `outOfSteps`, `invalidChoice`, `unsupported what` (spec 004 FR17) or `stopped why`. Only `completed` and `exited` are ends of a program.
- **FR9 — The minimal test host.** `TestHost` MUST implement the hooks for test262: a global object with `print`, the `$262` API (`createRealm`, `evalScript`, `detachArrayBuffer`, `gc`, `global`, `IsHTMLDDA`, `agent` with `start`, `broadcast`, `getReport`, `sleep`, `monotonicNow`), FIFO job queue, and module loading from the test's directory.
- **FR10 — The host fills the machine's seam (spec 011 DEC-3).** Every `Host.Host M` MUST provide `toOps : Ecma.HostOps M` built from its hooks. The effects log, the causes, the current cause, and the task, job and timer queues MUST live in the host state, and `theorem Machine.host_only_through_op` MUST state that a machine step changes the host state only through `HostOps.op`.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `hooks_cover_spec` (every operation that ES2026 leaves open is a hook with the standard's number of parameters, or is listed with the reason why not) | unit |
| FR2 | `theorem Web.hostLaws`, `TODO theorem Node.hostLaws`, `theorem Host.Test.TestHost.hostLaws`; `TODO theorem Web.promise_jobs_of_html` (in a page HostEnqueuePromiseJob, HostMakeJobCallback and HostCallJobCallback are HTML's algorithms, about which `Web.hostLaws` says nothing) | proof |
| FR3 | `theorem Host.choose_valid`, `theorem Ecma.Machine.invalid_choice_ends_run`, `theorem Host.Test.AgentTest.every_step_names_its_agent`, `theorem Web.need_exact`; `orders_are_the_texts`, `orders_of_several_are_the_texts`, `orders_with_timers_are_the_texts`, `orders_with_a_user_are_the_texts` | proof, unit |
| FR4 | `cause_of_promise_job`, `cause_of_timer`, `cause_of_response`, `cause_of_listener`, `cause_of_event`, `cause_of_the_rest_of_an_event`, `cause_of_task`, `cause_of_rejections` | unit |
| FR5 | `theorem Host.Ledger.effect_has_cause`; `TODO xtask effects --audit` (every environment function that reaches outside logs an effect; spec 052 FR2) | unit, integration |
| FR6 | `theorem Host.causedBy_trans`, `theorem Host.Causes.causedBy_iff_isCausedBy`; `TODO cause_of_react_effect` (spec 053) | proof, unit |
| FR7 | `choices_file_roundtrip`, `choices_file_refuses`; `TODO xtask replay-determinism` | unit, integration |
| FR8 | `observation_serializer_roundtrip`, `reports_say_what_was_thrown`, `a_dom_exception_is_reported_by_its_slots` | unit |
| FR9 | `suite test262`; `theorem resolve_cases`, `theorem choices_of_the_test_host`, `theorem need_exact` | conformance, unit, proof |
| FR10 | `theorem Ecma.Machine.host_only_through_op` | proof |

## Decision log

### DEC-1 — Causes are part of the semantics

Engines do not track causes; the semantics does, because the properties users care about ("because of this click") are about causes, and recording them in the model costs nothing at runtime in a real engine. The alternative, comparing a run with the click and a run without it (a property over two runs), is harder to state, check and prove, and is kept for later as an extra property shape (spec 051 DEC-2). Accepted by vjeux, Dec 28 2026.

### DEC-2 — One choice type for every environment

A single `Choice` type keeps the checker, replay and trace printing environment-independent. Accepted by vjeux, Dec 28 2026.

### DEC-3 — Several parents, a clock in nanoseconds

A cause records every contributor as a list of parents (FR6 needs joins). The clock choice is a whole number of nanoseconds: a clock is never `NaN` or infinite, the host then needs no number model, and nanoseconds cover `process.hrtime` as well as `Date.now` and `performance.now`, which derive their values from it. Proposed by the check agent (microseconds); coordinator's decision with nanoseconds, Dec 28 2026.
