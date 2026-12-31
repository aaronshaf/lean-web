import Ecma.HostOps
import Ecma.Refs
import Host.Ledger

/-!
# The host interface

What an environment gives the machine (spec 014 FR1, FR2, FR10). ECMA-262 leaves some operations to
its host; `Hooks` has one field for each of them. An environment also has operations of its own,
which its algorithms call: the choice points, the effect points and the queues. All of them are
atomic (spec 011 FR12): anything with several steps is an algorithm of the program.

`Host.toOps` turns an environment into the machine's seam, `Ecma.HostOps`.
-/

namespace Host

open Ecma

/-- One atomic operation of an environment, once it has its arguments: from the step number, the
store and the environment's state to an answer. -/
abbrev Op (M : Model) (State : Type) :=
  (step : Nat) → M.Store → State → HostAnswer M State Choice

namespace Op
variable {M : Model} {State : Type}

/-- Return a value and change nothing. -/
def pure (v : Value M) : Op M State := fun _ σ s => .value v σ s

/-- The environment does not implement this operation yet (spec 004 FR17). -/
def unsupported (what : Name) : Op M State := fun _ _ _ => .stop (.unsupported what)

/-- What the model answers to an operation that a text leaves to implementations, and not to the environment: it knows nothing of the
environment's state, and does not change it. Where the answer is an algorithm, the operation goes on as that one. -/
def ofImplementation (alg : AlgId) (args : List (Value M)) : Op M State := fun _ σ s =>
  match M.implementation alg args σ with
  | some (.ok (.alg same, σ)) => .call same args σ s
  | some (.ok (v, σ)) => .value v σ s
  | some (.error what) => .stop (.unsupported what)
  | none => .stop (.unsupported alg)

/-- A new List with these elements. -/
def list (vs : List (Value M)) : Op M State := fun _ σ s =>
  let (r, σ) := M.alloc σ n%"List" []
  .value (.list r) (M.setElems σ r vs) s

end Op

/-! ## The clock and random numbers

`#currentTime`, `#currentTimeInNanoseconds` and `#random` are operations of every program (`Ecma.Lower.Prose`): `Date`, `Temporal.Now` and
`Math.random` ask them. No profile fixes what they answer (spec 012 FR8), so each is a choice of the run. An environment lists them among its own. -/

/-- The last time value, in milliseconds (§21.4.1.1). -/
def lastTime : Nat := 8640000000000000

/-- Is this choice a time that the clock can show? -/
def isTime : Choice → Bool
  | .now ns => Nat.ble (Nat.div ns 1000000) lastTime
  | _ => false

/-- An operation whose value is a choice, and that changes nothing. -/
def drawn {M : Model} {State : Type} (allowed : Choice → Bool) (value : Choice → Value M) : Op M State := fun _ σ s =>
  .choose (choose allowed fun ch => (value ch, σ, s))

theorem drawn_leads {M : Model} {State : Type} {allowed : Choice → Bool} {value : Choice → Value M} {step : Nat}
    {σ σ' : M.Store} {s s' : State} {answer} {ch : Choice} {v : Value M} (h : drawn allowed value step σ s = .choose answer)
    (ha : answer ch = some (v, σ', s')) : s' = s ∧ allowed ch = true := by
  simp only [drawn, HostAnswer.choose.injEq] at h
  subst h
  rw [choose_valid] at ha
  obtain ⟨hc, ha⟩ := ha
  cases ha
  exact ⟨rfl, hc⟩

/-- `#currentTime ( )`: “the time value (UTC) identifying the current time” (§21.4.2.1). A clock before 1970 is not a choice. -/
def currentTime {M : Model} {State : Type} : Op M State :=
  drawn isTime fun ch => .num (M.numOf (.int (match ch with
    | .now ns => Nat.div ns 1000000
    | _ => 0)))

/-- `#currentTimeInNanoseconds ( )`: the current time as nanoseconds since the epoch, for HostSystemUTCEpochNanoseconds of Temporal
(`sec-hostsystemutcepochnanoseconds`). The same clock, and more of what it shows. -/
def currentTimeInNanoseconds {M : Model} {State : Type} : Op M State :=
  drawn isTime fun ch => .math (.int (.ofNat (match ch with
    | .now ns => ns
    | _ => 0)))

/-- Is this choice a random number? -/
def isRandom : Choice → Bool
  | .random _ => true
  | _ => false

/-- `#random ( )`: “a Number value with positive sign, greater than or equal to *+0*𝔽 but strictly less than *1*𝔽” (§21.3.2.28),
a multiple of 2^-53. -/
def random {M : Model} {State : Type} : Op M State :=
  drawn isRandom fun ch => .num (M.numOf (.ofRat (mkRat (match ch with
    | .random bits => Nat.div bits.toNat 2048
    | _ => 0) 9007199254740992)))

/-! ## Garbage collection (spec 013 FR5)

`#collectGarbage` (`Ecma.Lower.Prose`) asks an environment two things: what it refers to itself, and which of the objects and symbols
are taken that nothing refers to. The second is a choice of the run. -/

/-- `#hostReferences ( _isRequested_ )` of an environment that collects garbage only when a program asks it to; `values` are all
values that its state has of the agent that runs. -/
def hostReferences {M : Model} {State : Type} (values : State → List (Value M)) (isRequested : Value M) : Op M State :=
  fun step σ s => match isRequested with
    | .bool true => Op.list (values s) step σ s
    | .bool false => .value (.enum n%"empty") σ s
    | _ => .stop (.stuck n%"#hostReferences" 0 n%"argument types")

/-- `#registersForCleanup ( )` of an environment that collects garbage only when a program asks it to: it needs no note of it. -/
def registersForCleanup {M : Model} {State : Type} : Op M State := .pure (.enum n%"unused")

/-- Is an address in a list? -/
def isAmong (r : Ref) : List Ref → Bool
  | [] => false
  | s :: rs => Nat.beq r s || isAmong r rs

/-- Is this choice some of these objects and symbols? Each is named by its address. -/
def isCollection (garbage : List Ref) : Choice → Bool
  | .collect objs => objs.all fun r => isAmong r garbage
  | _ => false

/-- Those of some values that a choice names. -/
def collected {M : Model} (vs : List (Value M)) : Choice → List (Value M)
  | .collect objs => vs.filter fun v => v.refs.any fun r => isAmong r objs
  | _ => []

/-- The objects and symbols in a List, by their addresses. -/
def addressesIn {M : Model} (σ : M.Store) : Value M → List Ref
  | .list r => Val.refsOfList (M.elems σ r)
  | _ => []

/-- `#garbageToTake ( _garbage_ )`: a List of those that a choice names. -/
def garbageToTake {M : Model} {State : Type} (garbage : Value M) : Op M State := fun _ σ s =>
  match garbage with
  | .list r => .choose (choose (isCollection (addressesIn σ garbage)) fun ch => match M.alloc σ n%"List" [] with
    | (l, σ) => (.list l, M.setElems σ l (collected (M.elems σ r) ch), s))
  | _ => .stop (.stuck n%"#garbageToTake" 0 n%"argument types")

/-- `~unused~` (§6.2.1): what an operation returns that has no result. -/
def unused {M : Model} : Value M := .enum n%"unused"

/-! ## The hooks -/

/-- The host-defined operations of ECMA-262 (spec 014 FR1), one field each, with the parameters the
edition gives them. A field's default is the default implementation where the standard states one,
and otherwise a stop that says what is missing. A hook that a program gives steps by linking (as
HTML does for several) never reaches its field. -/
structure Hooks (M : Model) (State : Type) where
  /-- HostEnsureCanAddPrivateElement ( _O_ ) (§7.3.29). “The default implementation of
  HostEnsureCanAddPrivateElement is to return NormalCompletion(~unused~).” -/
  ensureCanAddPrivateElement : (O : Value M) → Op M State := fun _ => .pure (.normal unused)
  /-- HostMakeJobCallback ( _callback_ ) (§9.5.2). The default leaves [[HostDefined]] ~empty~;
  `Host.Jobs` has the version that keeps causes. -/
  makeJobCallback : (callback : Value M) → Op M State := fun callback _ σ s =>
    let (r, σ) := M.alloc σ n%"JobCallback Record"
      [(n%"Callback", callback), (n%"HostDefined", .enum n%"empty")]
    .value (.record r) σ s
  /-- HostCallJobCallback ( _jobCallback_, _V_, _argumentsList_ ) (§9.5.3). “Return ?
  Call(_jobCallback_.[[Callback]], _V_, _argumentsList_).” -/
  callJobCallback : (jobCallback V argumentsList : Value M) → Op M State :=
    fun jobCallback V argumentsList _ σ s => match jobCallback with
      | .record r => .call n%"Call" [M.field σ r n%"Callback", V, argumentsList] σ s
      | _ => .stop (.stuck n%"HostCallJobCallback" 0 n%"not a JobCallback Record")
  /-- HostEnqueueGenericJob ( _job_, _realm_ ) (§9.5.4) -/
  enqueueGenericJob : (job realm : Value M) → Op M State :=
    fun _ _ => .unsupported n%"HostEnqueueGenericJob"
  /-- HostEnqueuePromiseJob ( _job_, _realm_ ) (§9.5.5) -/
  enqueuePromiseJob : (job realm : Value M) → Op M State :=
    fun _ _ => .unsupported n%"HostEnqueuePromiseJob"
  /-- HostEnqueueTimeoutJob ( _timeoutJob_, _realm_, _milliseconds_ ) (§9.5.6) -/
  enqueueTimeoutJob : (timeoutJob realm milliseconds : Value M) → Op M State :=
    fun _ _ _ => .unsupported n%"HostEnqueueTimeoutJob"
  /-- HostEnqueueFinalizationRegistryCleanupJob ( _finalizationRegistry_ ) (§9.9.4.1) -/
  enqueueFinalizationRegistryCleanupJob : (finalizationRegistry : Value M) → Op M State :=
    fun _ => .unsupported n%"HostEnqueueFinalizationRegistryCleanupJob"
  /-- HostGetImportMetaProperties ( _moduleRecord_ ) (§13.3.12.1.1). “The default implementation of
  HostGetImportMetaProperties is to return a new empty List.” -/
  getImportMetaProperties : (moduleRecord : Value M) → Op M State := fun _ => .list []
  /-- HostFinalizeImportMeta ( _importMeta_, _moduleRecord_ ) (§13.3.12.1.2). “The default
  implementation of HostFinalizeImportMeta is to return ~unused~.” -/
  finalizeImportMeta : (importMeta moduleRecord : Value M) → Op M State := fun _ _ => .pure unused
  /-- HostLoadImportedModule ( _referrer_, _moduleRequest_, _hostDefined_, _payload_ ) (§16.2.1.10) -/
  loadImportedModule : (referrer moduleRequest hostDefined payload : Value M) → Op M State :=
    fun _ _ _ _ => .unsupported n%"HostLoadImportedModule"
  /-- HostGetSupportedImportAttributes ( ) (§16.2.1.12.1). “The default implementation of
  HostGetSupportedImportAttributes is to return a new empty List.” -/
  getSupportedImportAttributes : Op M State := .list []
  /-- HostEnsureCanCompileStrings ( _calleeRealm_, _parameterStrings_, _bodyString_, _direct_ )
  (§19.2.1.2). “The default implementation of HostEnsureCanCompileStrings is to return
  NormalCompletion(~unused~).” -/
  ensureCanCompileStrings : (calleeRealm parameterStrings bodyString direct : Value M) → Op M State :=
    fun _ _ _ _ => .pure (.normal unused)
  /-- The same operation in the draft after ES2026, with the whole text that is compiled, how that is done, and the values that it was made of:
  HostEnsureCanCompileStrings ( _calleeRealm_, _paramStrings_, _bodyString_, _codeString_, _compilationType_, _paramArgs_, _bodyArg_ ). Its
  default steps: “Return ~unused~.” -/
  ensureCanCompile : (calleeRealm paramStrings bodyString codeString compilationType paramArgs bodyArg : Value M) → Op M State :=
    fun _ _ _ _ _ _ _ => .pure (.normal unused)
  /-- HostGetCodeForEval ( _arg_ ) (§19.2.1.3 of the draft after ES2026). “The default implementation of HostGetCodeForEval is
  to return ~no-code~.” -/
  getCodeForEval : (arg : Value M) → Op M State := fun _ => .pure (.enum n%"no-code")
  /-- HostHasSourceTextAvailable ( _func_ ) (§20.2.5). “The default implementation of
  HostHasSourceTextAvailable is to return *true*.” -/
  hasSourceTextAvailable : (func : Value M) → Op M State := fun _ => .pure (.bool true)
  /-- HostResizeArrayBuffer ( _buffer_, _newByteLength_ ) (§25.1.3.8). “The default implementation of
  HostResizeArrayBuffer is to return NormalCompletion(~unhandled~).” -/
  resizeArrayBuffer : (buffer newByteLength : Value M) → Op M State :=
    fun _ _ => .pure (.normal (.enum n%"unhandled"))
  /-- HostGrowSharedArrayBuffer ( _buffer_, _newByteLength_ ) (§25.2.2.4). “The default implementation
  of HostGrowSharedArrayBuffer is to return NormalCompletion(~unhandled~).” -/
  growSharedArrayBuffer : (buffer newByteLength : Value M) → Op M State :=
    fun _ _ => .pure (.normal (.enum n%"unhandled"))
  /-- HostPromiseRejectionTracker ( _promise_, _operation_ ) (§27.2.1.9). “The default implementation
  of HostPromiseRejectionTracker is to return ~unused~.” -/
  promiseRejectionTracker : (promise operation : Value M) → Op M State := fun _ _ => .pure unused

namespace Hooks
variable {M : Model} {State : Type}

/-- The operations `run` knows, by name. -/
def names : List Name :=
  [n%"HostEnsureCanAddPrivateElement", n%"HostMakeJobCallback", n%"HostCallJobCallback",
   n%"HostEnqueueGenericJob", n%"HostEnqueuePromiseJob", n%"HostEnqueueTimeoutJob",
   n%"HostEnqueueFinalizationRegistryCleanupJob", n%"HostGetImportMetaProperties",
   n%"HostFinalizeImportMeta", n%"HostLoadImportedModule", n%"HostGetSupportedImportAttributes",
   n%"HostEnsureCanCompileStrings", n%"HostGetCodeForEval", n%"HostHasSourceTextAvailable", n%"HostResizeArrayBuffer",
   n%"HostGrowSharedArrayBuffer", n%"HostPromiseRejectionTracker"]

/-- The hook of a host-defined operation of ECMA-262, applied to its arguments; `none` when the name
or the number of arguments is not one of the standard's. -/
def run (h : Hooks M State) (alg : AlgId) (args : List (Value M)) : Option (Op M State) :=
  match args with
  | [] =>
    match Nat.beq alg n%"HostGetSupportedImportAttributes" with
    | true => some h.getSupportedImportAttributes
    | false => none
  | [a] => one a [(n%"HostMakeJobCallback", h.makeJobCallback),
      (n%"HostEnsureCanAddPrivateElement", h.ensureCanAddPrivateElement),
      (n%"HostEnqueueFinalizationRegistryCleanupJob", h.enqueueFinalizationRegistryCleanupJob),
      (n%"HostGetImportMetaProperties", h.getImportMetaProperties),
      (n%"HostHasSourceTextAvailable", h.hasSourceTextAvailable), (n%"HostGetCodeForEval", h.getCodeForEval)]
  | [a, b] => two a b [(n%"HostEnqueuePromiseJob", h.enqueuePromiseJob),
      (n%"HostPromiseRejectionTracker", h.promiseRejectionTracker),
      (n%"HostEnqueueGenericJob", h.enqueueGenericJob),
      (n%"HostFinalizeImportMeta", h.finalizeImportMeta),
      (n%"HostResizeArrayBuffer", h.resizeArrayBuffer),
      (n%"HostGrowSharedArrayBuffer", h.growSharedArrayBuffer)]
  | [a, b, c] => three a b c [(n%"HostCallJobCallback", h.callJobCallback),
      (n%"HostEnqueueTimeoutJob", h.enqueueTimeoutJob)]
  | [a, b, c, d] => four a b c d [(n%"HostLoadImportedModule", h.loadImportedModule),
      (n%"HostEnsureCanCompileStrings", h.ensureCanCompileStrings)]
  | [a, b, c, d, e, f, g] =>
    match Nat.beq alg n%"HostEnsureCanCompileStrings" with
    | true => some (h.ensureCanCompile a b c d e f g)
    | false => none
  | _ => none
where
  one (a : Value M) : List (Name × (Value M → Op M State)) → Option (Op M State)
    | [] => none
    | (n, f) :: fs => match Nat.beq alg n with
      | true => some (f a)
      | false => one a fs
  two (a b : Value M) : List (Name × (Value M → Value M → Op M State)) → Option (Op M State)
    | [] => none
    | (n, f) :: fs => match Nat.beq alg n with
      | true => some (f a b)
      | false => two a b fs
  three (a b c : Value M) :
      List (Name × (Value M → Value M → Value M → Op M State)) → Option (Op M State)
    | [] => none
    | (n, f) :: fs => match Nat.beq alg n with
      | true => some (f a b c)
      | false => three a b c fs
  four (a b c d : Value M) :
      List (Name × (Value M → Value M → Value M → Value M → Op M State)) → Option (Op M State)
    | [] => none
    | (n, f) :: fs => match Nat.beq alg n with
      | true => some (f a b c d)
      | false => four a b c d fs

/-- What holds of every hook, whatever its arguments, holds of what `run` finds. -/
theorem run_induction {motive : Op M State → Prop} (h : Hooks M State)
    (ensureCanAddPrivateElement : ∀ a, motive (h.ensureCanAddPrivateElement a))
    (makeJobCallback : ∀ a, motive (h.makeJobCallback a))
    (callJobCallback : ∀ a b c, motive (h.callJobCallback a b c))
    (enqueueGenericJob : ∀ a b, motive (h.enqueueGenericJob a b))
    (enqueuePromiseJob : ∀ a b, motive (h.enqueuePromiseJob a b))
    (enqueueTimeoutJob : ∀ a b c, motive (h.enqueueTimeoutJob a b c))
    (enqueueFinalizationRegistryCleanupJob :
      ∀ a, motive (h.enqueueFinalizationRegistryCleanupJob a))
    (getImportMetaProperties : ∀ a, motive (h.getImportMetaProperties a))
    (finalizeImportMeta : ∀ a b, motive (h.finalizeImportMeta a b))
    (loadImportedModule : ∀ a b c d, motive (h.loadImportedModule a b c d))
    (getSupportedImportAttributes : motive h.getSupportedImportAttributes)
    (ensureCanCompileStrings : ∀ a b c d, motive (h.ensureCanCompileStrings a b c d))
    (ensureCanCompile : ∀ a b c d e f g, motive (h.ensureCanCompile a b c d e f g))
    (getCodeForEval : ∀ a, motive (h.getCodeForEval a))
    (hasSourceTextAvailable : ∀ a, motive (h.hasSourceTextAvailable a))
    (resizeArrayBuffer : ∀ a b, motive (h.resizeArrayBuffer a b))
    (growSharedArrayBuffer : ∀ a b, motive (h.growSharedArrayBuffer a b))
    (promiseRejectionTracker : ∀ a b, motive (h.promiseRejectionTracker a b))
    {alg : AlgId} {args : List (Value M)} {f : Op M State} (hf : h.run alg args = some f) : motive f := by
  match args with
  | [] =>
    simp only [run] at hf
    split at hf
    · cases hf; exact getSupportedImportAttributes
    · cases hf
  | [a] =>
    simp only [run, run.one] at hf
    repeat' split at hf
    all_goals cases hf
    all_goals first
      | exact makeJobCallback a | exact ensureCanAddPrivateElement a
      | exact enqueueFinalizationRegistryCleanupJob a | exact getImportMetaProperties a
      | exact hasSourceTextAvailable a | exact getCodeForEval a
  | [a, b] =>
    simp only [run, run.two] at hf
    repeat' split at hf
    all_goals cases hf
    all_goals first
      | exact enqueuePromiseJob a b | exact promiseRejectionTracker a b | exact enqueueGenericJob a b
      | exact finalizeImportMeta a b | exact resizeArrayBuffer a b | exact growSharedArrayBuffer a b
  | [a, b, c] =>
    simp only [run, run.three] at hf
    repeat' split at hf
    all_goals cases hf
    all_goals first
      | exact callJobCallback a b c | exact enqueueTimeoutJob a b c
  | [a, b, c, d] =>
    simp only [run, run.four] at hf
    repeat' split at hf
    all_goals cases hf
    all_goals first
      | exact loadImportedModule a b c d | exact ensureCanCompileStrings a b c d
  | [a, b, c, d, e, f, g] =>
    simp only [run] at hf
    split at hf
    · cases hf; exact ensureCanCompile a b c d e f g
    · cases hf
  | [_, _, _, _, _] | [_, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [run] at hf

end Hooks

/-! ## Environments and their laws -/

/-- An environment before its laws are proved. -/
structure Environment (M : Model) where
  /-- The environment's state: first-order data (spec 011 FR13). -/
  State  : Type
  hooks  : Hooks M State
  /-- The environment's own operations, which its algorithms call by name: the choice points, the
  effect points and the queues. `none` when the environment has no operation of that name. -/
  own    : AlgId → List (Value M) → Option (Op M State)
  /-- The causes, the effects log and the uncaught errors in the state (spec 014 FR10). -/
  ledger : State → Ledger
  /-- The promise jobs that have not run yet, the next one first: the Job Abstract Closures given to
  HostEnqueuePromiseJob. -/
  jobs   : State → List (Value M)
  /-- The final environment as text: the DOM or the file system (spec 001 FR3). -/
  final  : M.Store → State → String

namespace Environment
variable {M : Model}

/-- What the environment does for a host-defined operation: the hook of ECMA-262, one of its own, or what the implementation of a
text beside ECMA-262 answers. Anything else stops the run and says what is missing (spec 004 FR17). -/
def op (e : Environment M) (alg : AlgId) (args : List (Value M)) : Op M e.State :=
  match e.hooks.run alg args with
  | some f => f
  | none => match e.own alg args with
    | some f => f
    | none => .ofImplementation alg args

/-- The machine's view of an environment (spec 014 FR10, spec 011 FR12). -/
def toOps (e : Environment M) : HostOps M where
  State := e.State
  Choice := Choice
  op := e.op

end Environment

/-- `s'` is a host state an answer leads to: the answer's state, or the state after an allowed
choice. -/
def Leads {M : Model} {State Ch : Type} (s' : State) : HostAnswer M State Ch → Prop
  | .value _ _ s => s' = s
  | .call _ _ _ s => s' = s
  | .choose answer => ∃ ch v σ, answer ch = some (v, σ, s')
  | .stop _ => False

/-- What ECMA-262 requires of hosts (spec 014 FR2), as far as one operation can show it, and what
spec 014 requires of the ledger. Each law of ECMA-262 quotes its sentence. `valid` is what is true of
every state a run reaches (every cause a queue remembers exists, for example); the operations keep it.

A stop is not an answer, so an operation that is not implemented breaks no law. That a job runs only on
an empty execution context stack is about the algorithm that takes jobs from the queue, not about one
operation; it is stated with each environment's main loop: `Host.Test.job_starts` and `job_ends` for the test host. -/
structure Laws {M : Model} (e : Environment M) (valid : e.State → Prop) : Prop where
  valid_keeps : ∀ alg args step σ s s', valid s → Leads s' (e.op alg args step σ s) → valid s'
  /-- HostEnqueuePromiseJob: “It schedules _job_ to be performed at some future time.” (§9.5.5) -/
  enqueue_schedules : ∀ job realm step σ s s',
    Leads s' (e.op n%"HostEnqueuePromiseJob" [job, realm] step σ s) → e.jobs s' = e.jobs s ++ [job]
  /-- “Jobs must run in the same order as the HostEnqueuePromiseJob invocations that scheduled them.”
  (§9.5.5): whatever operation runs, jobs join the queue at its end and leave it at its front. -/
  jobs_are_fifo : ∀ alg args step σ s s', Leads s' (e.op alg args step σ s) →
    e.jobs s' = e.jobs s ∨ (∃ job, e.jobs s' = e.jobs s ++ [job]) ∨
      ∃ job, e.jobs s = job :: e.jobs s'
  /-- “It must return a JobCallback Record whose [[Callback]] field is _callback_.” (§9.5.2) -/
  makeJobCallback_returns : ∀ callback step σ s v σ' s',
    e.op n%"HostMakeJobCallback" [callback] step σ s = .value v σ' s' →
      ∃ r, v = .record r ∧ M.field σ' r n%"Callback" = callback
  /-- “It must perform and return the result of Call(_jobCallback_.[[Callback]], _V_,
  _argumentsList_).” (§9.5.3) -/
  callJobCallback_calls : ∀ r V args step σ s s',
    Leads s' (e.op n%"HostCallJobCallback" [.record r, V, args] step σ s) →
      ∃ σ', e.op n%"HostCallJobCallback" [.record r, V, args] step σ s =
        .call n%"Call" [M.field σ r n%"Callback", V, args] σ' s'
  /-- “It must return a List of Strings, each indicating a supported attribute. Each time this
  operation is called, it must return the same List with the same contents in the same order.”
  (§16.2.1.12.1) -/
  supportedAttributes_fixed : ∃ attributes : List (Value M), (∀ a ∈ attributes, ∃ s, a = .str s) ∧
    ∀ step σ s v σ' s', e.op n%"HostGetSupportedImportAttributes" [] step σ s = .value v σ' s' →
      ∃ r, v = .list r ∧ M.elems σ' r = attributes
  /-- “It must be deterministic with respect to its parameters. Each time it is called with a specific
  _func_ as its argument, it must return the same result.” (§20.2.5) -/
  hasSourceText_fixed : ∀ func step σ s v σ' s' step₂ σ₂ s₂ v₂ σ₂' s₂',
    e.op n%"HostHasSourceTextAvailable" [func] step σ s = .value v σ' s' →
      e.op n%"HostHasSourceTextAvailable" [func] step₂ σ₂ s₂ = .value v₂ σ₂' s₂' → v = v₂
  /-- Every cause the ledger mentions exists (spec 014 FR5). -/
  ledger_wf : ∀ s, valid s → (e.ledger s).WF
  /-- The effects log, the causes and the uncaught errors only grow (spec 014 FR10). -/
  ledger_grows : ∀ alg args step σ s s', Leads s' (e.op alg args step σ s) →
    (e.ledger s).Grows (e.ledger s')
  /-- A user event is a new cause without parents, and the code that handles it runs because of it
  (spec 014 FR4: “a new one when the harness injects an event”). -/
  event_is_a_cause : ∀ alg args step σ s answer, e.op alg args step σ s = .choose answer →
    ∀ ev v σ' s', answer (.userEvent ev) = some (v, σ', s') →
      e.ledger s' = (e.ledger s).begin (.userEvent ev) []

/-- An environment that keeps ECMA-262's requirements (spec 014). -/
structure Host (M : Model) extends Environment M where
  valid : State → Prop
  laws  : Laws toEnvironment valid

end Host
