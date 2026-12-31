import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model
import EcmaEngine.Profile
import EcmaParse.Es2026.AnnexB.Parser
import Host.Test.Program
import Host.Test.State
import Web.Gen.Latest
import Web.Idl.Bindings
import Web.Indexes

/-!
# A realm with the interfaces of the web, and nothing else of a page

Scripts run here in a realm whose global object is of an interface that the IDL declares, `Window` or `DedicatedWorkerGlobalScope`, or of one of our own that has the global name of no other, as a shell has it.
There is no document, no event loop and no network: what the interfaces are, and what the members do that need none of these. The programs are in `InterfacesMain.lean`, and `tests/idl/README.md` says what is
compared with browsers.

It is no host of the web: that is HTML's, whose algorithms make a realm for a document or a worker (`spec-data/html/`). Those are not all written yet, and then this shell is theirs too.
-/

namespace Run.Interfaces

open Ecma Ecma.Notation
open Ecma.Machine (activate createAgent)
open Host.Test (var undef unused running realm operation)

abbrev M : Model := EcmaEngine.model .v8

/-! ## The shell's algorithms -/

/-- "If the host requires use of an exotic object to serve as _realm_'s global object" (ECMA-262 §9.3.1, step 10): it does, for a global object is a platform object. -/
def requiresGlobalObject : Alg := operation n%"HostRequiresGlobalObject" [n%"realm"] [.return_ 1 (.lit (.bool true))]

/-- "that the `this` binding in _realm_'s global scope return an object other than the global object": here it is the object itself, since there is no browsing context whose proxy it could be. -/
def requiresGlobalThis : Alg := operation n%"HostRequiresGlobalThis" [n%"realm"] [.return_ 1 (.lit (.bool false))]

/-- What there is of an environment settings object: whether scripts can see what [`SecureContext`] and [`CrossOriginIsolated`] ask for, a secure context without isolation, as a page of `localhost` is. -/
def newSettings : Expr := .record n%"Record" [n%"cross-origin isolated capability", n%"realm"] [.lit (.algorithm n%"Idl.IsNotIsolated"), var n%"realm"]

def isNotIsolated : Alg := operation n%"Idl.IsNotIsolated" [] [.return_ 1 (.lit (.bool false))]

/-- “`Window`'s global object is a new `Window` object” (HTML §7.5.1): the global object of a realm is a platform object of the interface that the shell was asked for, made when the realm has nothing but
its intrinsics. The steps for that ask which interfaces are exposed in the realm, and that asks for its global object, so an object of the interface that has no property yet is it until then. -/
def createGlobalObject : Alg := operation n%"HostCreateGlobalObject" [n%"realm"] [
  .set 1 (.field (var n%"realm") n%"HostDefined") newSettings,
  .let_ 2 n%"interface" (.call n%"TheInterface" [.call n%"Idl.TheGlobal" []]),
  .let_ 3 n%"before" (.call n%"MakeBasicObject" [.list [.lit (.field n%"Prototype"), .lit (.field n%"Extensible"), .lit (.field n%"PrimaryInterface"), .lit (.field n%"Realm")]]),
  .set 4 (.field (var n%"before") n%"PrimaryInterface") (var n%"interface"),
  .set 5 (.field (var n%"realm") n%"GlobalObject") (var n%"before"),
  .return_ 6 (.call n%"NewObjectImplementing" [var n%"interface", var n%"realm"])]

/-- `newRealm()`: a new realm of the same kind, and its global object, as a page has that of a frame. -/
def newRealmFunction : Alg := Host.Test.function n%"Idl.newRealm" [] [
  .let_ 1 n%"caller" running,
  .act 2 .suspend [var n%"caller"],
  .perform 3 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 4 n%"global" (.field realm n%"GlobalObject"),
  .act 5 .removeContext [running],
  .act 6 .resumeTopContext [],
  .return_ 7 (var n%"global")]

/-- "Create any host-defined global object properties" (§9.3.1, step 17): `print`, as a shell has it, and `newRealm`. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  Host.Test.defineGlobal 1 u%"print" (Host.Test.newFunction Host.Test.print u%"print"),
  Host.Test.defineGlobal 2 u%"newRealm" (Host.Test.newFunction newRealmFunction u%"newRealm"),
  .return_ 3 unused]

/-- A new realm; the value is its execution context, which is on no stack. -/
def newRealm : Alg := operation n%"Idl.NewRealm" [] (completion := true) [
  .perform 1 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 2 n%"context" running,
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"context")]

/-- Runs a script in the realm of an execution context. The value is its completion, or the List of the errors in its text. -/
def runScript : Alg := operation n%"Idl.RunScript" [n%"context", n%"sourceText"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"script" (.call n%"ParseScript" [var n%"sourceText", realm, undef]),
  .if_ 3 (.isA (var n%"script") (.kind .list)) [
    .act 0x0301 .removeContext [var n%"context"],
    .return_ 0x0302 (var n%"script")] [],
  .let_ 4 n%"result" (.call n%"Completion" [.call n%"ScriptEvaluation" [var n%"script"]]),
  .act 5 .removeContext [var n%"context"],
  .return_ 6 (var n%"result")]

/-- Calls a function of a script with one value, in the realm of an execution context. The value is the completion. -/
def callFunction : Alg := operation n%"Idl.CallFunction" [n%"context", n%"function", n%"value"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"result" (.call n%"Completion" [.call n%"Call" [var n%"function", undef, .list [var n%"value"]]]),
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"result")]

/-! What Web IDL's steps ask of HTML, for a realm without a document: no script waits for another one, everything runs in the one settings object, and each object may be used by whoever has it. -/

def nothing (id : Name) (params : List Name) : Alg := operation id params [.return_ 1 unused]

def ofHTML : List Alg := [
  operation n%"IsASecureContext" [n%"settings"] [.return_ 1 (.lit (.bool true))],
  operation n%"TheIncumbentSettingsObject" [] [.return_ 1 (.field realm n%"HostDefined")],
  { nothing n%"PerformASecurityCheck" [n%"object", n%"identifier", n%"type"] with completion := true },
  nothing n%"PrepareToRunScript" [n%"settings"], nothing n%"CleanUpAfterRunningScript" [n%"settings"],
  nothing n%"PrepareToRunACallback" [n%"settings"], nothing n%"CleanUpAfterRunningACallback" [n%"settings"]]

/-- What no program of a text declares yet, and the host of a page does: values that are unique. And High Resolution Time (§4), which nobody has written yet: here everything happens at the time origin. -/
def ofLater : List Alg := [
  Host.Test.atomic n%"NewUniqueInternalValue" [], Host.Test.atomic n%"UnsafeSharedCurrentTime" [],
  operation n%"RelativeHighResolutionCoarseTime" [n%"time", n%"global"] [.return_ 1 (.prim .toNumber [var n%"time"])]]

/-- The operations that the shell itself does. -/
def atoms : List Alg := [Host.Test.atomic n%"HostPrint" [n%"text"], Host.Test.atomic n%"Idl.TheGlobal" []]

/-- The programs of the web's texts; what they leave to HTML is `ofHTML`'s where they have nothing. The shell has ES2026 without the texts that came after it, so nobody there declares what Source Phase
Imports ask a host for, and what WebAssembly's modules define for them is left out. -/
def webs : List Program := Web.Gen.Latest.programs.map fun p => { p with fills := p.fills.filter fun a => !Nat.beq a.id n%"HostGetModuleSourceModuleRecord" }

def shell : Program where
  algs := .ofEntries (([isNotIsolated, newRealm, newRealmFunction, runScript, callFunction, Host.Test.print] ++ atoms ++
    (ofHTML ++ ofLater).filter fun a => !webs.any (·.algs.contains a.id)).map fun a => (a.id, a))
  fills := [requiresGlobalObject, requiresGlobalThis, createGlobalObject, defineGlobalProperties]

/-! ## What is declared -/

/-- What the texts declare, each with the meaning of its time (`Web.Idl.ofItsTime`), and nothing that inherits from what none of them declares. -/
def ofTheTexts : Web.Idl.Fragments := Web.Idl.ofItsTime Web.Gen.Latest.declared.flatten

/-- The interfaces of a realm's global object: the texts' own, once everything that it inherits from is declared, and until then one with the same global names and without members. The last is that of a shell:
“A `*` indicates that the interface … is exposed in all realms” (Web IDL §3.3.5), and an interface with this one's name as its global name is exposed in no other. -/
def globals : List (String × String) := [
  ("Window", "[Global=Window, Exposed=Window] interface Window { };"),
  ("DedicatedWorkerGlobalScope", "[Global=(Worker,DedicatedWorker), Exposed=DedicatedWorker] interface DedicatedWorkerGlobalScope { };"),
  ("ShellGlobalScope", "[Global=ShellGlobalScope, Exposed=ShellGlobalScope] interface ShellGlobalScope { };")]

def textOfString (s : String) : Web.Idl.Text := s.toList.map Char.toNat

/-- The entries of tables that several programs have, those of the same name in one list. -/
def together {α : Type} (tables : List (NameMap (List α))) : NameMap (List α) :=
  let entries := Web.Bindings.byName (tables.flatMap (·.toList))
  .ofSorted (entries.foldr (fun one done => match done with
    | [] => [one]
    | next :: more => match Nat.beq one.1 next.1 with
      | true => (one.1, one.2 ++ next.2) :: more
      | false => one :: next :: more) [])

def sourceOf (algs : NameMap Alg) : Except String Web.Bindings.Source := do
  let others := NameMap.ofSorted (Web.Bindings.sorted (Web.Gen.Latest.otherNames.flatten))
  let whole := Web.Bindings.whatIsWhole ofTheTexts
  let own ← (globals.filter fun one => !Web.Idl.isDefined whole .interface (textOfString one.1)).mapM fun one => match Web.Idl.definitions (textOfString one.2) with
    | .ok all => .ok all
    | .error _ => .error s!"the shell's own IDL of {one.1} is none"
  return { declared := Web.Bindings.declared (whole ++ own.flatten) { other := others.find?, isDefined := algs.contains }
           slots := together (webs.map (·.members))
           firstStates := together (Web.Gen.Latest.firstStates.map fun one => .ofSorted (one.map fun (interface, state) => (interface, [state])))
           params := fun id => (algs.find? id).map (·.params) }

/-! ## The host

It is the host of a page (`Web.environment`): what a page has without a document and without a task, and beside it the operations of the interfaces and of the encodings, on the store. -/

/-- What was printed, what the global object is of, and the state of the page. -/
structure State where
  printed : List String := []
  global : Utf16
  page : Web.State M

def textOf (v : Value M) : String := match v with
  | .str s => Host.Test.textOf s
  | _ => "?"

/-- The operations on the store that the texts here ask for. -/
def onTheStore (S : Web.Bindings.Source) (agent : Ref) : Web.StoreOps M := fun alg args => Web.Bindings.bindings S agent alg args <|> Web.Indexes.own alg args

/-- The host of the shell. -/
def host (S : Web.Bindings.Source) (agent : Ref) : HostOps M where
  State := State
  Choice := Host.Choice
  op alg args step σ s := match alg, args with
    | n%"HostPrint", [text] => .value (.enum n%"unused") σ { s with printed := textOf text :: s.printed }
    | n%"Idl.TheGlobal", [] => .value (.str (M.strLit s.global)) σ s
    | alg, args => match (Web.environment M (onTheStore S agent) Web.Assembly.own).op alg args step σ s.page with
      | .value v σ page => .value v σ { s with page }
      | .call alg args σ page => .call alg args σ { s with page }
      | .choose answer => .choose fun x => (answer x).map fun (v, σ, page) => (v, σ, { s with page })
      | .stop why => .stop why

/-! ## Running -/

/-- The step of an algorithm, as the standard numbers it. -/
def showStep (step : Nat) : String :=
  let rec digits : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | _, 0, acc => acc
    | f + 1, n, acc => digits f (n / 256) (n % 256 :: acc)
  ".".intercalate ((digits 16 step []).map toString)

/-- How a run is reported that stops. -/
def shown : Stop → String
  | .assertionFailed alg step => s!"an assertion is wrong: {Name.toString alg}, step {showStep step}"
  | .limit which => s!"limit: {Name.toString which}"
  | .invalidChoice => "a choice"
  | .unsupported what => s!"unsupported: {Name.toString what}"
  | .stuck alg step why => s!"stuck: {Name.toString alg}, step {showStep step}: {Name.toString why}"

/-- Everything a run starts from. -/
structure Ready where
  program : Machine.Program
  source : Web.Bindings.Source

def ready : Except String Ready := do
  match Program.link (Ecma.Gen.Es2026.AnnexB.program :: shell :: webs) with
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"
  | .ok p => .ok { program := lower p EcmaParse.Es2026.AnnexB.edition.ops, source := ← sourceOf p.algs }

/-- How many steps an algorithm of the shell may take. -/
def budget : Nat := 200000000

/-- The algorithms that a run was in when it stopped, the innermost first. -/
def whereItWas (frames : List (Ecma.Frame M.toSorts)) : String :=
  let names := frames.filterMap fun | .alg id .. => some (Name.toString id) | _ => none
  match names.take 12 with
  | [] => ""
  | names => s!", in {" < ".intercalate names}"

/-- A run that ended before it was over: why, with where it was, what stopped it if a step did, and what had been printed. -/
structure Over where
  why : String
  stop : Option Stop := none
  printed : List String := []

/-- Run an algorithm of the shell to its end. -/
def call (R : Ready) (agent : Ref) (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State) : Except Over (Value M × M.Store × State) :=
  match activate R.program alg args σ with
  | .error why => .error { why := shown why, stop := some why, printed := s.printed.reverse }
  | .ok (frame, σ) => match Machine.run budget R.program (host R.source agent) ⟨[frame], [], agent, σ, s, 0⟩ [] with
    | .done v c _ => .ok (v, c.store, c.host)
    | .stop why c _ => .error { why := shown why ++ whereItWas c.frames, stop := some why, printed := c.host.printed.reverse }
    | .outOfSteps c _ => .error { why := "out of steps", stop := some (.limit n%"steps"), printed := c.host.printed.reverse }
    | .needsChoice c => .error { why := "a choice", printed := c.host.printed.reverse }

/-- A realm in which some scripts have run. -/
structure Live where
  agent : Ref
  context : Value M
  store : M.Store
  state : State

def sourceText (source : String) : Value M := .text (M.strOfUnits (Utf16.unitsOfString source))

/-- How a script ends: the completion's type and value, with the realm as it is then. -/
def Live.run (R : Ready) (r : Live) (source : String) : Except Over (Name × Value M × Live) := do
  match ← call R r.agent n%"Idl.RunScript" [r.context, sourceText source] r.store r.state with
  | (.list _, _, s) => .error { why := "a script has a syntax error", printed := s.printed.reverse }
  | (.completion t v _, store, state) => .ok (t, v, { r with store, state })
  | (v, store, state) => .ok (n%"normal", v, { r with store, state })

/-- A new realm with a global object of an interface, in an agent of its own. -/
def Live.new (R : Ready) (global : String) : Except Over Live := do
  match createAgent R.program M 0 none M.empty with
  | (agent, σ) => match ← call R agent n%"Idl.NewRealm" [] σ { global := .ofString global, page := { page := {}, events := [], server := [] } } with
    | (.completion t context _, store, state) => if Nat.beq t n%"normal" then .ok { agent, context, store, state } else .error { why := "no realm: an error" }
    | (context, store, state) => .ok { agent, context, store, state }

/-- Run scripts in one new realm, one after the other: what they print, and why the last one ended, if it did not end normally. -/
def runScripts (R : Ready) (global : String) (sources : List String) : List String × Option String := match Live.new R global with
  | .error over => (over.printed, some s!"no realm: {over.why}")
  | .ok r => go R r sources
where
  go (R : Ready) (r : Live) : List String → List String × Option String
    | [] => (r.state.printed.reverse, none)
    | source :: more => match r.run R source with
      | .error over => (over.printed, some over.why)
      | .ok (t, v, r) => match Nat.beq t n%"normal" with
        | true => go R r more
        | false => (r.state.printed.reverse, some s!"throws {(Host.Test.describe r.store v).1}: {(Host.Test.describe r.store v).2}")

/-- What an expression gives, as the function `shown` of `tests/idl/objects.js` says it, or the name of what it throws. It runs as a script of its own, in the realm as it is: `(0, eval)`, which a page has for
that, would ask what HTML says of strings that become code. -/
def Live.gives (R : Ready) (r : Live) (expression : String) : Except Over String := do
  match ← r.run R "shown" with
  | (_, show_, _) => match ← r.run R expression with
    | (t, v, r) => match Nat.beq t n%"normal" with
      | false => .ok s!"throws {(Host.Test.describe r.store v).1}"
      | true => match ← call R r.agent n%"Idl.CallFunction" [r.context, show_, v] r.store r.state with
        | (.completion _ (.str text) _, _, _) => .ok (textOf (.str text))
        | _ => .error { why := "nothing that can be shown" }

/-! ## What a name has by the texts -/

/-- The names that the members of an interface, a callback interface or a namespace have: those of the IDL, and those that a declaration such as `iterable` brings. None for a name under which nothing is
declared. -/
def namesUnder (all : Web.Idl.Fragments) (name : Web.Idl.Text) : Option (List Web.Idl.Text) :=
  let own := [Web.Idl.Holder.interface, .callbackInterface, .namespace].flatMap fun kind => (Web.Idl.constructsOf all kind).filter fun c => Web.Idl.Text.is c.identifier name
  if own.isEmpty then none else some <| own.flatMap fun c =>
    let brought := Web.Idl.Rules.collections (c.members.map fun one => (one.place.part, one.member))
    (c.members.map (·.identifier)).filter (!·.isEmpty) ++ brought.flatMap fun one => one.names.1 ++ one.names.2

/-- What a name inherits from that no text declares, when that is so. -/
def lacks (name : Web.Idl.Text) : Option Web.Idl.Text :=
  (Web.Idl.parts ofTheTexts).findSome? fun part => if Web.Idl.Text.is part.identifier name then Web.Bindings.undeclaredAbove ofTheTexts (.holder part) else none

end Run.Interfaces
