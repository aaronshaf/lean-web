import Ecma.Lower.Table
import Ecma.Notation.Program

/-!
# The test host's algorithms

What test262 asks of its host (INTERPRETING.md, "Host-Defined Functions"), and how a host runs scripts
and jobs, as algorithms in the notation: everything with more than one step is run by the machine
(spec 011 FR12). They call the host's atomic operations, which are declared at the end, without steps, and done in
`Host.Test.environment`.
-/

namespace Host.Test
open Ecma Ecma.Notation

/-- The clause of every algorithm here. -/
def clause : ClauseId := n%"test262"

/-- An operation of the host. -/
def operation (id : Name) (params : List Name) (steps : List Step) (completion : Bool := false) : Alg :=
  { id, clause, params := params.map fun x => { name := x }, completion, body := .steps steps }

/-- The behaviour of a function of the host. -/
def function (id : Name) (params : List Name) (steps : List Step) : Alg :=
  { id, clause, kind := .builtinFunction, params := params.map fun x => { name := x }, completion := true,
    body := .steps steps }

/-- An atomic operation, which `Host.Test.environment` does. -/
def atomic (id : Name) (params : List Name) : Alg :=
  { id, clause, params := params.map fun x => { name := x }, body := .hostDefined }

def var (x : Name) : Expr := .var x
def undef : Expr := .lit .undefined
def unused : Expr := .lit (.enum n%"unused")
def running : Expr := .prim .runningContext []
/-- “the Agent Record of the surrounding agent” (§9.6) -/
def agentRecord : Expr := .prim .agentRecord []
def realm : Expr := .prim .currentRealm []

/-! ## The functions of the global object and of `$262` -/

/-- "**`print`** A function that exposes the string value of its first argument to the test runner." -/
def print : Alg := function n%"$262.print" [n%"message"] [
  .let_ 1 n%"text" (.returnIfAbrupt (.call n%"ToString" [var n%"message"])),
  .perform 2 (.call n%"HostPrint" [var n%"text"]),
  .return_ 3 undef]

/-- "**`createRealm`** - a function which creates a new ECMAScript Realm, defines this API on the new
realm's global object, and returns the `$262` property of the new realm's global object" -/
def createRealm : Alg := function n%"$262.createRealm" [] [
  .let_ 1 n%"caller" running,
  .act 2 .suspend [var n%"caller"],
  .perform 3 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 4 n%"global" (.field realm n%"GlobalObject"),
  .act 5 .removeContext [running],
  .act 6 .resumeTopContext [],
  .return_ 7 (.returnIfAbrupt (.call n%"Get" [var n%"global", .lit (.string u%"$262")]))]

/-- "**`detachArrayBuffer`** - a function which implements the DetachArrayBuffer abstract operation" -/
def detachArrayBuffer : Alg := function n%"$262.detachArrayBuffer" [n%"arrayBuffer"] [
  .perform 1 (.returnIfAbrupt (.call n%"DetachArrayBuffer" [var n%"arrayBuffer"])),
  .return_ 2 (.lit .null)]

/-- "**`evalScript`** - a function which accepts a string value as its first argument and executes it as an
ECMAScript script according to the following algorithm": steps 5 to 8 are the document's, from its step 2
on. The script imports modules from where the script that called the function does. -/
def evalScript : Alg := function n%"$262.evalScript" [n%"sourceText"] [
  .let_ 1 n%"source" (.returnIfAbrupt (.call n%"ToString" [var n%"sourceText"])),
  .let_ 2 n%"path" undef,
  .let_ 3 n%"active" (.call n%"GetActiveScriptOrModule" []),
  .if_ 4 (.not (.is (var n%"active") (.lit .null))) [
    .set 0x0401 (var n%"path") (.field (var n%"active") n%"HostDefined")] [],
  .let_ 5 n%"realm" realm,
  .let_ 6 n%"s" (.call n%"ParseScript"
    [.call n%"StringToCodePoints" [var n%"source"], var n%"realm", var n%"path"]),
  .if_ 7 (.isA (var n%"s") (.kind .list)) [
    .let_ 0x0701 n%"error" (.prim .first [var n%"s"]),
    .return_ 0x0702 (.returnIfAbrupt (.call n%"ThrowCompletion" [var n%"error"]))] [],
  .let_ 8 n%"status" (.call n%"Completion" [.call n%"ScriptEvaluation" [var n%"s"]]),
  .return_ 9 (.returnIfAbrupt (var n%"status"))]

/-- "**`gc`** - a function that wraps the host's garbage collection invocation mechanism" -/
def gc : Alg := function n%"$262.gc" [] [
  .perform 1 (.call n%"#collectGarbage" [.lit (.bool true)]),
  .return_ 2 undef]

/-- “**`IsHTMLDDA`** … an object that: has an [[IsHTMLDDA]] internal slot, and when called with no arguments or with
the first argument `""` (an empty string) returns `null`.” The slot is given in `newIsHTMLDDA`. -/
def callIsHTMLDDA : Alg := function n%"$262.IsHTMLDDA" [] [.return_ 1 (.lit .null)]

/-! ## The functions of `$262.agent`

“**`agent`** - an ordinary object with the following properties”: those of the first agent, or those of an agent that it
started. -/

/-- “**`start`** - a function that takes a script source string and runs the script in a concurrent agent. Will block until
that agent is running.” The script imports modules from where the script that called the function does. -/
def agentStart : Alg := function n%"$262.agent.start" [n%"sourceText"] [
  .let_ 1 n%"source" (.returnIfAbrupt (.call n%"ToString" [var n%"sourceText"])),
  .let_ 2 n%"path" undef,
  .let_ 3 n%"active" (.call n%"GetActiveScriptOrModule" []),
  .if_ 4 (.not (.is (var n%"active") (.lit .null))) [
    .set 0x0401 (var n%"path") (.field (var n%"active") n%"HostDefined")] [],
  .let_ 5 n%"agent" (.call n%"HostStartAgent" [agentRecord, var n%"source", var n%"path"]),
  .perform 6 (.call n%"HostAwaitAgent" [var n%"agent"]),
  .return_ 7 undef]

/-- “**`broadcast`** - a function that takes a SharedArrayBuffer and an Int32 or BigInt and broadcasts the two values to all
concurrent agents. The function blocks until all agents have retrieved the message.” -/
def agentBroadcast : Alg := function n%"$262.agent.broadcast" [n%"buffer", n%"value"] [
  .perform 1 (.returnIfAbrupt (.call n%"RequireInternalSlot" [var n%"buffer", .lit (.field n%"ArrayBufferData")])),
  .if_ 2 (.is (.call n%"IsSharedArrayBuffer" [var n%"buffer"]) (.lit (.bool false))) [.throw_ 0x0201 n%"TypeError"] [],
  .perform 3 (.call n%"HostBroadcast" [agentRecord, var n%"buffer", var n%"value"]),
  .perform 4 (.call n%"HostAwaitRetrieval" []),
  .return_ 5 undef]

/-- “**`getReport`** - a function that reads an incoming string from any agent, and returns it if it exists, or returns
`null` otherwise.” -/
def agentGetReport : Alg := function n%"$262.agent.getReport" [] [
  .return_ 1 (.call n%"HostTakeReport" [agentRecord])]

/-- “**`sleep`** - a function that takes a millisecond argument and sleeps the agent for approximately that duration.” -/
def agentSleep : Alg := function n%"$262.agent.sleep" [n%"duration"] [
  .let_ 1 n%"milliseconds" (.returnIfAbrupt (.call n%"ToNumber" [var n%"duration"])),
  .let_ 2 n%"time" (.call n%"HostTimeAfter" [var n%"milliseconds"]),
  .perform 3 (.call n%"HostSleepUntil" [var n%"time"]),
  .return_ 4 undef]

/-- “**`monotonicNow`** - a function that returns a value that conforms to `DOMHighResTimeStamp` and is produced in such a way
that its semantics conform to **Monotonic Clock**.” -/
def agentMonotonicNow : Alg := function n%"$262.agent.monotonicNow" [] [
  .return_ 1 (.call n%"HostMonotonicNow" [])]

/-- “**`receiveBroadcast`** - a function that takes a function and calls the function when it has received a broadcast from the
parent, passing it the broadcast as two arguments, a SharedArrayBuffer and an Int32 or BigInt. This function may return before
a broadcast is received … and no code should follow the call to this function.” This one waits for the broadcast. The new
buffer has the memory of the one that was sent, as in the structured clone of HTML. -/
def agentReceiveBroadcast : Alg := function n%"$262.agent.receiveBroadcast" [n%"callback"] [
  .if_ 1 (.is (.call n%"IsCallable" [var n%"callback"]) (.lit (.bool false))) [.throw_ 0x0101 n%"TypeError"] [],
  .let_ 2 n%"message" (.call n%"HostRetrieve" [agentRecord]),
  .let_ 3 n%"sent" (.field (var n%"message") n%"Buffer"),
  .if_ 4 (.is (.call n%"IsGrowableSharedArrayBuffer" [var n%"sent"]) (.lit (.bool true))) [
    .let_ 0x0401 n%"slots" (.list [.lit (.field n%"ArrayBufferData"), .lit (.field n%"ArrayBufferByteLengthData"),
      .lit (.field n%"ArrayBufferMaxByteLength")])] [
    .let_ 0x0402 n%"slots" (.list [.lit (.field n%"ArrayBufferData"), .lit (.field n%"ArrayBufferByteLength")])],
  .let_ 5 n%"buffer" (.mustBeNormal (.call n%"OrdinaryCreateFromConstructor"
    [.lit (.intrinsic n%"SharedArrayBuffer"), .lit (.string u%"%SharedArrayBuffer.prototype%"), var n%"slots"])),
  .set 6 (.field (var n%"buffer") n%"ArrayBufferData") (.field (var n%"sent") n%"ArrayBufferData"),
  .if_ 7 (.is (.call n%"IsGrowableSharedArrayBuffer" [var n%"sent"]) (.lit (.bool true))) [
    .set 0x0701 (.field (var n%"buffer") n%"ArrayBufferByteLengthData") (.field (var n%"sent") n%"ArrayBufferByteLengthData"),
    .set 0x0702 (.field (var n%"buffer") n%"ArrayBufferMaxByteLength") (.field (var n%"sent") n%"ArrayBufferMaxByteLength")] [
    .set 0x0703 (.field (var n%"buffer") n%"ArrayBufferByteLength") (.field (var n%"sent") n%"ArrayBufferByteLength")],
  .return_ 8 (.returnIfAbrupt (.call n%"Call"
    [var n%"callback", undef, .list [var n%"buffer", .field (var n%"message") n%"Value"]]))]

/-- “**`report`** - a function that accepts a single "message" argument, which is converted to a string and placed in a
transmit queue whence the parent will retrieve it.” -/
def agentReport : Alg := function n%"$262.agent.report" [n%"message"] [
  .let_ 1 n%"text" (.returnIfAbrupt (.call n%"ToString" [var n%"message"])),
  .perform 2 (.call n%"HostReport" [agentRecord, var n%"text"]),
  .return_ 3 undef]

/-- “**`leaving`** - a function that signals that the agent is done and may be terminated (if possible).” -/
def agentLeaving : Alg := function n%"$262.agent.leaving" [] [
  .perform 1 (.call n%"HostLeave" []),
  .return_ 2 undef]

/-! ## Setting up a realm -/

/-- A property of the global object: "writable, configurable, non-enumerable properties of the global
scope". -/
def defineGlobal (p : StepPath) (name : Utf16) (value : Expr) : Step :=
  .perform p <| .mustBeNormal <| .call n%"DefinePropertyOrThrow" [var n%"global", .lit (.string name),
    .record n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"]
      [value, .lit (.bool true), .lit (.bool false), .lit (.bool true)]]

/-- A new function object for one of the algorithms above (§10.3.4). -/
def newFunction (behaviour : Alg) (name : Utf16) : Expr :=
  .call n%"CreateBuiltinFunction" [.lit (.algorithm behaviour.id),
    .lit (.math behaviour.params.length 1), .lit (.string name), .list []]

/-- “An [[IsHTMLDDA]] internal slot may exist on host-defined objects.” (§B.3.6) -/
def newIsHTMLDDA : Expr :=
  .call n%"CreateBuiltinFunction" [.lit (.algorithm callIsHTMLDDA.id), .lit (.math 0 1),
    .lit (.string u%"IsHTMLDDA"), .list [.lit (.field n%"IsHTMLDDA")]]

/-- A property of `$262`, or of its `agent`. -/
def define (object : Name) (p : StepPath) (name : Utf16) (value : Expr) : Step :=
  .perform p <| .mustBeNormal <| .call n%"CreateDataPropertyOrThrow" [var object, .lit (.string name), value]

/-- What the host keeps in a realm's [[HostDefined]] field: [[Base]], the path of the script or module that
the realm runs, and [[Modules]], the modules it has loaded: Records with the fields [[Path]], [[Type]] and
[[Module]]. -/
def newHostDefined : Expr := .record n%"Record" [n%"Base", n%"Modules"] [undef, .list []]

/-- "Create any host-defined global object properties on _realm_.[[GlobalObject]]." (§9.3.1, step 17) The
realm's [[HostDefined]] field starts here too: this is the first host-defined operation that runs in it. -/
def defineGlobalProperties (more : List Step) : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] ([
  defineGlobal 1 u%"print" (newFunction print u%"print"),
  .let_ 2 n%"$262" (.call n%"OrdinaryObjectCreate"
    [.lit (.intrinsic n%"Object.prototype")]),
  define n%"$262" 3 u%"createRealm" (newFunction createRealm u%"createRealm"),
  define n%"$262" 4 u%"detachArrayBuffer" (newFunction detachArrayBuffer u%"detachArrayBuffer"),
  define n%"$262" 5 u%"evalScript" (newFunction evalScript u%"evalScript"),
  define n%"$262" 6 u%"gc" (newFunction gc u%"gc"),
  define n%"$262" 7 u%"IsHTMLDDA" newIsHTMLDDA,
  define n%"$262" 8 u%"global" (var n%"global"),
  .let_ 9 n%"agent" (.call n%"OrdinaryObjectCreate" [.lit (.intrinsic n%"Object.prototype")]),
  define n%"agent" 10 u%"sleep" (newFunction agentSleep u%"sleep"),
  define n%"agent" 11 u%"monotonicNow" (newFunction agentMonotonicNow u%"monotonicNow"),
  .if_ 12 (.is (.call n%"HostIsFirstAgent" []) (.lit (.bool true))) [
    define n%"agent" 0x0C01 u%"start" (newFunction agentStart u%"start"),
    define n%"agent" 0x0C02 u%"broadcast" (newFunction agentBroadcast u%"broadcast"),
    define n%"agent" 0x0C03 u%"getReport" (newFunction agentGetReport u%"getReport")] [
    define n%"agent" 0x0C04 u%"receiveBroadcast" (newFunction agentReceiveBroadcast u%"receiveBroadcast"),
    define n%"agent" 0x0C05 u%"report" (newFunction agentReport u%"report"),
    define n%"agent" 0x0C06 u%"leaving" (newFunction agentLeaving u%"leaving")],
  define n%"$262" 13 u%"agent" (var n%"agent"),
  defineGlobal 14 u%"$262" (var n%"$262"),
  .set 15 (.field realm n%"HostDefined") newHostDefined] ++ more ++ [
  .return_ 16 unused])

/-- "**`AbstractModuleSource`** - a reference to the `%AbstractModuleSource%` constructor which does not appear as a property of the global object": in a program that has it. -/
def defineAbstractModuleSource : Step := define n%"$262" 0x0F01 u%"AbstractModuleSource" (.lit (.intrinsic n%"AbstractModuleSource"))

/-- "If the host requires use of an exotic object to serve as _realm_'s global object" (§9.3.1, step 10):
this one does not. -/
def requiresGlobalObject : Alg := operation n%"HostRequiresGlobalObject" [n%"realm"] [
  .return_ 1 (.lit (.bool false))]

/-- "If the host requires that the `this` binding in _realm_'s global scope return an object other than
the global object" (§9.3.1, step 12): this one does not. -/
def requiresGlobalThis : Alg := operation n%"HostRequiresGlobalThis" [n%"realm"] [
  .return_ 1 (.lit (.bool false))]

/-! ## Modules -/

/-- The Record of a loaded module. -/
def loaded (path type module : Expr) : Expr :=
  .record n%"Record" [n%"Path", n%"Type", n%"Module"] [path, type, module]

/-- The text of a file, as a String. The read is an operation outside of the program, so its result is a
choice of the run. -/
def readFile : Alg := operation n%"TestHost.ReadFile" [n%"path"] (completion := true) [
  .let_ 1 n%"read" (.call n%"HostStartRead" [var n%"path"]),
  .let_ 2 n%"text" (.call n%"HostFinishRead" [var n%"read"]),
  .if_ 3 (.is (var n%"text") (.lit .null)) [.throw_ 0x0301 n%"TypeError"] [],
  .return_ 4 (var n%"text")]

/-- The module of a file that is imported with a type: "If _moduleRequest_.[[Attributes]] has an entry … *"json"*, … _result_ must either be the Completion Record
returned by an invocation of ParseJSONModule or a throw completion." (§16.2.1.10) A type that the program has nothing for is an error. -/
def loadAs : Alg := operation n%"TestHost.LoadAs" [n%"type", n%"path"] (completion := true) [
  .if_ 1 (.is (var n%"type") (.lit (.string u%"json"))) [] [.throw_ 0x0101 n%"TypeError"],
  .let_ 2 n%"text" (.returnIfAbrupt (.call n%"TestHost.ReadFile" [var n%"path"])),
  .return_ 3 (.returnIfAbrupt (.call n%"ParseJSONModule" [var n%"text"]))]

/-- The same for a program with the proposal Import Text: a file that is imported with the type *"text"* is the String of its text (CreateTextModule), whatever is in
it. -/
def loadAsWithText : Alg := operation n%"TestHost.LoadAs" [n%"type", n%"path"] (completion := true) [
  .if_ 1 (.is (var n%"type") (.lit (.string u%"text"))) [
    .let_ 0x0101 n%"text" (.returnIfAbrupt (.call n%"TestHost.ReadFile" [var n%"path"])),
    .return_ 0x0102 (.returnIfAbrupt (.call n%"CreateTextModule" [var n%"text"]))] [],
  .if_ 2 (.is (var n%"type") (.lit (.string u%"json"))) [] [.throw_ 0x0201 n%"TypeError"],
  .let_ 3 n%"text" (.returnIfAbrupt (.call n%"TestHost.ReadFile" [var n%"path"])),
  .return_ 4 (.returnIfAbrupt (.call n%"ParseJSONModule" [var n%"text"]))]

/-- "Implementers should resolve the specifier `<module source>` to a module that provides a valid Module Source": an object whose [[Prototype]] is an object whose [[Prototype]] is
%AbstractModuleSource%.prototype (`sec-module-source-objects` of Source Phase Imports). The module is one that exports nothing. Its source object says in [[ModuleRecord]] whose it is. -/
def moduleWithSource : Alg := operation n%"TestHost.ModuleWithSource" [n%"realm"] [
  .let_ 1 n%"source" (.call n%"OrdinaryObjectCreate" [.call n%"OrdinaryObjectCreate" [.lit (.intrinsic n%"AbstractModuleSource.prototype")], .list [.lit (.field n%"ModuleRecord")]]),
  .let_ 2 n%"nothing" (.closure false [{ name := n%"module" }] [] [.return_ 1 (.call n%"NormalCompletion" [unused])]),
  .let_ 3 n%"empty" (.lit (.enum n%"empty")),
  .let_ 4 n%"module" (.record n%"Module Record With Source"
    [n%"Realm", n%"Environment", n%"Namespace", n%"DeferredNamespace", n%"ModuleSource", n%"HostDefined", n%"ExportNames", n%"EvaluationSteps"]
    [var n%"realm", var n%"empty", var n%"empty", var n%"empty", var n%"source", undef, .list [], var n%"nothing"]),
  .set 5 (.field (var n%"source") n%"ModuleRecord") (var n%"module"),
  .return_ 6 (var n%"module")]

/-- Such a module is a Synthetic Module Record that has a source, and says of what kind this is. -/
def moduleWithSourceSchema : Schema where
  id := n%"Module Record With Source"
  parent := some n%"Synthetic Module Record"
  methods := [(n%"GetModuleSourceKind", n%"Module Record With Source.GetModuleSourceKind")]

/-- HostGetModuleSourceModuleRecord (`sec-hostgetmodulesourcemodulerecord`): "Defines any host-specific module sources, by returning their concrete Module Record. For all other objects,
returns ~not-a-source~." -/
def moduleOfSource : Alg := operation n%"HostGetModuleSourceModuleRecord" [n%"specifier"] [
  .if_ 1 (.hasSlot (var n%"specifier") n%"ModuleRecord") [.return_ 0x0101 (.field (var n%"specifier") n%"ModuleRecord")] [],
  .return_ 2 (.lit (.enum n%"not-a-source"))]

/-- GetModuleSourceKind of that module: "a constant string for each concrete module record that exposes a source representation". -/
def moduleSourceKind : Alg :=
  { operation n%"Module Record With Source.GetModuleSourceKind" [] [.return_ 1 (.lit (.string u%"TestModuleSource"))] with
    kind := .method n%"Module Record With Source" n%"GetModuleSourceKind", receiver := some n%"module" }

/-- The Module Record that a script, module or realm imports with a request. A realm has one for each path
and type, so asking again gives the same one: "with the same _result_ each time" (§16.2.1.10). -/
def loadModule : Alg := operation n%"TestHost.LoadModule" [n%"referrer", n%"moduleRequest"]
    (completion := true) [
  .if_ 1 (.isA (var n%"referrer") (.record n%"Realm Record")) [
    .let_ 0x0101 n%"realm" (var n%"referrer"),
    .let_ 0x0102 n%"base" (.field (.field (var n%"realm") n%"HostDefined") n%"Base")] [
    .let_ 0x0201 n%"realm" (.field (var n%"referrer") n%"Realm"),
    .let_ 0x0202 n%"base" (.field (var n%"referrer") n%"HostDefined")],
  .let_ 3 n%"path" (.call n%"HostResolveSpecifier"
    [var n%"base", .field (var n%"moduleRequest") n%"Specifier"]),
  .let_ 4 n%"type" undef,
  .forEach 5 n%"attribute" (.field (var n%"moduleRequest") n%"Attributes") [
    .if_ 0x0501 (.is (.field (var n%"attribute") n%"Key") (.lit (.string u%"type"))) [
      .set 0x050101 (var n%"type") (.field (var n%"attribute") n%"Value")] []],
  .let_ 6 n%"modules" (.field (.field (var n%"realm") n%"HostDefined") n%"Modules"),
  .forEach 7 n%"record" (var n%"modules") [
    .if_ 0x0701 (.and [.is (.field (var n%"record") n%"Path") (var n%"path"),
        .is (.field (var n%"record") n%"Type") (var n%"type")]) [
      .return_ 0x070101 (.field (var n%"record") n%"Module")] []],
  .if_ 8 (.is (var n%"type") undef) [
    .let_ 0x0801 n%"text" (.returnIfAbrupt (.call n%"TestHost.ReadFile" [var n%"path"])),
    .let_ 0x0802 n%"module" (.call n%"ParseModule"
      [.call n%"StringToCodePoints" [var n%"text"], var n%"realm", var n%"path"]),
    .if_ 0x0803 (.isA (var n%"module") (.kind .list)) [
      .let_ 0x080301 n%"error" (.prim .first [var n%"module"]),
      .return_ 0x080302 (.returnIfAbrupt (.call n%"ThrowCompletion" [var n%"error"]))] []] [
    .let_ 0x0901 n%"module" (.returnIfAbrupt (.call n%"TestHost.LoadAs" [var n%"type", var n%"path"]))],
  .act 10 .append [loaded (var n%"path") (var n%"type") (var n%"module"), var n%"modules"],
  .return_ 11 (var n%"module")]

/-- `loadModule` for a program with the proposal Source Phase Imports, under another name: `loadModuleOrSource` calls it for a file. -/
def loadModuleOfFile : Alg := { loadModule with id := n%"TestHost.LoadModuleOfFile" }

/-- `TestHost.LoadModule` in such a program: `<module source>` is no file, and a realm has one module for it, as for any other. -/
def loadModuleOrSource : Alg := operation n%"TestHost.LoadModule" [n%"referrer", n%"moduleRequest"] (completion := true) [
  .if_ 1 (.is (.field (var n%"moduleRequest") n%"Specifier") (.lit (.string u%"<module source>"))) [] [
    .return_ 0x0101 (.returnIfAbrupt (.call n%"TestHost.LoadModuleOfFile" [var n%"referrer", var n%"moduleRequest"]))],
  .if_ 2 (.isA (var n%"referrer") (.record n%"Realm Record")) [.let_ 0x0201 n%"realm" (var n%"referrer")] [.let_ 0x0202 n%"realm" (.field (var n%"referrer") n%"Realm")],
  .let_ 3 n%"modules" (.field (.field (var n%"realm") n%"HostDefined") n%"Modules"),
  .forEach 4 n%"record" (var n%"modules") [
    .if_ 0x0401 (.is (.field (var n%"record") n%"Path") (.lit (.string u%"<module source>"))) [.return_ 0x040101 (.field (var n%"record") n%"Module")] []],
  .let_ 5 n%"module" (.call n%"TestHost.ModuleWithSource" [var n%"realm"]),
  .act 6 .append [loaded (.lit (.string u%"<module source>")) undef (var n%"module"), var n%"modules"],
  .return_ 7 (var n%"module")]

/-- HostLoadImportedModule (§16.2.1.10): "The host environment must perform
FinishLoadingImportedModule(_referrer_, _moduleRequest_, _payload_, _result_) … either synchronously or
asynchronously." This one does it at once. -/
def loadImportedModule : Alg := operation n%"HostLoadImportedModule"
    [n%"referrer", n%"moduleRequest", n%"hostDefined", n%"payload"] [
  .let_ 1 n%"result" (.call n%"Completion"
    [.call n%"TestHost.LoadModule" [var n%"referrer", var n%"moduleRequest"]]),
  .perform 2 (.call n%"FinishLoadingImportedModule"
    [var n%"referrer", var n%"moduleRequest", var n%"payload", var n%"result"]),
  .return_ 3 unused]

/-- HostGetSupportedImportAttributes (§16.2.1.12.1): "a List of Strings, each indicating a supported
attribute". -/
def supportedImportAttributes : Alg := operation n%"HostGetSupportedImportAttributes" [] [
  .return_ 1 (.list [.lit (.string u%"type")])]

/-! ## Running -/

/-- A new realm; the value is its execution context, which is on no stack: scripts and jobs of the realm
start from it. -/
def newRealm : Alg := operation n%"TestHost.NewRealm" [] (completion := true) [
  .perform 1 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 2 n%"context" running,
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"context")]

/-- Runs the script at a path in the realm of an execution context that `newRealm` gave. The value is the
script's completion, or, when the source text is not a script, the List of the errors found in it. -/
def runScript : Alg := operation n%"TestHost.RunScript" [n%"context", n%"sourceText", n%"path"] [
  .act 1 .pushContext [var n%"context"],
  .set 2 (.field (.field realm n%"HostDefined") n%"Base") (var n%"path"),
  .let_ 3 n%"script" (.call n%"ParseScript" [var n%"sourceText", realm, var n%"path"]),
  .if_ 4 (.isA (var n%"script") (.kind .list)) [
    .act 0x0401 .removeContext [var n%"context"],
    .return_ 0x0402 (var n%"script")] [],
  .let_ 5 n%"result" (.call n%"Completion" [.call n%"ScriptEvaluation" [var n%"script"]]),
  .act 6 .removeContext [var n%"context"],
  .return_ 7 (var n%"result")]

/-- Parses a source text as an instance of a goal symbol, in the realm of an execution context, and runs nothing. The value is
the Parse Node, or the List of the errors found in the text. -/
def parse : Alg := operation n%"TestHost.Parse" [n%"context", n%"sourceText", n%"goalSymbol"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"parsed" (.call n%"ParseText" [var n%"sourceText", var n%"goalSymbol"]),
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"parsed")]

/-- Parses the module at a path, for the realm of an execution context, and loads what it imports. The value
is a Record with the module and the promise of its LoadRequestedModules, or, when the source text is not a
module, the List of the errors found in it. -/
def loadMain : Alg := operation n%"TestHost.LoadMain" [n%"context", n%"sourceText", n%"path"] [
  .act 1 .pushContext [var n%"context"],
  .set 2 (.field (.field realm n%"HostDefined") n%"Base") (var n%"path"),
  .let_ 3 n%"module" (.call n%"ParseModule" [var n%"sourceText", realm, var n%"path"]),
  .if_ 4 (.isA (var n%"module") (.kind .list)) [
    .act 0x0401 .removeContext [var n%"context"],
    .return_ 0x0402 (var n%"module")] [],
  -- a module that imports itself gets this one
  .act 5 .append [loaded (var n%"path") undef (var n%"module"),
    .field (.field realm n%"HostDefined") n%"Modules"],
  .let_ 6 n%"promise" (.method (var n%"module") n%"LoadRequestedModules" []),
  .act 7 .removeContext [var n%"context"],
  .return_ 8 (.record n%"Record" [n%"Module", n%"Promise"] [var n%"module", var n%"promise"])]

/-- Links a loaded module; the value is the completion. -/
def linkMain : Alg := operation n%"TestHost.LinkMain" [n%"context", n%"module"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"result" (.call n%"Completion" [.method (var n%"module") n%"Link" []]),
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"result")]

/-- Evaluates a linked module; the value is the promise of its evaluation. -/
def evaluateMain : Alg := operation n%"TestHost.EvaluateMain" [n%"context", n%"module"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"promise" (.method (var n%"module") n%"Evaluate" []),
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"promise")]

/-- A new execution context with no Function, called `x`, on top of the stack: the substeps of the step `p`. -/
def push (p : StepPath) (x : Name) (realm scriptOrModule : Expr) : List Step := [
  .let_ (p * 256 + 1) x (.prim .newContext []),
  .act (p * 256 + 2) .setComponent [var x, .lit (.enum n%"Function"), .lit .null],
  .act (p * 256 + 3) .setComponent [var x, .lit (.enum n%"Realm"), realm],
  .act (p * 256 + 4) .setComponent [var x, .lit (.enum n%"ScriptOrModule"), scriptOrModule],
  .act (p * 256 + 5) .pushContext [var x]]

/-- “the execution context stack is empty” (§9.4.1) -/
def stackIsEmpty : Cond := .pred .contextStackEmpty []

/-- Runs a job, a Record that the host gives: “At some future point in time, when there is no running context in the agent for which the job is
scheduled and that agent's execution context stack is empty, the implementation must: Perform any host-defined preparation steps. Invoke the Job
Abstract Closure. Perform any host-defined cleanup steps, after which the execution context stack must be empty.” (§9.5)

What was the active script or module when a promise job was enqueued is the active one again (§9.5.5): with a context of its own, whose realm is that
of the script or module (“The Realm component of _ec_ is _scriptOrModule_.[[Realm]]”). On top of it is one of the job's realm, “such that execution is
prepared to evaluate ECMAScript code”. `Host.Test.job_starts` and `job_ends` say that these steps do that. -/
def runJob : Alg := operation n%"TestHost.RunJob" [n%"next"] ([
  .assert 1 stackIsEmpty,
  .let_ 2 n%"active" (.field (var n%"next") n%"ScriptOrModule"),
  .if_ 3 (.is (var n%"active") (.lit .null)) [] (push 0x0301 n%"outer" (.field (var n%"active") n%"Realm") (var n%"active"))] ++
  push 4 n%"context" (.field (var n%"next") n%"Realm") (.lit .null) ++ [
  .let_ 5 n%"result" (.call n%"Completion" [.apply (.field (var n%"next") n%"Job") []]),
  .act 6 .removeContext [var n%"context"],
  .if_ 7 (.is (var n%"active") (.lit .null)) [] [.act 0x0701 .removeContext [running]],
  .assert 8 stackIsEmpty,
  .if_ 9 (.isA (var n%"result") (.completion .abrupt .any)) [
    .perform 0x0901 (.call n%"HostReportError" [.field (var n%"result") n%"Value"])] [],
  .return_ 10 unused])

/-- HostEnqueuePromiseJob ( _job_, _realm_ ) (§9.5.5): “Let _scriptOrModule_ be GetActiveScriptOrModule() at the time HostEnqueuePromiseJob is
invoked.” The job waits with it in the queue, in which “Jobs must run in the same order as the HostEnqueuePromiseJob invocations that scheduled
them.” -/
def enqueuePromiseJob : Alg := operation n%"HostEnqueuePromiseJob" [n%"job", n%"realm"] [
  .let_ 1 n%"scriptOrModule" (.call n%"GetActiveScriptOrModule" []),
  .perform 2 (.call n%"HostSchedulePromiseJob" [var n%"job", var n%"realm", var n%"scriptOrModule"]),
  .return_ 3 unused]

/-- Whether an operation of the host says *true*. -/
def says (question : Name) : Cond := .is (.call question []) (.lit (.bool true))

/-- Runs everything that the agent has to do, one job at a time: its promise jobs in the order they were enqueued (§9.5.5),
and the jobs that HostEnqueueGenericJob and HostEnqueueTimeoutJob schedule in it. When one of those is ready it goes after
the next promise job: “Host environments are not required to treat Jobs uniformly with respect to scheduling” (§9.5), and
test262 has loops of promise jobs that wait for the others. Without promise jobs the agent waits for the others, if there
can be any. “ECMAScript implementations are expected to call ClearKeptObjects when a synchronous sequence of ECMAScript
executions completes” (§9.10): engines do when no promise job is left. -/
def runTasks : Alg := operation n%"TestHost.RunTasks" [] [
  .while_ 1 (.or [says n%"HostHasJob", says n%"HostAwaitsTask"]) [
    .if_ 0x0101 (says n%"HostHasJob") [.perform 0x010101 (.call n%"TestHost.RunJob" [.call n%"HostTakeJob" []])] [],
    .if_ 0x0102 (.or [says n%"HostHasTask", .and [.not (says n%"HostHasJob"), says n%"HostAwaitsTask"]]) [
      .if_ 0x010201 (says n%"HostHasJob") [] [.perform 0x01020101 (.call n%"ClearKeptObjects" [])],
      .perform 0x010202 (.call n%"TestHost.RunJob" [.call n%"HostTakeTask" []])] []],
  .perform 2 (.call n%"ClearKeptObjects" []),
  .return_ 3 unused]

/-- What an agent that another one started does: it makes a realm, runs its script there, and then all that it has to do. An
error that nothing caught is reported. -/
def runAgent : Alg := operation n%"TestHost.RunAgent" [n%"sourceText", n%"path"] [
  .let_ 1 n%"context" (.mustBeNormal (.call n%"TestHost.NewRealm" [])),
  .perform 2 (.call n%"HostBegin" [agentRecord]),
  .let_ 3 n%"result" (.call n%"TestHost.RunScript"
    [var n%"context", .call n%"StringToCodePoints" [var n%"sourceText"], var n%"path"]),
  .if_ 4 (.isA (var n%"result") (.kind .list)) [
    .perform 0x0401 (.call n%"HostReportError" [.prim .first [var n%"result"]])] [
    .if_ 0x0402 (.isA (var n%"result") (.completion .abrupt .any)) [
      .perform 0x040201 (.call n%"HostReportError" [.field (var n%"result") n%"Value"])] []],
  .perform 5 (.call n%"TestHost.RunTasks" []),
  .return_ 6 unused]

/-- HostEnqueueFinalizationRegistryCleanupJob ( _finalizationRegistry_ ) (§9.9.4.1): “Let _cleanupJob_ be a new Job Abstract
Closure with no parameters that captures _finalizationRegistry_ and performs the following steps when called … If
_cleanupResult_ is an abrupt completion, perform any host-defined steps for reporting the error.” It is a job of the realm that
the registry was made in. -/
def enqueueCleanupJob : Alg := operation n%"HostEnqueueFinalizationRegistryCleanupJob" [n%"finalizationRegistry"] [
  .let_ 1 n%"cleanupJob" (.closure true [] [n%"finalizationRegistry"] [
    .let_ 0x0101 n%"cleanupResult" (.call n%"Completion"
      [.call n%"CleanupFinalizationRegistry" [var n%"finalizationRegistry"]]),
    .if_ 0x0102 (.isA (var n%"cleanupResult") (.completion .abrupt .any)) [
      .perform 0x010201 (.call n%"HostReportError" [.field (var n%"cleanupResult") n%"Value"])] [],
    .return_ 0x0103 unused]),
  .perform 2 (.call n%"HostEnqueueGenericJob" [var n%"cleanupJob", .field (var n%"finalizationRegistry") n%"Realm"]),
  .return_ 3 unused]

/-- The operations that `Host.Test.environment` does in one step. -/
def atoms : List Alg := [
  atomic n%"HostPrint" [n%"text"], atomic n%"HostReportError" [n%"error"],
  atomic n%"HostHasJob" [], atomic n%"HostTakeJob" [], atomic n%"HostHasTask" [], atomic n%"HostAwaitsTask" [],
  atomic n%"HostTakeTask" [], atomic n%"HostSchedulePromiseJob" [n%"job", n%"realm", n%"scriptOrModule"],
  atomic n%"HostResolveSpecifier" [n%"base", n%"specifier"], atomic n%"HostStartRead" [n%"path"],
  atomic n%"HostFinishRead" [n%"read"],
  atomic n%"HostIsFirstAgent" [], atomic n%"HostStartAgent" [n%"AR", n%"sourceText", n%"path"],
  atomic n%"HostAwaitAgent" [n%"agent"], atomic n%"HostBegin" [n%"AR"], atomic n%"HostLeave" [],
  atomic n%"HostBroadcast" [n%"AR", n%"buffer", n%"value"], atomic n%"HostAwaitRetrieval" [],
  atomic n%"HostRetrieve" [n%"AR"], atomic n%"HostReport" [n%"AR", n%"text"], atomic n%"HostTakeReport" [n%"AR"],
  atomic n%"HostMonotonicNow" [], atomic n%"HostTimeAfter" [n%"milliseconds"], atomic n%"HostSleepUntil" [n%"time"]]

/-- The test host as a program: to be linked with an edition of ECMA-262. `loadAs` says how it loads a file that is imported with a type, `loading` is what loads a module, and `more` are
the last steps of `defineGlobalProperties`. -/
def programWith (loadAs : Alg) (loading : List Alg := [loadModule]) (more : List Step := []) : Program where
  algs := .ofEntries (([print, createRealm, detachArrayBuffer, evalScript, gc, callIsHTMLDDA, agentStart, agentBroadcast,
    agentGetReport, agentSleep, agentMonotonicNow, agentReceiveBroadcast, agentReport, agentLeaving, readFile, loadAs,
    newRealm, runScript, parse, loadMain, linkMain, evaluateMain, runJob, runTasks, runAgent] ++ loading ++ atoms).map fun a => (a.id, a))
  fills := [defineGlobalProperties more, requiresGlobalObject, requiresGlobalThis, loadImportedModule,
    supportedImportAttributes, enqueuePromiseJob, enqueueCleanupJob]

/-- The test host of an edition alone. -/
def program : Program := programWith loadAs

/-- The test host of a program with the proposals, Import Text and Source Phase Imports among them. -/
def programOfLaterTexts : Program :=
  let host := programWith loadAsWithText [loadModuleOfFile, loadModuleOrSource, moduleWithSource, moduleSourceKind] [defineAbstractModuleSource]
  { host with
    schemas := .ofEntries [(moduleWithSourceSchema.id, moduleWithSourceSchema)]
    fills := host.fills ++ [moduleOfSource] }

end Host.Test
