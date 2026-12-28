import Ecma.Lower.Table
import Ecma.Notation.Program

/-!
# The test host's algorithms

What test262 asks of its host (INTERPRETING.md, "Host-Defined Functions"), and how a host runs scripts
and jobs, as algorithms in the notation: everything with more than one step is run by the machine
(spec 011 FR12). They call the host's atomic operations, which are declared here without steps:
`HostPrint`, `HostHasJob`, `HostTakeJob`, `HostReportError`, `HostCollectGarbage`, `HostResolveSpecifier`,
`HostStartRead` and `HostFinishRead`.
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
  .perform 1 (.call n%"HostCollectGarbage" []),
  .return_ 2 undef]

/-- “**`IsHTMLDDA`** … an object that: has an [[IsHTMLDDA]] internal slot, and when called with no arguments or with
the first argument `""` (an empty string) returns `null`.” The slot is given in `newIsHTMLDDA`. -/
def callIsHTMLDDA : Alg := function n%"$262.IsHTMLDDA" [] [.return_ 1 (.lit .null)]

/-- “**`agent`** - an ordinary object with the following properties”, which run scripts in other agents. There is only
one agent here so far, so this getter stops with its name (spec 004 FR17). -/
def agent : Alg := { function n%"$262.agent" [] [] with body := .untranscribed }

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

/-- A property of `$262`. -/
def defineOn262 (p : StepPath) (name : Utf16) (value : Expr) : Step :=
  .perform p <| .mustBeNormal <| .call n%"CreateDataPropertyOrThrow" [var n%"$262", .lit (.string name), value]

/-- An accessor property of `$262`. -/
def defineGetterOn262 (p : StepPath) (name : Utf16) (getter : Alg) : Step :=
  .perform p <| .mustBeNormal <| .call n%"DefinePropertyOrThrow" [var n%"$262", .lit (.string name),
    .record n%"Property Descriptor" [n%"Get", n%"Set", n%"Enumerable", n%"Configurable"]
      [newFunction getter name, undef, .lit (.bool true), .lit (.bool true)]]

/-- What the host keeps in a realm's [[HostDefined]] field: [[Base]], the path of the script or module that
the realm runs, and [[Modules]], the modules it has loaded: Records with the fields [[Path]], [[Type]] and
[[Module]]. -/
def newHostDefined : Expr := .record n%"Record" [n%"Base", n%"Modules"] [undef, .list []]

/-- "Create any host-defined global object properties on _realm_.[[GlobalObject]]." (§9.3.1, step 17) The
realm's [[HostDefined]] field starts here too: this is the first host-defined operation that runs in it. -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  defineGlobal 1 u%"print" (newFunction print u%"print"),
  .let_ 2 n%"$262" (.call n%"OrdinaryObjectCreate"
    [.lit (.intrinsic n%"Object.prototype")]),
  defineOn262 3 u%"createRealm" (newFunction createRealm u%"createRealm"),
  defineOn262 4 u%"detachArrayBuffer" (newFunction detachArrayBuffer u%"detachArrayBuffer"),
  defineOn262 5 u%"evalScript" (newFunction evalScript u%"evalScript"),
  defineOn262 6 u%"gc" (newFunction gc u%"gc"),
  defineOn262 7 u%"IsHTMLDDA" newIsHTMLDDA,
  defineOn262 8 u%"global" (var n%"global"),
  defineGetterOn262 9 u%"agent" agent,
  defineGlobal 10 u%"$262" (var n%"$262"),
  .set 11 (.field realm n%"HostDefined") newHostDefined,
  .return_ 12 unused]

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
    -- "If _moduleRequest_.[[Attributes]] has an entry … *"json"*, … _result_ must either be the Completion
    -- Record returned by an invocation of ParseJSONModule or a throw completion." (§16.2.1.10)
    .if_ 0x0901 (.is (var n%"type") (.lit (.string u%"json"))) [] [.throw_ 0x090101 n%"TypeError"],
    .let_ 0x0902 n%"text" (.returnIfAbrupt (.call n%"TestHost.ReadFile" [var n%"path"])),
    .let_ 0x0903 n%"module" (.returnIfAbrupt (.call n%"ParseJSONModule" [var n%"text"]))],
  .act 10 .append [loaded (var n%"path") (var n%"type") (var n%"module"), var n%"modules"],
  .return_ 11 (var n%"module")]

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

/-- Runs the jobs in the order they were enqueued, until there are none (§9.5): "At some future point in
time, when there is no running context in the agent for which the job is scheduled and that agent's
execution context stack is empty, the implementation must: Push an execution context onto the execution
context stack; … Call the Abstract Closure; … Pop the previously-pushed execution context from the
execution context stack." -/
def runJobs : Alg := operation n%"TestHost.RunJobs" [] [
  .while_ 1 (.is (.call n%"HostHasJob" []) (.lit (.bool true))) [
    .let_ 0x0101 n%"next" (.call n%"HostTakeJob" []),
    .let_ 0x0102 n%"context" (.prim .newContext []),
    .act 0x0103 .setComponent [var n%"context", .lit (.enum n%"Function"), .lit .null],
    .act 0x0104 .setComponent [var n%"context", .lit (.enum n%"Realm"), .field (var n%"next") n%"Realm"],
    .act 0x0105 .setComponent [var n%"context", .lit (.enum n%"ScriptOrModule"), .lit .null],
    .act 0x0106 .pushContext [var n%"context"],
    .let_ 0x0107 n%"result" (.call n%"Completion" [.apply (.field (var n%"next") n%"Job") []]),
    .act 0x0108 .removeContext [var n%"context"],
    .if_ 0x0109 (.isA (var n%"result") (.completion .abrupt .any)) [
      .perform 0x010901 (.call n%"HostReportError" [.field (var n%"result") n%"Value"])] []],
  .return_ 2 unused]

/-- The test host as a program: to be linked with an edition of ECMA-262. -/
def program : Program where
  algs := .ofEntries ([print, createRealm, detachArrayBuffer, evalScript, gc, callIsHTMLDDA, agent, readFile,
    loadModule, newRealm, runScript, loadMain, linkMain, evaluateMain, runJobs,
    atomic n%"HostPrint" [n%"text"], atomic n%"HostHasJob" [], atomic n%"HostTakeJob" [],
    atomic n%"HostReportError" [n%"error"], atomic n%"HostCollectGarbage" [],
    atomic n%"HostResolveSpecifier" [n%"base", n%"specifier"], atomic n%"HostStartRead" [n%"path"],
    atomic n%"HostFinishRead" [n%"read"]].map fun a => (a.id, a))
  fills := [defineGlobalProperties, requiresGlobalObject, requiresGlobalThis, loadImportedModule,
    supportedImportAttributes]

end Host.Test
