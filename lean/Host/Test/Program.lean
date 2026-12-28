import Ecma.Lower.Table
import Ecma.Notation.Program

/-!
# The test host's algorithms

What test262 asks of its host (INTERPRETING.md, "Host-Defined Functions"), and how a host runs scripts
and jobs, as algorithms in the notation: everything with more than one step is run by the machine
(spec 011 FR12). They call the host's atomic operations, which are declared here without steps:
`HostPrint`, `HostHasJob`, `HostTakeJob`, `HostReportError` and `HostCollectGarbage`.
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
ECMAScript script according to the following algorithm": steps 2 to 6 are the document's. -/
def evalScript : Alg := function n%"$262.evalScript" [n%"sourceText"] [
  .let_ 1 n%"source" (.returnIfAbrupt (.call n%"ToString" [var n%"sourceText"])),
  .let_ 2 n%"realm" realm,
  .let_ 3 n%"s" (.call n%"ParseScript"
    [.call n%"StringToCodePoints" [var n%"source"], var n%"realm", undef]),
  .if_ 4 (.isA (var n%"s") (.kind .list)) [
    .let_ 0x0401 n%"error" (.prim .first [var n%"s"]),
    .return_ 0x0402 (.returnIfAbrupt (.call n%"ThrowCompletion" [var n%"error"]))] [],
  .let_ 5 n%"status" (.call n%"Completion" [.call n%"ScriptEvaluation" [var n%"s"]]),
  .return_ 6 (.returnIfAbrupt (var n%"status"))]

/-- "**`gc`** - a function that wraps the host's garbage collection invocation mechanism" -/
def gc : Alg := function n%"$262.gc" [] [
  .perform 1 (.call n%"HostCollectGarbage" []),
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

/-- A property of `$262`. -/
def defineOn262 (p : StepPath) (name : Utf16) (value : Expr) : Step :=
  .perform p <| .mustBeNormal <| .call n%"CreateDataPropertyOrThrow" [var n%"$262", .lit (.string name), value]

/-- "Create any host-defined global object properties on _realm_.[[GlobalObject]]." (§9.3.1, step 17) -/
def defineGlobalProperties : Alg := operation n%"HostDefineGlobalProperties" [n%"global"] [
  defineGlobal 1 u%"print" (newFunction print u%"print"),
  .let_ 2 n%"$262" (.call n%"OrdinaryObjectCreate"
    [.field (.field realm n%"Intrinsics") n%"%Object.prototype%"]),
  defineOn262 3 u%"createRealm" (newFunction createRealm u%"createRealm"),
  defineOn262 4 u%"detachArrayBuffer" (newFunction detachArrayBuffer u%"detachArrayBuffer"),
  defineOn262 5 u%"evalScript" (newFunction evalScript u%"evalScript"),
  defineOn262 6 u%"gc" (newFunction gc u%"gc"),
  defineOn262 7 u%"global" (var n%"global"),
  defineGlobal 8 u%"$262" (var n%"$262"),
  .return_ 9 unused]

/-- "If the host requires use of an exotic object to serve as _realm_'s global object" (§9.3.1, step 10):
this one does not. -/
def requiresGlobalObject : Alg := operation n%"HostRequiresGlobalObject" [n%"realm"] [
  .return_ 1 (.lit (.bool false))]

/-- "If the host requires that the `this` binding in _realm_'s global scope return an object other than
the global object" (§9.3.1, step 12): this one does not. -/
def requiresGlobalThis : Alg := operation n%"HostRequiresGlobalThis" [n%"realm"] [
  .return_ 1 (.lit (.bool false))]

/-! ## Running -/

/-- A new realm; the value is its execution context, which is on no stack: scripts and jobs of the realm
start from it. -/
def newRealm : Alg := operation n%"TestHost.NewRealm" [] (completion := true) [
  .perform 1 (.returnIfAbrupt (.call n%"InitializeHostDefinedRealm" [])),
  .let_ 2 n%"context" running,
  .act 3 .removeContext [var n%"context"],
  .return_ 4 (var n%"context")]

/-- Runs a script in the realm of an execution context that `newRealm` gave. The value is the script's
completion, or, when the source text is not a script, the List of the errors found in it. -/
def runScript : Alg := operation n%"TestHost.RunScript" [n%"context", n%"sourceText"] [
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"script" (.call n%"ParseScript" [var n%"sourceText", realm, undef]),
  .if_ 3 (.isA (var n%"script") (.kind .list)) [
    .act 0x0301 .removeContext [var n%"context"],
    .return_ 0x0302 (var n%"script")] [],
  .let_ 4 n%"result" (.call n%"Completion" [.call n%"ScriptEvaluation" [var n%"script"]]),
  .act 5 .removeContext [var n%"context"],
  .return_ 6 (var n%"result")]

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
  algs := .ofEntries ([print, createRealm, detachArrayBuffer, evalScript, gc, newRealm, runScript, runJobs,
    atomic n%"HostPrint" [n%"text"], atomic n%"HostHasJob" [], atomic n%"HostTakeJob" [],
    atomic n%"HostReportError" [n%"error"], atomic n%"HostCollectGarbage" []].map fun a => (a.id, a))
  fills := [defineGlobalProperties, requiresGlobalObject, requiresGlobalThis]

end Host.Test
