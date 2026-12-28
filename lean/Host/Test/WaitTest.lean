import Ecma.Gen.Es2026.Clauses.Agents
import Ecma.Gen.Es2026.Clauses.AtomicsObject
import Ecma.Meta.Decide
import Host.Test.AgentTest

/-!
# An agent that waits, with the steps of ES2026

The kernel runs §25.4.3's steps for a waiting agent and for the one that wakes it, on the test host.
-/

namespace Host.Test.WaitTest
open Ecma Ecma.Notation Host.Test.AgentTest

/-- What DoWait does with a Waiter Record: the agent suspends itself until 10 milliseconds or a notification, and reports the
[[Result]]. It reports "listed" as well when the record is still in the List of waiters. `before` comes first. -/
def waiting (before : List Notation.Step) : List Notation.Step := [
  .let_ 1 n%"WL" (.call n%"#waiterList" [.record n%"Shared Data Block" [] [], .lit (.math 0 1)]),
  .let_ 2 n%"W" (.record n%"Waiter Record" [n%"AgentSignifier", n%"PromiseCapability", n%"TimeoutTime", n%"Result"]
    [.call n%"AgentSignifier" [], .lit (.enum n%"blocking"), .lit (.math 10 1), text u%"ok"]),
  perform 3 n%"EnterCriticalSection" [var n%"WL"],
  perform 4 n%"AddWaiter" [var n%"WL", var n%"W"]] ++ before ++ [
  perform 5 n%"SuspendThisAgent" [var n%"WL", var n%"W"],
  perform 6 n%"LeaveCriticalSection" [var n%"WL"],
  perform 7 n%"HostReport" [agentRecord, .field (var n%"W") n%"Result"],
  .if_ 8 (.contains (.field (var n%"WL") n%"Waiters") (var n%"W")) [
    perform 0x0801 n%"HostReport" [agentRecord, text u%"listed"]] [],
  .return_ 9 unused]

/-- What `Atomics.notify` does: another agent takes the waiter out of the List and wakes it. -/
def notifying : List Notation.Step := [
  perform 1 n%"EnterCriticalSection" [var n%"x"],
  .let_ 2 n%"S" (.call n%"RemoveWaiters" [var n%"x", .lit (.infinity false)]),
  .forEach 3 n%"W" (var n%"S") [perform 0x0301 n%"NotifyWaiter" [var n%"x", var n%"W"]],
  perform 4 n%"LeaveCriticalSection" [var n%"x"],
  .return_ 5 unused]

def algorithms : List Alg := [
  Ecma.Gen.Es2026.«SuspendThisAgent», Ecma.Gen.Es2026.«EnterCriticalSection», Ecma.Gen.Es2026.«LeaveCriticalSection»,
  Ecma.Gen.Es2026.«AddWaiter», Ecma.Gen.Es2026.«RemoveWaiter», Ecma.Gen.Es2026.«RemoveWaiters», Ecma.Gen.Es2026.«NotifyWaiter»,
  Ecma.Gen.Es2026.«AgentCanSuspend», Ecma.Gen.Es2026.«AgentSignifier»]

def programOf (main : List Notation.Step) : Machine.Program :=
  lower {
    algs := .ofEntries ((operation n%"Main" [] main :: operation n%"TestHost.RunAgent" [n%"x", n%"y"] notifying ::
      algorithms ++ atoms).map fun a => (a.id, a)) }
    { parse := fun _ _ _ _ => .error .limit }

/-- What the agent reports when nobody wakes it and its time is up. -/
def alone : Option (List (List Nat)) :=
  let P := programOf (waiting [])
  match Machine.start P (environment M).toOps n%"Main" [] {} with
  | .ok c => match Machine.run 200 P (environment M).toOps c [.now 10000000] with
    | .done _ c _ => c.host.reports.mapM fun
      | ⟨.str s, _⟩ => some (M.strUnits s)
      | _ => none
    | _ => none
  | .error _ => none

/-- spec 010 FR7, spec 013 FR6 (§25.4.3.11, `atomics-wait-timeout`): an agent whose time is up has the result "timed-out", and is not
in the List of waiters any more, so nobody notifies it and it can wait again. ES2026 has no step for either. One that is
woken has the result "ok". -/
theorem a_wait_says_how_it_ended :
    alone = some [u%"timed-out".units] ∧
    reports (programOf (waiting [perform 0x0400 n%"HostStartAgent" [agentRecord, var n%"WL", undef]])) [0, 1] = some [u%"ok".units] := by
  kernel_decides

end Host.Test.WaitTest
