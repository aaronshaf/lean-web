import Ecma.Lower.Program
import EcmaEngine.Model
import Host.Test.Laws
import Host.Test.Program

/-!
# Runs of two agents

Small programs in the notation that run on the exact model with the test host, by the kernel.
-/

namespace Host.Test.AgentTest
open Ecma Ecma.Notation

def text (s : Utf16) : Expr := .lit (.string s)
def perform (p : StepPath) (f : Name) (args : List Expr) : Notation.Step := .perform p (.call f args)

/-- A program with a main algorithm, and the one that the agent runs which it starts. -/
def programOf (main agent : List Notation.Step) : Machine.Program :=
  lower {
    algs := .ofEntries ((operation n%"Main" [] main :: operation n%"TestHost.RunAgent" [n%"x", n%"y"] agent :: atoms).map
      fun a => (a.id, a)) }
    { parse := fun _ _ _ _ => .error .limit }

abbrev M : Model := EcmaEngine.model .test262

/-- At every step, the first agent of `order` goes on that needs no other choice, for at most `budget` steps. -/
def runBy (P : Machine.Program) (order : List Nat) :
    (budget : Nat) → Cluster (environment M).toOps → Cluster (environment M).toOps
  | 0, C => C
  | n + 1, C =>
    let next := order.findSome? fun k => match Cluster.step P (agents M) C k with
      | some (.next C) => some C
      | _ => none
    match next with
    | some C => runBy P order n C
    | none => C

/-- What the agents have reported when none of them can go on, by the order in which they go first. -/
def reports (P : Machine.Program) (order : List Nat) : Option (List (List Nat)) :=
  match Machine.start P (environment M).toOps n%"Main" [] {} with
  | .ok c => (runBy P order 200 (.ofConfig c)).host.reports.mapM fun
    | ⟨.str s, _⟩ => some (M.strUnits s)
    | _ => none
  | .error _ => none

/-- Both agents report. -/
def race : Machine.Program := programOf
  [perform 1 n%"HostStartAgent" [agentRecord, text u%"b", undef], perform 2 n%"HostReport" [agentRecord, text u%"a"], .return_ 3 unused]
  [perform 1 n%"HostReport" [agentRecord, var n%"x"], .return_ 2 unused]

/-- spec 013 FR6, spec 014 FR3: which agent takes each step is a choice, and what a run does depends on it. -/
theorem interleaving_cases :
    reports race [0, 1] = some [[0x61], [0x62]] ∧ reports race [1, 0] = some [[0x62], [0x61]] := by
  decide +kernel

/-- How a run of `race` with these choices ends: with a choice that is not allowed, for want of one, or with the number of
steps that its budget is. -/
def endOf (budget : Nat) (choices : List Choice) : String :=
  match Machine.start race (environment M).toOps n%"Main" [] {} with
  | .ok c => match Cluster.run budget race (agents M) (.ofConfig c) choices with
    | .stop .invalidChoice .. => "not allowed"
    | .needsChoice _ => "needs one"
    | .outOfSteps C _ => if Nat.beq C.steps budget then "out of steps" else "other"
    | _ => "other"
  | .error _ => "other"

/-- spec 014 FR15, spec 014 FR3: every step takes a choice that names an agent which is there. The first agent starts the
second with its first step. -/
theorem every_step_names_its_agent :
    [endOf 1 [], endOf 1 [.now 0], endOf 1 [.interleave 1], endOf 1 [.interleave 0], endOf 2 [.interleave 0, .interleave 1],
      endOf 2 [.interleave 0, .interleave 2]] =
    ["needs one", "not allowed", "not allowed", "out of steps", "out of steps", "not allowed"] := by
  decide +kernel

/-- The first agent starts another one while it is in a critical section, leaves it and suspends itself, without an end. The
other one wakes it in the same critical section. -/
def meeting : Machine.Program := programOf
  [.let_ 1 n%"WL" (.call n%"#waiterList" [.record n%"Shared Data Block" [] [], .lit (.math 0 1)]),
    perform 2 n%"#enterCriticalSection" [var n%"WL"],
    perform 3 n%"HostStartAgent" [agentRecord, var n%"WL", undef],
    perform 4 n%"HostReport" [agentRecord, text u%"a"],
    perform 5 n%"#leaveCriticalSection" [var n%"WL"],
    perform 6 n%"#suspendAgent" [.lit (.infinity false)],
    perform 7 n%"#enterCriticalSection" [var n%"WL"],
    perform 8 n%"HostReport" [agentRecord, text u%"c"],
    .return_ 9 unused]
  [perform 1 n%"#enterCriticalSection" [var n%"x"],
    perform 2 n%"HostReport" [agentRecord, text u%"b"],
    perform 3 n%"#wakeAgent" [.lit (.enum 0)],
    perform 4 n%"#leaveCriticalSection" [var n%"x"],
    .return_ 5 unused]

/-- spec 013 FR6, §25.4.3.6, §25.4.3.11: an agent enters a critical section only when no other one is in it, and a suspended
agent goes on when it is woken, whichever of the two goes first. -/
theorem waiting_cases :
    reports meeting [0, 1] = some [[0x61], [0x62], [0x63]] ∧ reports meeting [1, 0] = some [[0x61], [0x62], [0x63]] := by
  decide +kernel

end Host.Test.AgentTest
