import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model

/-!
# Tests of the machine

Small programs, written in the notation, lowered and run on the exact model by the kernel (spec 011 FR14).
-/

namespace EcmaEngine.Test

open Ecma Ecma.Notation Ecma.Machine

/-! ## A program and a host -/

def alg (id : Name) (params : List Name) (body : List Notation.Step) : Alg :=
  { id, clause := n%"test", params := params.map fun x => { name := x }, body := .steps body }

def var (x : Name) : Expr := .var x
def num (n : Int) : Expr := .lit (.math n 1)
def none_ : Expr := .lit .undefined

/-- Sum of the numbers from 1 to _n_, in a loop. -/
def sum : Alg := alg n%"Sum" [n%"n"] [
  .let_ 1 n%"total" (num 0),
  .let_ 2 n%"i" (num 0),
  .while_ 3 (.compare .lt (var n%"i") (var n%"n")) [
    .set 0x0301 (var n%"i") (.prim .add [var n%"i", num 1]),
    .set 0x0302 (var n%"total") (.prim .add [var n%"total", var n%"i"])],
  .return_ 4 (var n%"total")]

/-- Factorial, by calls. -/
def factorial : Alg := alg n%"Factorial" [n%"n"] [
  .if_ 1 (.compare .eq (var n%"n") (num 0)) [.return_ 0x0100 (num 1)] [],
  .return_ 2 (.prim .mul [var n%"n", .call n%"Factorial" [.prim .sub [var n%"n", num 1]]])]

def forever : Alg := alg n%"Forever" [] [.repeat_ 1 [.note 2]]

def wrong : Alg := alg n%"Wrong" [] [.note 1, .assert 2 (.is (num 1) (num 2)), .return_ 3 none_]

/-- “Let _r_ be HostAsk(_x_). Return _r_ + 1.” -/
def ask : Alg := alg n%"Ask" [n%"x"] [
  .let_ 1 n%"r" (.call n%"HostAsk" [var n%"x"]),
  .return_ 2 (.prim .add [var n%"r", num 1])]

/-- A program whose [[Call]] calls itself, one execution context deeper each time (§10.2.1). -/
def recurse : Alg := alg n%"Recurse" [n%"O", n%"thisArgument", n%"argumentsList"] [
  .let_ 1 n%"calleeContext" (.prim .newContext []),
  .set 2 (.prim .component [var n%"calleeContext", .lit (.enum n%"Realm")]) (.prim .currentRealm []),
  .act 3 .pushContext [var n%"calleeContext"],
  .let_ 4 n%"result" (.internalMethod (var n%"O") n%"Call" [none_, .list []]),
  .act 5 .removeContext [var n%"calleeContext"],
  .return_ 6 (var n%"result")]

def recurseMain : Alg := alg n%"RecurseMain" [] [
  .let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")]),
  .set 2 (.field (var n%"realm") n%"Intrinsics") (.prim .newRecord [.lit (.enum n%"Record")]),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"RangeError.prototype") (.lit .null),
  .let_ 4 n%"context" (.prim .newContext []),
  .set 5 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
  .act 6 .pushContext [var n%"context"],
  .let_ 7 n%"O" (.prim .newObject [.list []]),
  .act 8 .setInternalMethod [var n%"O", .lit (.enum n%"Call"), .lit (.algorithm n%"Recurse")],
  .return_ 9 (.internalMethod (var n%"O") n%"Call" [none_, .list []])]

def program : Machine.Program :=
  lower {
    algs := .ofEntries ([sum, factorial, forever, wrong, ask, recurse, recurseMain,
      { id := n%"HostAsk", clause := n%"test", params := [{ name := n%"x" }], body := .hostDefined }].map
        fun a => (a.id, a)) }
    { parse := fun _ _ _ _ => .error .limit }

/-- A host whose only operation adds a choice to its argument and counts how often it was asked. -/
def host (p : Profile) : HostOps (model p) where
  State := Nat
  Choice := Nat
  op := fun alg args _ σ asked => match Nat.beq alg n%"HostAsk", args with
    | true, [.math (.int n)] => .choose fun c => match Nat.ble c 9 with
      | true => some (.math (.int (n + c)), σ, asked + 1)
      | false => none
    | _, _ => .stop (.unsupported alg)

/-- What a run ends with, without its configuration. -/
inductive Outcome where
  | returns (n : Int) (steps : Nat) (asked : Nat)
  | throws (steps : Nat)
  | other (steps : Nat)
  | stops (why : Stop)
  | needsChoice
  | outOfSteps
deriving DecidableEq, Repr

def outcome (budget : Nat) (main : Name) (args : List Int) (choices : List Nat := [])
    (p : Profile := .v8) : Outcome :=
  match start program (host p) main (args.map fun n => .math (.int n)) (0 : Nat) with
  | .error why => .stops why
  | .ok c => match run budget program (host p) c choices with
    | .done (.math (.int n)) c _ => .returns n c.steps c.host
    | .done (.completion t _ _) c _ => match Nat.beq t n%"throw" with
      | true => .throws c.steps
      | false => .other c.steps
    | .done _ c _ => .other c.steps
    | .stop why _ _ => .stops why
    | .needsChoice _ => .needsChoice
    | .outOfSteps _ _ => .outOfSteps

/-! ## Tests -/

/-- spec 011 FR14: the kernel runs a small program to its result. -/
theorem Kernel.runs_small : outcome 1000 n%"Sum" [10] = .returns 55 44 0 := by decide +kernel

/-- spec 011 FR5, FR14: calls and returns. -/
example : outcome 1000 n%"Factorial" [10] = .returns 3628800 32 0 := by decide +kernel

/-- spec 011 FR5 (`run_reports_out_of_steps`): a program that never ends uses up any budget. -/
example : outcome 200 n%"Forever" [] = .outOfSteps := by decide +kernel

/-- spec 011 FR5: a budget one step too small, and one that is enough. -/
example : outcome 43 n%"Sum" [10] = .outOfSteps ∧ outcome 44 n%"Sum" [10] = .returns 55 44 0 := by
  decide +kernel

/-- spec 011 FR9 (`machine_stops_on_failed_assert`): the stop names the algorithm and its step. -/
example : outcome 100 n%"Wrong" [] = .stops (.assertionFailed n%"Wrong" 2) := by decide +kernel

/-- spec 011 FR12 (`host_defined_calls_go_through_op`): an algorithm without steps is one call of the host's
operation, which takes a choice and changes the host's state. -/
example : outcome 100 n%"Ask" [5] [7] = .returns 13 2 1 := by decide +kernel

/-- spec 011 FR12, spec 014 FR3: a choice the operation does not allow, and one that is missing. -/
example : outcome 100 n%"Ask" [5] [10] = .stops .invalidChoice ∧ outcome 100 n%"Ask" [5] = .needsChoice := by
  decide +kernel

/-- The profile with room for `n` execution contexts. -/
def shallow (n : Nat) : Profile := { Profile.v8 with limits := { Profile.v8.limits with callDepth := n } }

/-- spec 011 FR8 (`limits_are_profile_parameters`): the call that does not fit in the execution context
stack throws a *RangeError*, and how many fit is up to the profile. -/
example : outcome 1000 n%"RecurseMain" [] (p := shallow 3) = .throws 22 ∧
    outcome 1000 n%"RecurseMain" [] (p := shallow 5) = .throws 34 := by
  decide +kernel

/-- spec 004 FR17: an algorithm the program does not have. -/
example : outcome 100 n%"Missing" [] = .stops (.unsupported n%"Missing") := by decide +kernel

end EcmaEngine.Test
