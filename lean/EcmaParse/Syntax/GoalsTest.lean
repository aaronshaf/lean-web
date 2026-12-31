import EcmaParse.Syntax.Goals

/-!
# Cases for finding the goal symbols that a program parses with

A small program that has one of them in each place where a program can.
-/

namespace EcmaParse.GoalsTest
open Ecma Ecma.Notation

def goal (nt : Name) (args : Nat := 0) : Expr := .lit (.goal nt args)
def nonterminal (nt : Name) : Expr := .lit (.nonterminal nt)
def parse (nt : Name) : Expr := .call n%"ParseText" [.var n%"text", nonterminal nt]

def alg (id : Name) (body : Body) : Alg := { id, clause := id, params := [], body }

/-- In the steps of an operation: of its own, behind a name, in a List that a call passes on, in a loop, in a condition, in a closure, and by the text of a function. -/
def steps : List Step := [
  .let_ 1 n%"node" (parse n%"InAStep"),
  .let_ 2 n%"goal" (nonterminal n%"BehindAName"),
  .perform 3 (.call n%"ParseOneOf" [.list [nonterminal n%"FirstOfAList", nonterminal n%"SecondOfAList"], .var n%"text"]),
  .while_ 4 (.is (parse n%"InALoop") (goal n%"WithArguments" 3)) [
    .return_ 5 (.closure false [] [] [.return_ 6 (parse n%"InAClosure")])],
  .perform 7 (.prim .nativeFunctionSource [.var n%"function"]),
  .return_ 8 (.call n%"SomethingElse" [nonterminal n%"NotAGoal"])]

def program : Program where
  algs := .node n%"Steps" (alg n%"Steps" (.steps steps))
    (.node n%"Default" (alg n%"Default" (.hostDefault [.return_ 1 (parse n%"InADefault")])) .leaf .leaf) .leaf
  fills := [alg n%"Fill" (.steps [.return_ 1 (parse n%"InAFill")])]
  sdos := .node n%"Value" {
    id := n%"Value", clause := n%"Value"
    rules := .node n%"A.1" [{ alg := alg n%"Value@A.1" (.steps [.return_ 1 (parse n%"InARule")]) }] .leaf .leaf
    otherwise := some (alg n%"Value@" (.steps [.return_ 1 (parse n%"Otherwise")])) } .leaf .leaf
  earlyErrors := .node n%"A.1" [{ clause := n%"A", rules := [.syntaxErrorIf (.is (parse n%"InAnError") (.lit .null)),
    .when (.is (parse n%"InACondition") (.lit .null)) (.mustCover (goal n%"Covered") n%"Covered")] }] .leaf .leaf

/-- Every goal symbol of the program. -/
def goals : List (Name × Nat) := [
  (n%"InAStep", 0), (n%"BehindAName", 0), (n%"FirstOfAList", 0), (n%"SecondOfAList", 0), (n%"InALoop", 0), (n%"WithArguments", 3),
  (n%"InAClosure", 0), (n%"PropertyName", 0), (n%"InADefault", 0), (n%"InAFill", 0), (n%"InARule", 0), (n%"Otherwise", 0), (n%"InAnError", 0),
  (n%"InACondition", 0), (n%"Covered", 0)]

/-- spec 015 FR9: the goal symbols that a program parses with are found wherever they stand, and a nonterminal that is an argument of
something else is none. Those that are known already are left out. -/
theorem goals_are_found_wherever_they_stand :
    (Goals.others [] program).length = goals.length ∧ goals.all (Goals.others [] program).contains = true ∧
      Goals.others goals program = [] := by decide +kernel

/-- spec 015 FR9: what is asked of a program's goal symbols is asked of each of those: without any one of them it does not hold. -/
theorem every_goal_is_asked_about :
    let holds (known : List (Name × Nat)) := let known (nt : Name) (args : Nat) := known.contains (nt, args)
      Goals.algs known program && Goals.sdos known program && Goals.rules known program
    holds goals = true ∧ (goals.all fun g => !holds (goals.erase g)) = true := by decide +kernel

end EcmaParse.GoalsTest
