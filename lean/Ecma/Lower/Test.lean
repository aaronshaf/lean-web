import Ecma.Lower.Program

/-!
# Tests of lowering

One case per shorthand of §5.2 (spec 011 FR4): the code an algorithm becomes, spelled out. The meaning of the
code is tested by running it (`EcmaEngine.Test`).
-/

namespace Ecma.Lower.Test

open Notation Machine

/-- The instructions of an algorithm with the parameters `x` and `y`, in locals 0 and 1. -/
def code (body : List Step) (wrap : Bool := false) : List (StepPath × Instr) :=
  match lowerBody n%"Test" false [.alias n%"x", .alias n%"y"] [.required, .required]
      [{ name := n%"x" }, { name := n%"y" }] wrap body with
  | p :: _ => p.code.toList.map fun l => (l.at, l.instr)
  | [] => []

def x : Expr := .var n%"x"
def y : Expr := .var n%"y"

/-- spec 011 FR4 (`lower_shorthands`): `? F(x)` is a call, then `ReturnIfAbrupt` (§5.2.4.3). -/
example : code [.let_ 1 n%"r" (.returnIfAbrupt (.call n%"F" [x])), .return_ 2 (.var n%"r")] =
    [(1, .call 3 (.alg n%"F") [.var 0]), (1, .returnIfAbrupt 2 (.var 3)), (2, .ret (.var 2))] := rfl

/-- spec 011 FR4 (`lower_shorthands`): `! F(x)` asserts a normal completion (§5.2.4.3). -/
example : code [.perform 1 (.mustBeNormal (.call n%"F" [x]))] =
    [(1, .call 2 (.alg n%"F") [.var 0]), (1, .mustBeNormal 2 (.var 2))] := rfl

/-- spec 011 FR4 (`lower_shorthands`): "Throw a *TypeError* exception" returns a throw completion
(§5.2.4.2). -/
example : code [.throw_ 1 n%"TypeError"] =
    [(1, .ret (completionOf n%"throw" (.prim .newError [.lit (.enum n%"TypeError")])))] := rfl

/-- spec 011 FR4 (`lower_shorthands`): a returned value is passed to NormalCompletion in an algorithm that
returns Completion Records (§5.2.4.4). -/
example : code (wrap := true) [.return_ 1 x] = [(1, .ret (completionOf n%"normal" (.var 0)))] := rfl

/-- spec 011 FR4 (`lower_shorthands`): it is not when the step marks it as a Completion Record (§5.2.4.4). -/
example : code (wrap := true) [.return_ 1 (.call n%"Completion" [x])] =
    [(1, .call 2 (.alg n%"Completion") [.var 0]), (1, .ret (.var 2))] := rfl

/-- spec 011 FR4 (`lower_shorthands`): `Return ? F(x)` returns an abrupt completion as it is and passes the
value of a normal one to NormalCompletion (§5.2.4.4, the note on `?`). -/
example : code (wrap := true) [.return_ 1 (.returnIfAbrupt (.call n%"F" [x]))] =
    [(1, .call 2 (.alg n%"F") [.var 0]), (1, .returnIfAbrupt 2 (.var 2)),
      (1, .ret (completionOf n%"normal" (.var 2)))] := rfl

/-- spec 011 FR4: nested calls go left to right, inside out, and what is on the left of a call is read before
it (§5.2, Evaluation Order). -/
example : code [.return_ 1 (.call n%"F" [.field x n%"A", .call n%"G" [y], y])] =
    [(1, .eval 3 (.field (.var 0) n%"A")), (1, .call 2 (.alg n%"G") [.var 1]),
      (1, .call 4 (.alg n%"F") [.var 3, .var 2, .var 1]), (1, .ret (.var 4))] := rfl

/-- spec 011 FR4: "If …, then … Else, …" -/
example : code [.if_ 1 (.is x y) [.return_ 2 x] [.return_ 3 y]] =
    [(1, .branch (.is (.var 0) (.var 1)) 2), (2, .ret (.var 0)), (1, .jump 1), (3, .ret (.var 1))] := rfl

/-- spec 011 FR4: the right side of `and` is evaluated only when the left side holds. -/
example : code [.assert 1 (.and [.is x y, .is (.call n%"F" [x]) y])] =
    [(1, .branch (.is (.var 0) (.var 1)) 6), (1, .call 2 (.alg n%"F") [.var 0]),
      (1, .branch (.is (.var 2) (.var 1)) 2), (1, .eval 3 (.lit (.bool true))), (1, .jump 1),
      (1, .eval 3 (.lit (.bool false))), (1, .jump 1), (1, .eval 3 (.lit (.bool false))),
      (1, .assert (.is (.var 3) (.lit (.bool true))))] := rfl

/-- spec 011 FR4: "For each element _e_ of _x_, do", with a `Break` and a `Continue` of the web standards. -/
example : code [.forEach 1 n%"e" x [.if_ 2 (.is y (.var n%"e")) [.break_ 3] [.continue_ 4], .note 5]] =
    [(1, .eval 3 (.elements (.var 0))), (1, .next 2 3 5), (2, .branch (.is (.var 1) (.var 2)) 2),
      (3, .jump 3), (2, .jump 1), (4, .jump 0), (1, .loop 5)] := rfl

/-- spec 011 FR4: "Repeat, while" tests the condition before each round. -/
example : code [.while_ 1 (.is x y) [.set 2 x y]] =
    [(1, .branch (.is (.var 0) (.var 1)) 2), (2, .eval 0 (.var 1)), (1, .loop 2)] := rfl

/-- spec 011 FR4: an Abstract Closure is an algorithm that takes what it captures first (§6.2.8). -/
example : (lowerBody n%"Test" false [.alias n%"x"] [.required] [{ name := n%"x" }] false
      [.return_ 1 (.closure false [{ name := n%"z" }] [n%"x"] [.return_ 2 (.list [x, .var n%"z"])])]).map
      (fun p => (p.id, p.params, p.size, p.code.toList.map fun l => (l.at, l.instr))) =
    [(n%"Test", [.required], 1, [(1, .ret (.closure n%"Test#01" [0]))]),
      (n%"Test#01", [.optional, .required], 2, [(2, .ret (.list [.var 0, .var 1]))])] := rfl

/-- spec 011 FR4: a rule of a syntax-directed operation takes its Parse Node and the children its steps refer
to; where they are depends on the alternative (§5.2.3). -/
example : occurrence n%"Statement" 1 0 [0, 0, n%"Expression", 0, n%"Statement", 0, n%"Statement"] = 6 := rfl

end Ecma.Lower.Test
