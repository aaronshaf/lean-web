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
  match lowerBody .leaf n%"Test" false [.alias n%"x", .alias n%"y"] [.required, .required]
      [{ name := n%"x" }, { name := n%"y" }] wrap body with
  | p :: _ => p.code.toList.map fun l => (l.at, l.instr)
  | [] => []

def x : Expr := .var n%"x"
def y : Expr := .var n%"y"

/-- spec 010 FR1, spec 011 FR4: a host-defined operation has the steps of the default implementation that the text gives, as
HostSystemUTCEpochNanoseconds of Temporal does, unless it has none or the environment answers it itself (§9.5.2, §9.5.3, §9.9.4.1). What
is counted here are its instructions. -/
theorem host_defined_operations_have_their_default :
    let size (id : Name) (body : Body) : List (Option Nat) := (define .leaf [] [] { id, clause := id, params := [], body }).map
      fun (_, d) => match d with | .proc p => some p.code.size | .host => none
    let default : Body := .hostDefault [.return_ 1 (.lit .undefined)]
    size n%"HostSystemUTCEpochNanoseconds" default = [some 1] ∧ size n%"HostSystemUTCEpochNanoseconds" .hostDefined = [none] ∧
      answered.all (fun id => size id default == [none]) = true := by decide +kernel

/-- spec 011 FR4 (§5.2.4.1, §5.2.4.4): "skip return checks" in a header changes no value that the steps return, so an operation with it whose steps return ~unused~ gives a Completion
Record all the same where its header says that it does, for `?` to look at. -/
theorem skipping_return_checks_changes_no_value :
    -- what is returned, and whether it is passed to NormalCompletion
    let made (completion skips : Bool) : List (List (Option (Name × Bool))) :=
      (define .leaf [] [] { id := n%"F", clause := n%"test", completion, skipReturnChecks := skips, body := .steps [.return_ 1 (.lit (.enum n%"unused"))] }).map fun (_, d) =>
        match d with
        | .proc p => p.code.toList.map fun l => match l.instr with
          | .ret (.asCompletion (.lit (.enum e))) => some (e, true)
          | .ret (.lit (.enum e)) => some (e, false)
          | _ => none
        | .host => []
    made true true = [[some (n%"unused", true)]] ∧ made true false = made true true ∧ made false true = [[some (n%"unused", false)]] ∧ made false false = made false true := by decide +kernel

/-- The words of a language with `if`, `yield` and `do`. -/
def words : NameMap Production :=
  let word (id : Name) (text : List Nat) : Alternative := { id, guards := [], symbols := [.terminal text] }
  .node n%"ReservedWord" {
    nt := n%"ReservedWord", kind := .lexical, params := []
    alternatives := [word n%"ReservedWord.1" [0x69, 0x66], word n%"ReservedWord.2" [0x79, 0x69, 0x65, 0x6C, 0x64],
      word n%"ReservedWord.3" [0x64, 0x6F]] } .leaf .leaf

/-- spec 011 FR4, spec 015 FR8 (§13.1.1): "the StringValue of any |ReservedWord| except for `yield`", with the exception
as a terminal symbol and as source text. -/
theorem reserved_words_but_for_exceptions :
    reservedWords words [.lit (.terminal [0x79, 0x69, 0x65, 0x6C, 0x64])] = [.lit (.string u%"if"), .lit (.string u%"do")] ∧
    reservedWords words [.lit (.text [0x79, 0x69, 0x65, 0x6C, 0x64])] = [.lit (.string u%"if"), .lit (.string u%"do")] ∧
    (reservedWords words []).length = 3 := ⟨rfl, rfl, rfl⟩

/-- spec 011 FR4: each shorthand of §5.2.4 is what the clause says it stands for. -/
theorem lower_shorthands :
    -- `? F(x)` is a call, then ReturnIfAbrupt (§5.2.4.3)
    code [.let_ 1 n%"r" (.returnIfAbrupt (.call n%"F" [x])), .return_ 2 (.var n%"r")] =
      [(1, .call 3 (.alg n%"F") [.var 0]), (1, .returnIfAbrupt 2 (.var 3)), (2, .ret (.var 2))] ∧
    -- `! F(x)` asserts a normal completion (§5.2.4.3)
    code [.perform 1 (.mustBeNormal (.call n%"F" [x]))] =
      [(1, .call 2 (.alg n%"F") [.var 0]), (1, .mustBeNormal 2 (.var 2))] ∧
    -- "Throw a *TypeError* exception" returns a throw completion (§5.2.4.2)
    code [.throw_ 1 n%"TypeError"] =
      [(1, .ret (completionOf n%"throw" (.prim .newError [.lit (.enum n%"TypeError")])))] ∧
    -- a returned value is passed to NormalCompletion where Completion Records are returned (§5.2.4.4)
    code (wrap := true) [.return_ 1 x] = [(1, .ret (.asCompletion (.var 0)))] ∧
    -- unless the step marks it as a Completion Record (§5.2.4.4)
    code (wrap := true) [.return_ 1 (.call n%"Completion" [x])] =
      [(1, .call 2 (.alg n%"Completion") [.var 0]), (1, .ret (.var 2))] ∧
    -- `Return ? F(x)` returns an abrupt completion as it is, and passes the value of a normal one to
    -- NormalCompletion (§5.2.4.4, the note on `?`)
    code (wrap := true) [.return_ 1 (.returnIfAbrupt (.call n%"F" [x]))] =
      [(1, .call 2 (.alg n%"F") [.var 0]), (1, .returnIfAbrupt 2 (.var 2)),
        (1, .ret (.asCompletion (.var 2)))] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- spec 011 FR4: nested calls go left to right, inside out, and what is on the left of a call is read before
it (§5.2, Evaluation Order). -/
theorem lower_evaluation_order : code [.return_ 1 (.call n%"F" [.field x n%"A", .call n%"G" [y], y])] =
    [(1, .eval 3 (.field (.var 0) n%"A")), (1, .call 2 (.alg n%"G") [.var 1]),
      (1, .call 4 (.alg n%"F") [.var 3, .var 2, .var 1]), (1, .ret (.var 4))] := rfl

/-- spec 011 FR4 (§21.4.2.1, step 4.b.ii.2): a value that more than one instruction can put in its temporary goes from there to
the alias, whichever of them did. Date.parse gives *NaN* on one way and a time on the other. -/
theorem lower_values_from_branches :
    ((code [.let_ 1 n%"tv" (.prim .parseDate [x])]).getLast? matches some (1, .eval 2 (.var 3))) = true := rfl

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

/-- spec 011 FR4 (§8.5.1): "For each child node _child_ of" a Parse Node goes over the nodes themselves, and makes no List of them. -/
example : code [.forEach 1 n%"child" (.prim .children [x]) [.note 2]] =
    [(1, .eval 3 (.childNodes [.var 0])), (1, .next 2 3 1), (1, .loop 1)] := rfl

/-- spec 011 FR4: "Repeat, while" tests the condition before each round. -/
example : code [.while_ 1 (.is x y) [.set 2 x y]] =
    [(1, .branch (.is (.var 0) (.var 1)) 2), (2, .eval 0 (.var 1)), (1, .loop 2)] := rfl

/-- spec 011 FR4: an Abstract Closure is an algorithm that takes what it captures first (§6.2.8). -/
example : (lowerBody .leaf n%"Test" false [.alias n%"x"] [.required] [{ name := n%"x" }] false
      [.return_ 1 (.closure false [{ name := n%"z" }] [n%"x"] [.return_ 2 (.list [x, .var n%"z"])])]).map
      (fun p => (p.id, p.params, p.size, p.code.toList.map fun l => (l.at, l.instr))) =
    [(n%"Test", [.required], 1, [(1, .ret (.closure n%"Test#01" [0]))]),
      (n%"Test#01", [.optional, .required], 2, [(2, .ret (.list [.var 0, .var 1]))])] := rfl

/-- The instructions of a closure that returns the List of its two parameters, in an algorithm that returns Completion Records. -/
def closureOf (id : Name) : List Instr :=
  match lowerBody .leaf id false [] [] [] true
      [.return_ 1 (.closure false [{ name := n%"x" }, { name := n%"y" }] [] [.return_ 2 (.list [x, y])])] with
  | [_, p] => p.code.toList.map (·.instr)
  | _ => []

/-- spec 011 FR4 (§5.2.4.4, §25.1.1): the closures of an algorithm return Completion Records when it does. A read-modify-write
modification function "returns a List of byte values", so those of Atomics.add and its companions do not. -/
theorem lower_modification_functions :
    closureOf n%"%Array.from%" = [.ret (.asCompletion (.list [.var 0, .var 1]))] ∧
    closureOf n%"%Atomics.add%" = [.ret (.list [.var 0, .var 1])] := ⟨rfl, rfl⟩

/-- spec 011 FR4: a rule of a syntax-directed operation takes its Parse Node and the children its steps refer
to; where they are depends on the alternative (§5.2.3). -/
example : occurrence n%"Statement" 1 0 [0, 0, n%"Expression", 0, n%"Statement", 0, n%"Statement"] = 6 := rfl

end Ecma.Lower.Test
