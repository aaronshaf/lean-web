import Ecma.Gen.Es2026.Clauses.EcmascriptFunctionObjects
import EcmaEngine.StepsTest

/-!
# Stacks of execution contexts, and who calls whom

What `CallerTest` runs: the steps that find the caller of a function, for a stack of contexts and a profile. The kernel takes stock Lean a minute and more for all stacks that are
two deep, so each profile has a module of its own, and these are checked beside each other. -/

namespace EcmaEngine.CallerTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

/-- What an execution context runs. -/
inductive Code where
  | script
  | eval
  /-- An iterator that the text makes of an Abstract Closure (§27.5.3.1). -/
  | iterator
  /-- The code of an ECMAScript function, an instance of this nonterminal, that is strict or not. -/
  | function (body : Name) (strict : Bool)
  /-- A function that is not strict, whose last call took its place. -/
  | replaced
  /-- A built-in function, by its algorithm. -/
  | builtin (a : Name)
deriving DecidableEq

/-- “Let _x_ be” a new context for some code. Its function has `tag` in a slot, to know it by. -/
def context (x : Name) (tag : Int) (code : Code) : List Notation.Step :=
  let f : Name := n%"code"
  let component (what : Name) (e : Expr) : Notation.Step := .set 1 (.prim .component [var x, .lit (.enum what)]) e
  let ofFunction (body : Name) (strict : Bool) : List Notation.Step :=
    object f [(n%"Tag", num tag), (n%"ECMAScriptCode", .prim .parse [.lit (.text [0x30]), .lit (.nonterminal body)]), (n%"Strict", .lit (.bool strict))]
  let begin : List Notation.Step := [.let_ 1 x (.prim .newContext [])]
  match code with
  | .script => begin ++ [component n%"Function" (.lit .null), .act 1 .pushContext [var x]]
  | .eval => begin ++ [component n%"Function" (.lit .null), component n%"IsEval" (.lit (.bool true)), .act 1 .pushContext [var x]]
  | .iterator => begin ++ [component n%"Function" (.lit .null), component n%"Generator" (.lit .null), .act 1 .pushContext [var x]]
  | .function body strict => begin ++ ofFunction body strict ++ [component n%"Function" (var f), .act 1 .pushContext [var x]]
  | .replaced => begin ++ ofFunction n%"FunctionBody" false ++ [component n%"Function" (var f), .act 1 .pushContext [var x], .act 1 .discardResources []]
  | .builtin a => begin ++ [.let_ 1 f (.prim .newBuiltinFunction [.lit (.algorithm a), .list [.lit (.field n%"Tag")]]), .set 1 (.field (var f) n%"Tag") (num tag),
      component n%"Function" (var f), .act 1 .pushContext [var x]]

/-- “_F_ is called by” the first of these, which is called by the second, and so on: the number of the one that is its *"caller"*, or -1 for *null*. -/
def callerOf (stack : List Code) : Alg :=
  let numbered := stack.zipIdx.map fun (code, i) => (code, (i : Int))
  let asked := object n%"F" [(n%"ECMAScriptCode", .prim .parse [.lit (.text [0x30]), .lit (.nonterminal n%"FunctionBody")]), (n%"Strict", .lit (.bool false))]
  let own : List Notation.Step := [.let_ 1 n%"own" (.prim .newContext []), .set 1 (.prim .component [var n%"own", .lit (.enum n%"Function")]) (var n%"F"),
    .act 1 .pushContext [var n%"own"]]
  { alg n%"Main" [] (asked ++ numbered.reverse.flatMap (fun (code, i) => context (n%"c" * 256 + 0x30 + i.toNat) i code) ++ own ++
      [.let_ 2 n%"caller" (.call n%"CallerOf" [var n%"F"]), .if_ 3 (.is (var n%"caller") (.lit .null)) [.return_ 4 (num (-1))] [],
        .return_ 5 (field n%"caller" n%"Tag")]) with completion := true }

/-- A parser that makes a Parse Node of whatever is asked for. -/
def parser : ParserOps where
  parse goal args _ src := .ok (.node 0 (goal * 65536 + n%".1") args false 0 src.length [] [])

/-- The answer with a profile, or `none` where the steps don't end with one. -/
def answer (p : Profile) (stack : List Code) : Option Int :=
  let main := callerOf stack
  let P := lower { algs := .ofEntries ([main, Ecma.Gen.Es2026.«CallerOf», Ecma.Gen.Es2026.«CallerInContext»].map fun a => (a.id, a)) } parser
  match start P (host p) n%"Main" [] (0 : Nat) with
  | .error _ => none
  | .ok c => match run 2000 P (host p) c [] with
    | .done (.completion _ (.math (.int n)) _) _ _ => some n
    | _ => none

/-- With the profiles of the engines, in this order: V8, SpiderMonkey, JavaScriptCore, and test262. -/
def answers (stack : List Code) : List (Option Int) := [Profile.v8, .spidermonkey, .javascriptcore, .test262].map fun p => answer p stack

def sloppy : Code := .function n%"FunctionBody" false
def strict : Code := .function n%"FunctionBody" true

/-- One of each kind. -/
def kinds : List Code := [.script, .eval, .iterator, sloppy, strict, .function n%"GeneratorBody" true, .function n%"GeneratorBody" false, .function n%"Initializer" true,
  .replaced, .builtin n%"%Reflect.apply%", .builtin n%"%Array.prototype.map%"]

/-- The stacks of at most `n` of them. -/
def stacks : (n : Nat) → List (List Code)
  | 0 => [[]]
  | n + 1 => [] :: (stacks n).flatMap fun s => kinds.map (· :: s)

/-- Whether the answer for a stack is *null* or a function that is no strict one. -/
def isAllowed (stack : List Code) (n : Option Int) : Bool := match n with
  | some (.ofNat i) => match stack[i]? with
    | some (.function _ strict) => !strict
    | some .replaced => true
    | _ => false
  | some (.negSucc _) => true
  | none => false

/-- Whether the answer with a profile is allowed for each stack of at most two. -/
def allows (p : Profile) : Bool := (stacks 2).all fun s => isAllowed s (answer p s)

end EcmaEngine.CallerTest
