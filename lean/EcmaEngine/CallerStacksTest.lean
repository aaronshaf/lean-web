import Ecma.Gen.Es2026.AnnexB.Next.LegacyFunctionReflection.GetFunctionprototypecaller
import Ecma.Gen.Es2026.AnnexB.Next.LegacyFunctionReflection.Isallowedreceiverfunctionforcallerandarguments_func__expectedrealm_
import Ecma.Gen.Es2026.AnnexB.Next.LegacyFunctionReflection.OwnOperations
import Ecma.Gen.Es2026.Clauses.TestingAndComparisonOperations
import EcmaEngine.StepsTest

/-!
# Stacks of execution contexts, and who calls whom

What `CallerTest` runs: the getter of `Function.prototype.caller`, as the proposal has it, for a stack of contexts and a profile. The kernel takes stock Lean a minute and more for all stacks that are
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

/-- “Let _x_ be” a new context for some code. Its function has `tag` in a slot, to know it by, and is of the realm _realm_. -/
def context (x : Name) (tag : Int) (code : Code) : List Notation.Step :=
  let f : Name := n%"code"
  let component (what : Name) (e : Expr) : Notation.Step := .set 1 (.prim .component [var x, .lit (.enum what)]) e
  let ofFunction (body : Name) (strict : Bool) : List Notation.Step :=
    object f [(n%"Tag", num tag), (n%"ECMAScriptCode", .prim .parse [.lit (.text [0x30]), .lit (.nonterminal body)]), (n%"Strict", .lit (.bool strict)), (n%"Realm", var n%"realm")]
  let begin : List Notation.Step := [.let_ 1 x (.prim .newContext [])]
  match code with
  | .script => begin ++ [component n%"Function" (.lit .null), .act 1 .pushContext [var x]]
  | .eval => begin ++ [component n%"Function" (.lit .null), component n%"IsEval" (.lit (.bool true)), .act 1 .pushContext [var x]]
  | .iterator => begin ++ [component n%"Function" (.lit .null), component n%"Generator" (.lit .null), .act 1 .pushContext [var x]]
  | .function body strict => begin ++ ofFunction body strict ++ [component n%"Function" (var f), .act 1 .pushContext [var x]]
  | .replaced => begin ++ ofFunction n%"FunctionBody" false ++ [component n%"Function" (var f), .act 1 .pushContext [var x], .act 1 .discardResources []]
  | .builtin a => begin ++ [.let_ 1 f (.prim .newBuiltinFunction [.lit (.algorithm a), .list [.lit (.field n%"Tag")]]), .set 1 (.field (var f) n%"Tag") (num tag),
      component n%"Function" (var f), .act 1 .pushContext [var x]]

/-- “_F_ is called by” the first of these, which is called by the second, and so on: the number of the one that the getter gives, or -1 for *null*. All are of one realm. -/
def callerOf (stack : List Code) : Alg :=
  let numbered := stack.zipIdx.map fun (code, i) => (code, (i : Int))
  let asked := object n%"F" [(n%"ECMAScriptCode", .prim .parse [.lit (.text [0x30]), .lit (.nonterminal n%"FunctionBody")]), (n%"Strict", .lit (.bool false)),
    (n%"Realm", var n%"realm")]
  let method (m : Name) : Notation.Step := .act 1 .setInternalMethod [var n%"F", .lit (.field m), .lit (.algorithm n%"Main")]
  let begin (x : Name) (f : Expr) : List Notation.Step := [.let_ 1 x (.prim .newContext []), .set 1 (.prim .component [var x, .lit (.enum n%"Function")]) f,
    .set 1 (.prim .component [var x, .lit (.enum n%"Realm")]) (var n%"realm"), .act 1 .pushContext [var x]]
  { alg n%"Main" [] ([.let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")])] ++ asked ++ [method n%"Call", method n%"Construct"] ++ numbered.reverse.flatMap (fun (code, i) => context (n%"c" * 256 + 0x30 + i.toNat) i code) ++ begin n%"own" (var n%"F") ++
      [.let_ 2 n%"get" (.prim .newBuiltinFunction [.lit (.algorithm n%"%get Function.prototype.caller%"), .list []])] ++ begin n%"getting" (var n%"get") ++
      [.let_ 2 n%"caller" (.mustBeNormal (.prim .evaluateBuiltin [var n%"get", var n%"F", .list [], .lit .undefined])), .if_ 3 (.is (var n%"caller") (.lit .null)) [.return_ 4 (num (-1))] [],
        .return_ 5 (field n%"caller" n%"Tag")]) with completion := true }

/-- A parser that makes a Parse Node of whatever is asked for. -/
def parser : ParserOps where
  parse goal args _ src := .ok (.node 0 (goal * 65536 + n%".1") args false 0 src.length [] [])

/-- The answer with a profile, or `none` where the steps don't end with one. -/
def answer (p : Profile) (stack : List Code) : Option Int :=
  let main := callerOf stack
  let P := lower { algs := .ofEntries ([main, Ecma.Gen.Es2026.AnnexB.Next.«%get Function.prototype.caller%», Ecma.Gen.Es2026.AnnexB.Next.«CallerAbove»,
    Ecma.Gen.Es2026.AnnexB.Next.«CallerInContext», Ecma.Gen.Es2026.AnnexB.Next.«TopmostContextOf», Ecma.Gen.Es2026.AnnexB.Next.«ContextBelow»,
    Ecma.Gen.Es2026.AnnexB.Next.«IsAllowedReceiverFunctionForCallerAndArguments», Ecma.Gen.Es2026.«IsCallable»].map fun a => (a.id, a)) } parser
  match start P (host p) n%"Main" [] (0 : Nat) with
  | .error _ => none
  | .ok c => match run 2000 P (host p) c [] with
    | .done (.completion _ (.math (.int n)) _) _ _ => some n
    | _ => none

/-- With the profiles of the engines, in this order: V8, SpiderMonkey, JavaScriptCore, and test262. -/
def answers (stack : List Code) : List (Option Int) := [Profile.v8, .spidermonkey, .javascriptcore, .test262].map fun p => answer p stack

/-- What the proposal's own steps give, which no profile runs. -/
def textAnswer (stack : List Code) : Option Int := answer .strictSpec stack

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

/-- Whether the answer with a profile is allowed for each of these stacks. -/
def allowsAll (p : Profile) (ss : List (List Code)) : Bool := ss.all fun s => isAllowed s (answer p s)

/-- Whether it is for each stack of at most two. -/
def allows (p : Profile) : Bool := allowsAll p (stacks 2)

/-- A part of a list: 20 from the 20 `i`-th on, and the last one has the rest. -/
def part (i : Nat) (ss : List (List Code)) : List (List Code) := if i == 6 then ss.drop 120 else (ss.drop (20 * i)).take 20

/-- The kernel keeps what it computes until a theorem is done, so there is one for each of the seven parts, and together they are all stacks. -/
theorem allows_of_parts {p : Profile} (h : ∀ i, i < 7 → allowsAll p (part i (stacks 2)) = true) : allows p = true := by
  refine List.all_eq_true.mpr fun s hs => ?_
  obtain ⟨i, hi, hs⟩ : ∃ i, i < 7 ∧ s ∈ part i (stacks 2) := by
    obtain ⟨n, hn, hs⟩ := List.mem_iff_getElem.mp hs
    refine ⟨min 6 (n / 20), by omega, List.mem_iff_getElem?.mpr ?_⟩
    unfold part
    split
    · rename_i last
      refine ⟨n - 120, ?_⟩
      have last : min 6 (n / 20) = 6 := LawfulBEq.eq_of_beq last
      rw [List.getElem?_drop, show 120 + (n - 120) = n by omega, List.getElem?_eq_getElem hn, hs]
    · rename_i last
      have last : min 6 (n / 20) ≠ 6 := fun h => last (beq_iff_eq.mpr h)
      refine ⟨n % 20, ?_⟩
      rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, show 20 * min 6 (n / 20) + n % 20 = n by omega, List.getElem?_eq_getElem hn, hs]
  exact List.all_eq_true.mp (h i hi) s hs

end EcmaEngine.CallerTest
