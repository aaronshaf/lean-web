import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import Ecma.Gen.Es2026.Clauses.AlgorithmConventions
import EcmaEngine.Test

/-!
# The conventions of algorithms, with the standard's own examples (§5.2)

Where the text says that a step "is equivalent to" some other steps, the kernel runs both and compares what they end with, and the order in which
they called what they call.
-/

namespace EcmaEngine.AlgorithmConventionsTest

open Ecma Ecma.Notation Machine Lower EcmaEngine.Test

/-! ## What is run -/

/-- An operation that returns its first argument, and writes `d` behind the digits of _log_.[[N]] when it is called. -/
def noted (id : Name) (d : Int) (result : Expr) (completion : Bool := false) : Alg :=
  { alg id [n%"log", n%"x", n%"y"] [
      .set 1 (.field (var n%"log") n%"N") (.prim .add [.prim .mul [.field (var n%"log") n%"N", num 10], num d]),
      .return_ 2 result] with
    completion
    params := [{ name := n%"log" }, { name := n%"x", mode := .optional }, { name := n%"y", mode := .optional }] }

/-- The operations of the examples, which get the Record that the calls are noted in, too, and three of the standard's. -/
def operations : List Alg := [
  noted n%"A" 1 (.prim .add [.prim .mul [var n%"x", num 10], var n%"y"]), noted n%"B" 2 (num 7), noted n%"E" 3 (.prim .add [var n%"x", num 1]),
  noted n%"F" 4 (num 5), noted n%"AO" 5 (.returnIfAbrupt (var n%"x")) true,
  -- A normal completion, and an abrupt one.
  noted n%"Other" 6 (num 8) true, noted n%"Broken" 7 (.call n%"ThrowCompletion" [num 9]) true,
  Ecma.Gen.Es2026.«NormalCompletion», Ecma.Gen.Es2026.«ThrowCompletion», Ecma.Gen.Es2026.«Completion»]

/-- What some steps give, in an operation that returns a Completion Record or in another one: 1 for a normal completion, 2 for a *throw*, with
the value and the digits of the calls that were made. `C` has 3 in [[D]]. -/
def ending (steps : List Notation.Step) (completion : Bool := false) : Outcome :=
  let main := alg n%"Main" [] [
    .let_ 1 n%"log" (.record n%"Record" [n%"N"] [num 0]), .let_ 2 n%"C" (.record n%"Record" [n%"D"] [num 3]),
    .let_ 3 n%"result" (.call n%"Steps" [var n%"log", var n%"C"]),
    .let_ 4 n%"value" (if completion then .field (var n%"result") n%"Value" else var n%"result"),
    .let_ 5 n%"kind" (num 0),
    .if_ 6 (if completion then .is (.field (var n%"result") n%"Type") (.lit (.enum n%"normal")) else .is (num 1) (num 2))
      [.set 0x0600 (var n%"kind") (num 1)] [.set 0x0600 (var n%"kind") (num 2)],
    .return_ 7 (.prim .add [.prim .mul [.prim .add [.prim .mul [var n%"kind", num 1000], var n%"value"], num 1000000], .field (var n%"log") n%"N"])]
  let run := { alg n%"Steps" [n%"log", n%"C"] steps with completion }
  match outcomeOf (lower { algs := .ofEntries ((main :: run :: operations).map fun a => (a.id, a)) } { parse := fun _ _ _ _ => .error .limit })
    10000 n%"Main" [] with
  | .returns n _ asked => .returns n 0 asked
  | other => other

/-- A call that gets the Record for the digits first. -/
def call (f : Name) (args : List Expr := []) : Expr := .call f (var n%"log" :: args)

/-! ## The order of evaluation (§5.2.1) -/

/-- spec 011 FR4 (§5.2.1): "Return A(B(), C.[[D]]) + E(F())." does what the seven steps do that the text has for it, and calls B, A, F and E in
that order. -/
theorem evaluation_order : ending [.return_ 1 (.prim .add [call n%"A" [call n%"B", .field (var n%"C") n%"D"], call n%"E" [call n%"F"]])] =
    ending [.let_ 1 n%"tmp1" (call n%"B"), .let_ 2 n%"tmp2" (.field (var n%"C") n%"D"),
      .let_ 3 n%"tmp3" (call n%"A" [var n%"tmp1", var n%"tmp2"]), .let_ 4 n%"tmp4" (call n%"F"), .let_ 5 n%"tmp5" (call n%"E" [var n%"tmp4"]),
      .let_ 6 n%"tmp6" (.prim .add [var n%"tmp3", var n%"tmp5"]), .return_ 7 (var n%"tmp6")] ∧
    ending [.return_ 1 (.prim .add [call n%"A" [call n%"B", .field (var n%"C") n%"D"], call n%"E" [call n%"F"]])] =
      .returns 2079002143 0 0 := by decide +kernel

/-! ## Substeps and their numbers (§5.2) -/

/-- The number of a step on each of its levels: the text writes 1, 2, …, then a, b, …, then i, ii, …, and the same again from the fourth on. The
place of a step has them in base 256. -/
def levels (at_ : StepPath) : List Nat := go 8 at_ where
  go : (depth : Nat) → StepPath → List Nat
    | 0, _ => []
    | depth + 1, p => if p = 0 then [] else go depth (p / 256) ++ [p % 256]

/-- spec 011 FR4 (§5.2): "Outline numbering conventions are used to identify substeps": the places of the example's steps 1, 1.a, 1.b.i and
1.b.i.1.a.i, on up to six levels. -/
theorem outline : [0x01, 0x0101, 0x010201, 0x010201010101].map levels = [[1], [1, 1], [1, 2, 1], [1, 2, 1, 1, 1, 1]] := by decide

/-! ## Exceptions and shorthands (§5.2.4.2, §5.2.4.3) -/

/-- The instructions of some steps in an operation that returns a Completion Record. -/
def code (steps : List Notation.Step) : List Instr := (lowerBody .leaf n%"Test" false [] [] [] true steps).flatMap (·.code.toList.map (·.instr))

/-- spec 011 FR4 (§5.2.4.2): "Throw a *TypeError* exception." means "the same things as" "Return ThrowCompletion(a newly created *TypeError* object)":
the machine returns what the only step of ThrowCompletion makes of such an object, without the call. -/
theorem throw_an_exception :
    let error := .prim .newError [.lit (.enum n%"TypeError")]
    let made (value : Expr) : Expr :=
      .record n%"Completion Record" [n%"Type", n%"Value", n%"Target"] [.lit (.enum n%"throw"), value, .lit (.enum n%"empty")]
    (∃ at_, Ecma.Gen.Es2026.«ThrowCompletion».body = .steps [.return_ at_ (made (var n%"value"))]) ∧
      code [.throw_ 1 n%"TypeError"] = code [.return_ 1 (made error)] := ⟨⟨_, rfl⟩, rfl⟩

/-- spec 011 FR4 (§5.2.4.3): "Let _result_ be ? _record_." is "equivalent to" the assertion, the return of an abrupt completion and the value of a
normal one, for a normal completion and for an abrupt one. The text has "return _record_" in its second step, without a call of Completion. -/
theorem question_mark : [n%"Other", n%"Broken"].all (fun f =>
    let after := [.return_ 4 (.prim .add [var n%"result", num 1])]
    decide (ending ([.let_ 1 n%"record" (call f), .let_ 2 n%"result" (.returnIfAbrupt (var n%"record"))] ++ after) true =
      ending ([.let_ 1 n%"record" (call f), .assert 2 (.isA (var n%"record") (.record n%"Completion Record")),
        .if_ 3 (.isA (var n%"record") (.completion .abrupt .any)) [.return_ 0x0300 (var n%"record")] [],
        .let_ 4 n%"result" (.field (var n%"record") n%"Value")] ++ after) true)) = true ∧
    ending [.let_ 1 n%"record" (call n%"Other"), .return_ 2 (.returnIfAbrupt (var n%"record"))] true = .returns 1008000006 0 0 ∧
    ending [.let_ 1 n%"record" (call n%"Broken"), .return_ 2 (.returnIfAbrupt (var n%"record"))] true = .returns 2009000007 0 0 := by
  decide +kernel

/-- spec 011 FR4 (§5.2.4.3): "Let _result_ be ! _record_." is "equivalent to" the assertion that _record_ is a normal completion, and its value.
Where it is none, both stop at the assertion. -/
theorem exclamation_mark :
    ending [.let_ 1 n%"record" (call n%"Other"), .let_ 2 n%"result" (.mustBeNormal (var n%"record")), .return_ 3 (var n%"result")] =
      ending [.let_ 1 n%"record" (call n%"Other"), .assert 2 (.isA (var n%"record") (.completion .normal .any)),
        .let_ 2 n%"result" (.field (var n%"record") n%"Value"), .return_ 3 (var n%"result")] ∧
    ending [.let_ 1 n%"record" (call n%"Broken"), .let_ 2 n%"result" (.mustBeNormal (var n%"record")), .return_ 3 (var n%"result")] =
      ending [.let_ 1 n%"record" (call n%"Broken"), .assert 2 (.isA (var n%"record") (.completion .normal .any)),
        .let_ 2 n%"result" (.field (var n%"record") n%"Value"), .return_ 3 (var n%"result")] ∧
    ending [.let_ 1 n%"record" (call n%"Broken"), .return_ 2 (.mustBeNormal (var n%"record"))] = .stops (.assertionFailed n%"Steps" 2) := by
  decide +kernel

/-- spec 011 FR4 (§5.2.4.3): "Perform AO(? Other())." is what the text rewrites it to, first with _tmp1_ and _tmp2_, then without the `?`; and AO
is not called when Other returns an abrupt completion. -/
theorem in_another_context : [n%"Other", n%"Broken"].all (fun f =>
    let after := [.return_ 9 (num 1)]
    let short := ending ([.perform 1 (call n%"AO" [.returnIfAbrupt (call f)])] ++ after) true
    decide (short = ending ([.let_ 1 n%"tmp1" (call f), .let_ 2 n%"tmp2" (.returnIfAbrupt (var n%"tmp1")),
      .perform 3 (call n%"AO" [var n%"tmp2"])] ++ after) true) &&
    decide (short = ending ([.let_ 1 n%"tmp1" (call f), .assert 2 (.isA (var n%"tmp1") (.record n%"Completion Record")),
      .if_ 3 (.isA (var n%"tmp1") (.completion .abrupt .any)) [.return_ 0x0300 (var n%"tmp1")] [],
      .let_ 4 n%"tmp2" (.field (var n%"tmp1") n%"Value"), .perform 5 (call n%"AO" [var n%"tmp2"])] ++ after) true)) = true ∧
    ending [.perform 1 (call n%"AO" [.returnIfAbrupt (call n%"Broken")]), .return_ 2 (num 1)] true = .returns 2009000007 0 0 := by
  decide +kernel

/-! ## The implicit normal completion (§5.2.4.4) -/

/-- spec 011 FR4 (§5.2.4.4): within an operation that is declared to return a Completion Record, "Return *true*." "means the same things as any of"
the three others, here with the value 7; and "Return ? _completion_." gives the completion back, a normal one and an abrupt one. -/
theorem implicit_normal_completion :
    let seven := num 7
    let made := .call n%"NormalCompletion" [seven]
    [[.return_ 1 seven], [.return_ 1 made], [.let_ 1 n%"completion" made, .return_ 2 (.call n%"Completion" [var n%"completion"])],
      [.return_ 1 (.record n%"Completion Record" [n%"Type", n%"Value", n%"Target"] [.lit (.enum n%"normal"), seven, .lit (.enum n%"empty")])],
      [.let_ 1 n%"completion" made, .return_ 2 (.returnIfAbrupt (var n%"completion"))]].all
      (fun steps => decide (ending steps true = .returns 1007000000 0 0)) = true ∧
    ending [.let_ 1 n%"completion" (.call n%"ThrowCompletion" [seven]), .return_ 2 (.returnIfAbrupt (var n%"completion"))] true =
      .returns 2007000000 0 0 := by decide +kernel

/-! ## Conditions and loops (§5.2) -/

/-- spec 011 FR4 (§5.2): "the substeps are only applied if the predicate is true. If a step or substep begins with the word “else”, it is a
predicate that is the negation of the preceding “if” predicate step at the same level": 1, 2 and 3 by a chain of two conditions. -/
theorem conditions : [(1, 1), (2, 2), (7, 3)].all (fun (n, branch) =>
    decide (ending [.let_ 1 n%"n" (num n), .let_ 2 n%"r" (num 0),
      .if_ 3 (.is (var n%"n") (num 1)) [.set 0x0301 (var n%"r") (num 1)]
        [.if_ 4 (.is (var n%"n") (num 2)) [.set 0x0401 (var n%"r") (num 2)] [.set 0x0501 (var n%"r") (num 3)]],
      .return_ 6 (var n%"r")] = .returns (2000000000 + branch * 1000000) 0 0)) = true := by decide +kernel

/-- spec 011 FR4 (§5.2): "A step may specify the iterative application of its substeps": for each element of a List, in its order; while a
condition holds, which is asked before each round; until one holds; and without an end, until a substep returns. -/
theorem iterations :
    let digit := .set 9 (var n%"r") (.prim .add [.prim .mul [var n%"r", num 10], var n%"e"])
    let next := .set 8 (var n%"e") (.prim .add [var n%"e", num 1])
    let start := [.let_ 1 n%"r" (num 0), .let_ 2 n%"e" (num 1)]
    let done := [.return_ 9 (var n%"r")]
    ending ([.let_ 1 n%"r" (num 0), .forEach 2 n%"e" (.list [num 3, num 1, num 2]) [digit]] ++ done) = .returns 2312000000 0 0 ∧
    ending (start ++ [.while_ 3 (.compare .lt (var n%"e") (num 4)) [digit, next]] ++ done) = .returns 2123000000 0 0 ∧
    ending (start ++ [.while_ 3 (.compare .lt (var n%"e") (num 1)) [digit, next]] ++ done) = .returns 2000000000 0 0 ∧
    ending (start ++ [.until_ 3 (.compare .eq (var n%"e") (num 4)) [digit, next]] ++ done) = .returns 2123000000 0 0 ∧
    ending (start ++ [.repeat_ 3 [.if_ 4 (.compare .eq (var n%"e") (num 4)) done [], digit, next]]) = .returns 2123000000 0 0 := by
  decide +kernel

/-! ## Aliases and parameters (§5.2) -/

/-- spec 011 FR3, FR4 (§5.2): "These aliases are reference-like in that both _x_ and _someValue_ refer to the same underlying data and modifications
to either are visible to both", while "Let _x_ be a copy of _someValue_" has a value of its own; "Set _x_ to _someOtherValue_" changes the alias
only. -/
theorem aliases_refer :
    let change (x : Expr) := [.let_ 1 n%"x" x, .set 2 (.field (var n%"x") n%"D") (num 5), .return_ 3 (.field (var n%"C") n%"D")]
    ending (change (var n%"C")) = .returns 2005000000 0 0 ∧ ending (change (.prim .copy [var n%"C"])) = .returns 2003000000 0 0 ∧
    ending [.let_ 1 n%"x" (var n%"C"), .set 2 (var n%"x") (num 5), .return_ 3 (.field (var n%"C") n%"D")] = .returns 2003000000 0 0 := by
  decide +kernel

/-- spec 011 FR5 (§5.2): an argument is that of the parameter "passed in that position"; "The rest parameter captures all of the arguments provided
following the required and optional parameters into a List. If there are no such additional arguments, that List is empty"; an optional one that
is not passed is not present. -/
theorem parameters {M : Model} (a b c d : Value M) (σ : M.Store) :
    bindArgs false [.required, .required, .optional] [a, b] σ = .ok [a, b, .absent] σ ∧
    bindArgs false [.required, .required, .optional] [a, b, c] σ = .ok [a, b, c] σ ∧
    (match bindArgs false [.required, .optional, .rest] [a, b, c, d] σ, Prim.newList [c, d] σ with
      | .ok vs σ₁, .ok r σ₂ => vs = [a, b, r] ∧ σ₁ = σ₂
      | _, _ => False) ∧
    (match bindArgs false [.required, .optional, .rest] [a] σ, Prim.newList ([] : List (Value M)) σ with
      | .ok vs σ₁, .ok r σ₂ => vs = [a, .absent, r] ∧ σ₁ = σ₂
      | _, _ => False) ∧
    bindArgs false [.required, .required] [a] σ = .fail (.stuck n%"missing argument") σ :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-! ## Syntax-directed operations (§5.2.3) -/

/-- Whether a child is an instance of a nonterminal, and not a terminal or an optional symbol that is not there. -/
def isInstance : ParseNode → Bool
  | .node .. => true
  | _ => false

theorem of_no_instance (op : SdoTable) {t : ParseNode} (h : isInstance t = false) (ks : List ParseNode) :
    countNodes (t :: ks) = countNodes ks ∧ findOnly op (t :: ks) = findOnly op ks := by
  cases t with
  | node => cases h
  | _ => exact ⟨by simp [countNodes], by simp [findOnly, findRule]⟩

theorem without_instance (op : SdoTable) : ∀ ks : List ParseNode, (∀ t ∈ ks, isInstance t = false) → countNodes ks = 0 ∧ findOnly op ks = none
  | [], _ => ⟨by simp [countNodes], by simp [findOnly]⟩
  | t :: ks, h => by
    have ht := of_no_instance op (h t (List.mem_cons_self ..)) ks
    rw [ht.1, ht.2]; exact without_instance op ks fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- Among children of which one is an instance of a nonterminal, that one is counted and found. -/
theorem the_only_instance (op : SdoTable) {k : ParseNode} (hk : isInstance k = true) (back : List ParseNode)
    (ha : ∀ t ∈ back, isInstance t = false) : ∀ front : List ParseNode, (∀ t ∈ front, isInstance t = false) →
      countNodes (front ++ k :: back) = 1 ∧ findOnly op (front ++ k :: back) = findRule op k
  | t :: front, hb => by
    have ht := of_no_instance op (hb t (List.mem_cons_self ..)) (front ++ k :: back)
    have ih := the_only_instance op hk back ha front fun u hu => hb u (List.mem_cons_of_mem _ hu)
    rw [List.cons_append, ht.1, ht.2]; exact ih
  | [], _ => by
    cases k with
    | node =>
      have hb := without_instance op back ha
      refine ⟨by simp [countNodes, hb.1], ?_⟩
      simp only [List.nil_append, findOnly, hb.2]
      split <;> simp [*]
    | _ => cases hk

/-- spec 011 FR4 (§5.2.3): "Unless explicitly specified otherwise, all chain productions have an implicit definition for every operation that might be
applied to that production's left-hand side nonterminal. The implicit definition simply reapplies the same operation with the same parameters, if
any, to the chain production's sole right-hand side nonterminal and then returns the result." The node of an alternative without a rule, with one
instance of a nonterminal among its children, gives what that instance gives, wherever among the terminals it stands. -/
theorem chain_productions (op : SdoTable) (i a p : Nat) (s : Bool) (x y : Nat) (front back cs : List ParseNode) (k : ParseNode)
    (h : ruleOf op a (front ++ k :: back) = none) (ho : op.otherwise = none) (hk : isInstance k = true)
    (hb : ∀ t ∈ front, isInstance t = false) (ha : ∀ t ∈ back, isInstance t = false) :
    findRule op (.node i a p s x y (front ++ k :: back) cs) = findRule op k := by
  have ⟨one, found⟩ := the_only_instance op hk back ha front hb
  simp only [findRule, h, ho, one, Nat.beq_refl, found]

end EcmaEngine.AlgorithmConventionsTest
