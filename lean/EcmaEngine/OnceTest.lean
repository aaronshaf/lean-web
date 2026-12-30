import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import Ecma.Lower.LoopCorrect
import EcmaEngine.SeekTest

/-!
# Tests of Lists that a condition asks for once

"any element of the LexicallyDeclaredNames of |StatementList| also occurs in the VarDeclaredNames of |StatementList|" (§14.2.1): lowering asks for the
second List once, and not for each element of the first (`Lower.searchOnce`), and `Lower.once_is_each` says that the answer is the same when a call
gives a List with the same elements each time. Here is why the two operations that this is done for do that, and code that has another answer.
-/

namespace EcmaEngine.OnceTest

open Ecma Ecma.Notation

/-! ## Operations that only make Lists and Strings -/

/-- What VarDeclaredNames and LexicallyDeclaredNames call, and what that calls. -/
def names : List Name := [n%"VarDeclaredNames", n%"LexicallyDeclaredNames", n%"TopLevelVarDeclaredNames", n%"TopLevelLexicallyDeclaredNames",
  n%"BoundNames", n%"StringValue", n%"IdentifierCodePoints", n%"IdentifierCodePoint", n%"CodePointsToString", n%"UTF16EncodeCodePoint", n%"SV", n%"MV"]

/-- The primitives of these: each is a function of its arguments and of the text that a Parse Node is of, or makes a new List of them. -/
def makes : Prim → Bool
  | .listConcat | .stringConcat | .childOf | .covered | .codePoints | .codePoint | .toString | .toCodeUnit | .toCodePoint | .tableValue | .sourceText
  | .add | .sub | .mul | .div | .neg | .pow | .floor | .modulo | .codePointCountExcluding => true
  | _ => false

mutual
/-- Whether an expression only makes something new, and calls nothing but the operations of `names`. -/
def expr : Expr → Bool
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => true
  | .list es => exprs es
  | .prim p es => makes p && exprs es
  | .call f es => names.any (Nat.beq f) && exprs es
  | .sdo f e es => names.any (Nat.beq f) && expr e && exprs es
  | _ => false
def exprs : List Expr → Bool
  | [] => true
  | e :: es => expr e && exprs es
def cond : Cond → Bool
  | .is a b | .compare _ a b | .contains a b => expr a && expr b
  | .isOneOf a bs => expr a && exprs bs
  | .isA e _ | .isPresent e | .isInstanceOf e _ => expr e
  | .not c => cond c
  | .and cs | .or cs => conds cs
  | .implies c d => cond c && cond d
  | _ => false
def conds : List Cond → Bool
  | [] => true
  | c :: cs => cond c && conds cs
/-- The same of a step. It can set an alias, and append to a List that an alias has: the operations of `names` give a new List each time. -/
def step : Step → Bool
  | .let_ _ _ e | .return_ _ e | .perform _ e | .set _ (.var _) e => expr e
  | .if_ _ c yes no => cond c && steps yes && steps no
  | .forEach _ _ xs body => expr xs && steps body
  | .assert _ c => cond c
  | .act _ .append es => exprs es
  | .note _ | .claim _ => true
  | _ => false
def steps : List Step → Bool
  | [] => true
  | s :: ss => step s && steps ss
end

def alg (a : Alg) : Bool :=
  match a.body with
  | .steps ss => steps ss
  | _ => false

/-- Whether an operation, or a syntax-directed one with all its rules, only makes something new. -/
def makesOnly (P : Notation.Program) (f : Name) : Bool :=
  match P.sdos.find? f, P.algs.find? f with
  | some op, none => op.rules.toList.all (fun (_, cases) => cases.all fun c => alg c.alg) && match op.otherwise with
    | some a => alg a
    | none => true
  | none, some a => alg a
  | _, _ => false

/-- spec 002 FR3, spec 011 FR4 (§8.2.4, §8.2.6): the operations whose Lists are asked for once say something of a Parse Node and change nothing that
was there: all that they do, and all that is called for it, is to make new Lists and Strings, with Annex B or without, and with the texts that came
after ES2026. -/
theorem names_only_make_lists :
    [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program, Ecma.Gen.Es2026.AnnexB.Next.Later.program].all (fun P => names.all (makesOnly P)) = true ∧
    [n%"VarDeclaredNames", n%"LexicallyDeclaredNames"].all Lower.namesOf = true := by
  decide +kernel

/-- spec 011 FR4, spec 005 FR13: an operation that changes what is there is refused, and one that asks an object. -/
theorem others_are_refused :
    [n%"OrdinaryDefineOwnProperty", n%"Get", n%"Set", n%"ClassDefinitionEvaluation"].any (makesOnly Ecma.Gen.Es2026.program) = false := by
  decide +kernel

/-! ## Both ways to ask -/

open Ecma.Machine Ecma.Lower EcmaEngine.Test

/-- An algorithm that returns whether one of the elements of « 3, 5 » is such that a condition holds, and an operation that gives its argument plus 2.
The elements are in the local 0, _x_ in 1, those that are left in 2, the answer in 3 and what the condition calls in 4. -/
def asking (search : Nat → Nat → Nat → Exp → Piece Test → List Instr) (cond : Piece Test) : Machine.Program where
  defs := .node n%"Main" [(n%"Main", .proc { id := n%"Main", size := 5, code := main.toArray })]
    (.node n%"F" [(n%"F", .proc { id := n%"F", params := [.required], size := 1, code := #[⟨1, .ret plusTwo⟩] })] .leaf .leaf) .leaf
  parser := PrimTest.parser
where
  plusTwo : Exp := .prim .add [.var 0, .lit (.math 2 1)]
  main : List Line := linesOf (Lower.ops 1 (.eval 0 (.list [.lit (.math 3 1), .lit (.math 5 1)]) :: search 1 2 3 (.var 0) cond ++
    [.ret (.list [.var 3, .var 1])]))

/-- What it returns: the answer, and _x_. -/
def answerOf (search : Nat → Nat → Nat → Exp → Piece Test → List Instr) (cond : Piece Test) : Option (List (Value (model .v8))) :=
  match run 100 (asking search cond) (host .v8) ⟨[.alg n%"Main" 0 (initialLocals [] 5) 0], [], 0, (model .v8).empty, (0 : Nat), 0⟩ [] with
  | .done (.list r) c _ => some ((model .v8).elems c.store r)
  | _ => none

/-- "_x_ is what F gives for" 3, or for _x_: that is 5. -/
def isWhatGives (of : Exp) : Piece Test := ⟨[.call 4 (.alg n%"F") [of]], .is (.var 1) (.var 4)⟩

/-- spec 011 FR4, spec 005 FR13: when a call speaks of the element, asking once has another answer than asking for each element, so `Lower.isAbout`
has to look at its arguments. For "_x_ is 5" with a call in it both say that there is one, and which. -/
theorem not_once_for_every_condition :
    ([searchOnce, searchEach].map fun s => answerOf s (isWhatGives (.lit (.math 3 1)))) =
      [some [.bool true, .math (.int 5)], some [.bool true, .math (.int 5)]] ∧
    answerOf searchOnce ⟨[.call 4 (.alg n%"F") [.var 1]], .is (.var 4) (.lit (.math 7 1))⟩ = some [.bool false, .math (.int 3)] ∧
    answerOf searchEach ⟨[.call 4 (.alg n%"F") [.var 1]], .is (.var 4) (.lit (.math 7 1))⟩ = some [.bool true, .math (.int 5)] ∧
    isAbout 1 (.call 4 (.sdo n%"VarDeclaredNames") [.var 1]) = true ∧ isAbout 1 (.call 4 (.sdo n%"VarDeclaredNames") [.var 0]) = false ∧
    isAbout 1 (.call 4 (.alg n%"F") [.var 0]) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## A part that guards a call -/

/-- The condition of a search for the element in the local 1. -/
def inSearch : Ctx where
  grammar := .leaf
  owner := n%"Main"
  locals := []
  size := 5
  params := []
  wrap := false
  hasThis := false
  element := some 1

/-- What an instruction of a condition is: a call, a branch, or neither. -/
def kindOf : Instr → Nat
  | .call .. => 1
  | .branch .. => 2
  | _ => 0

/-- The calls and branches of two parts with "and" between them, in their order. -/
def callsAndBranches (p q : Piece Test) : List Nat := ((connect inSearch true [p, q] {}).1.code.map kindOf).filter (· != 0)

/-- spec 011 FR4, spec 005 FR13: in "|A| is present and the VarDeclaredNames of |A| contains _x_" the first question decides whether there is a call: a
branch comes before it. Two calls that say nothing of the element come together, before any branch. One that speaks of it is made for each element,
after the branch that the part before it decides. -/
theorem a_guard_stays_in_front :
    let names (d : Nat) (of : Exp) : Piece Test := ⟨[.call d (.sdo n%"VarDeclaredNames") [of]], .contains (.var d) (.var 1)⟩
    callsAndBranches ⟨[], .isPresent (.var 0)⟩ (names 4 (.var 0)) = [2, 1, 2] ∧
    callsAndBranches (names 4 (.var 0)) (names 5 (.var 2)) = [1, 1] ∧
    callsAndBranches (names 4 (.var 0)) (names 5 (.var 1)) = [1, 2, 1, 2] := by
  decide +kernel

end EcmaEngine.OnceTest
