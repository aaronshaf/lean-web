import EcmaParse.Es2026.AnnexB.Parser
import EcmaParse.Es2026.Parser

/-!
# Where strict mode code begins inside of a text (§11.2.2)

A node of a parse has a flag that says whether it is strict mode code. `Parse.nodes_sound` says by which rules: `Shows` hands the flag of a node on to
its children, all parts of a class are strict, and function code is when its body begins with a Use Strict Directive. Which alternatives are classes,
which ones are functions, and which of their children are function code stands in `roles`. Here the kernel compares that with the text.
-/

namespace EcmaParse.Es2026.StrictTest

open Ecma Ecma.Notation

/-- The nonterminals of the children of an alternative. -/
def children (P : Notation.Program) (alt : Name) : List Name :=
  match (P.productions.find? (ParseNode.lhs 8 alt)).bind fun p => p.alternatives.find? fun a => Nat.beq a.id alt with
  | some a => (a.symbols.filter Symbol.hasChild).map fun s => s.nonterminal?.getD 0
  | none => []

/-- The alternatives that are functions, each with its body and with all of its children that are function code; tokens such as `(` have no name. -/
def functions (P : Notation.Program) (R : Roles) : List (Name × Name × List Name) :=
  R.toList.filterMap fun (alt, r) => r.body.map fun i =>
    let kids := children P alt
    (alt, kids[i]?.getD 0, (kids.zip r.code).filterMap fun (nt, isCode) => if isCode && nt != 0 then some nt else none)

/-- The functions of ES2026: the alternatives of each nonterminal, with the body of each and all that is function code in it. -/
def functionsOfText : List (Name × Name × List Name) := [
  (n%"FunctionDeclaration.1", n%"FunctionBody", [n%"BindingIdentifier", n%"FormalParameters", n%"FunctionBody"]),
  (n%"FunctionDeclaration.2", n%"FunctionBody", [n%"FormalParameters", n%"FunctionBody"]),
  (n%"FunctionExpression.1", n%"FunctionBody", [n%"BindingIdentifier", n%"FormalParameters", n%"FunctionBody"]),
  (n%"GeneratorDeclaration.1", n%"GeneratorBody", [n%"BindingIdentifier", n%"FormalParameters", n%"GeneratorBody"]),
  (n%"GeneratorDeclaration.2", n%"GeneratorBody", [n%"FormalParameters", n%"GeneratorBody"]),
  (n%"GeneratorExpression.1", n%"GeneratorBody", [n%"BindingIdentifier", n%"FormalParameters", n%"GeneratorBody"]),
  (n%"AsyncFunctionDeclaration.1", n%"AsyncFunctionBody", [n%"BindingIdentifier", n%"FormalParameters", n%"AsyncFunctionBody"]),
  (n%"AsyncFunctionDeclaration.2", n%"AsyncFunctionBody", [n%"FormalParameters", n%"AsyncFunctionBody"]),
  (n%"AsyncFunctionExpression.1", n%"AsyncFunctionBody", [n%"BindingIdentifier", n%"FormalParameters", n%"AsyncFunctionBody"]),
  (n%"AsyncGeneratorDeclaration.1", n%"AsyncGeneratorBody", [n%"BindingIdentifier", n%"FormalParameters", n%"AsyncGeneratorBody"]),
  (n%"AsyncGeneratorDeclaration.2", n%"AsyncGeneratorBody", [n%"FormalParameters", n%"AsyncGeneratorBody"]),
  (n%"AsyncGeneratorExpression.1", n%"AsyncGeneratorBody", [n%"BindingIdentifier", n%"FormalParameters", n%"AsyncGeneratorBody"]),
  (n%"MethodDefinition.1", n%"FunctionBody", [n%"UniqueFormalParameters", n%"FunctionBody"]),
  (n%"MethodDefinition.5", n%"FunctionBody", [n%"FunctionBody"]),
  (n%"MethodDefinition.6", n%"FunctionBody", [n%"PropertySetParameterList", n%"FunctionBody"]),
  (n%"GeneratorMethod.1", n%"GeneratorBody", [n%"UniqueFormalParameters", n%"GeneratorBody"]),
  (n%"AsyncMethod.1", n%"AsyncFunctionBody", [n%"UniqueFormalParameters", n%"AsyncFunctionBody"]),
  (n%"AsyncGeneratorMethod.1", n%"AsyncGeneratorBody", [n%"UniqueFormalParameters", n%"AsyncGeneratorBody"]),
  (n%"ArrowFunction.1", n%"ConciseBody", [n%"ArrowParameters", n%"ConciseBody"]),
  (n%"AsyncArrowFunction.1", n%"AsyncConciseBody", [n%"AsyncArrowBindingIdentifier", n%"AsyncConciseBody"]),
  (n%"AsyncArrowFunction.2", n%"AsyncConciseBody", [n%"CoverCallExpressionAndAsyncArrowHead", n%"AsyncConciseBody"])]

/-- Whether two lists have the same elements, when none is in one of them twice. -/
def same {α : Type} [BEq α] (as bs : List α) : Bool := as.length == bs.length && as.all bs.contains

/-- spec 015 FR13 (§11.2, §11.2.2): the classes are the three alternatives of |ClassDeclaration| and |ClassExpression|. The functions are the
alternatives of the eleven nonterminals that §11.2.2 names; three forms of a |MethodDefinition| have a nonterminal of their own. The parameters and
the body of a function are function code, and so is the name in a declaration or an expression, but not that of a method. Nothing else is one of
these, with Annex B either. -/
theorem classes_and_functions : [(Ecma.Gen.Es2026.program, roles), (Ecma.Gen.Es2026.AnnexB.program, AnnexB.roles)].all (fun (P, R) =>
    same (R.toList.filterMap fun (alt, r) => if r.isClass then some alt else none)
        [n%"ClassDeclaration.1", n%"ClassDeclaration.2", n%"ClassExpression.1"] &&
      same (functions P R) functionsOfText) = true := by decide +kernel

end EcmaParse.Es2026.StrictTest
