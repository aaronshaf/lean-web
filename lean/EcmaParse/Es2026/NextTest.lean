import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import EcmaParse.Es2026.CoverTest
import EcmaParse.Es2026.Test
import Ecma.Utf16

/-!
# The syntax of the draft after ES2026

`using` and `await using` (spec 010 FR10). The kernel runs the parser on each program. The early error rules are not looked at here, only the grammar and what a
node must cover: `for (using a = null; ;)` with a name twice, or a script with `using` at its top, is refused by those.
-/

namespace EcmaParse.Es2026.NextTest
open Ecma Ecma.Notation

/-- The parser with all texts that came after ES2026. -/
def edition : Edition := AnnexB.Next.Later.edition

/-- Whether the parser takes the text for an instance of `goal`: `none` when it does not say. -/
def accepts (goal : Name) (src : Utf16) : Option Bool :=
  match edition.parse goal 0 false src.units with
  | .ok _ => some true
  | .error (.syntaxError _) => some false
  | .error _ => none

/-- Whether they are all taken for one, or all refused. -/
def all (goal : Name) (is : Bool) (srcs : List Utf16) : Bool := srcs.all fun src => accepts goal src == some is

/-- The nonterminals of the nodes of a tree with a text, in document order, covers instead of what they are read as at first, that are among some. -/
def nodes (nts : List Name) (goal : Name) (src : Utf16) : Option (List Name) :=
  match edition.parse goal 0 false src.units with
  | .ok n => some <| Es2026.Test.collect (fun n => if nts.contains n.nonterminal then [n.nonterminal] else []) n
  | .error _ => none

/-- The kernel checks each part in a theorem of its own, and forgets it after that. -/
local macro "each_part" : tactic => `(tactic| (repeat' apply And.intro) <;> kernel_decides)

/-- spec 015 FR1, FR16, spec 010 FR10 (the draft's §14.3.1): `using` begins a declaration when a name comes next on its line: with an initializer for each name, and without patterns. Elsewhere it is a
name like any other. -/
theorem using_cases :
    all n%"Script" true [u%"{ using a = b; }", u%"{ using a = b, c = d; }", u%"function f() { using a = b; }", u%"class A { static { using a = b; } }", u%"{ using await = a; }"] = true ∧
    all n%"Script" true [u%"using", u%"using = 1", u%"using\na = b", u%"using[0]", u%"using: a;", u%"var using, a = using;", u%"using (a)"] = true ∧
    all n%"Script" false [u%"{ using a = b, [c] = d; }", u%"{ using {a} = b; }", u%"if (a) using b = c;", u%"a: using b = c;", u%"{ using a = b let c }"] = true ∧
    -- `using [a] = b` is an assignment to a property.
    (nodes [n%"UsingDeclaration", n%"LexicalBinding", n%"BindingList"] n%"Script" u%"using [a] = b" = some [] ∧
      nodes [n%"UsingDeclaration", n%"LexicalBinding", n%"BindingList"] n%"Script" u%"using a = b" = some [n%"UsingDeclaration", n%"BindingList", n%"LexicalBinding"]) := by
  each_part

/-- spec 015 FR1, FR16, spec 010 FR10 (the draft's §14.7.5): the head of a `for`-`of` statement can have `using`, that of a `for`-`in` statement can not, and `using of` is never the beginning of a
declaration in one. -/
theorem heads_of_loops :
    all n%"Script" true [u%"for (using a of b);", u%"for (using of = a; ;);", u%"for (using a = b; ;);", u%"for (using in a);", u%"for (using using of a);",
      u%"for (using.a of b);"] = true ∧
    all n%"Script" false [u%"for (using of of a);", u%"for (using a in b);", u%"for (using of of = a; ;);", u%"for (using {a} of b);", u%"for (using a = b\n;);", u%"for (using a = b;\n);"] = true ∧
    -- `using` is the variable that gets each value.
    nodes [n%"ForDeclaration", n%"LeftHandSideExpression"] n%"Script" u%"for (using of a);" = some [n%"LeftHandSideExpression", n%"LeftHandSideExpression"] := by
  each_part

/-- spec 015 FR1, FR4, FR16, spec 010 FR10 (the draft's §13.5, §14.3.1): where `await` is an operator, `await using a` on one line is a declaration, and `await using` alone awaits the variable. Before the parser knows
which it is, it reads |CoverAwaitExpressionAndAwaitUsingDeclarationHead|; then that must cover an |AwaitUsingDeclarationHead|, or is refined to an |AwaitExpression|. -/
theorem covers_of_await :
    all n%"AsyncFunctionBody" true [u%"await using a = b;", u%"await using a = b, c = d;", u%"for (await using a of b);", u%"for await (using a of b);", u%"for (await using of of a);",
      u%"for (await using a = b; ;);", u%"await using", u%"await using\na = b", u%"await (using)", u%"await using[0]"] = true ∧
    all n%"AsyncFunctionBody" false [u%"await a b = c;", u%"await (using) a = b;", u%"await using [a] of b", u%"for (await using of a);", u%"for await (using of of a);", u%"for (await using a in b);",
      u%"await using {b} = c;", u%"await\nusing a = b"] = true ∧
    all n%"Script" false [u%"{ await using a = b; }"] = true ∧
    nodes [n%"AwaitExpression", n%"AwaitUsingDeclarationHead", n%"CoverAwaitExpressionAndAwaitUsingDeclarationHead"] n%"AsyncFunctionBody" u%"await using a = await b;" =
      some [n%"CoverAwaitExpressionAndAwaitUsingDeclarationHead", n%"AwaitUsingDeclarationHead", n%"CoverAwaitExpressionAndAwaitUsingDeclarationHead", n%"AwaitExpression"] := by
  each_part

/-- spec 015 FR1, FR14, FR16, spec 010 FR10 (the draft's §16.2.3): a module has both at its top level, and `export` has neither. Annex B does not apply to it. -/
theorem modules :
    all n%"Module" true [u%"using a = b;", u%"await using a = b;", u%"for (await using a of b);", u%"export { using };", u%"using a = b\nawait using c = d"] = true ∧
    all n%"Module" false [u%"export using a = b;", u%"export await using a = b;", u%"<!-- a\nusing b = c;", u%"export default using a = b;"] = true := by
  each_part

/-- spec 015 FR4, spec 010 FR12 (the draft's §5.1.4, §13.5, §14.3.1): the rule that a |CoverAwaitExpressionAndAwaitUsingDeclarationHead| must cover an |AwaitUsingDeclarationHead| is one that the parser asks for, as the
eight of ES2026 are, and "When processing an instance of the production |UnaryExpression| : |CoverAwaitExpressionAndAwaitUsingDeclarationHead| the interpretation of" that nonterminal "is refined"
to an |AwaitExpression|: for modules, and for all else. -/
theorem every_cover_is_asked_for :
    let asked := CoverTest.asked Ecma.Gen.Es2026.AnnexB.Next.Later.program
    let cover := n%"CoverAwaitExpressionAndAwaitUsingDeclarationHead"
    asked.length = 9 ∧ asked.contains (n%"AwaitUsingDeclaration.1", some (cover, [], n%"AwaitUsingDeclarationHead")) = true ∧
    [edition.roles, edition.moduleRoles].all (fun R => asked.all (CoverTest.answered R).contains && (CoverTest.answered R).filter (fun a => !asked.contains a) ==
      [(n%"CallExpression.1", some (n%"CoverCallExpressionAndAsyncArrowHead", [], n%"CallMemberExpression")), (n%"UnaryExpression.9", some (cover, [], n%"AwaitExpression"))]) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_decides

end EcmaParse.Es2026.NextTest
