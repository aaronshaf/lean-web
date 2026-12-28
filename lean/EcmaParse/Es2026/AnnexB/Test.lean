import EcmaParse.Es2026.AnnexB.Parser
import EcmaParse.Es2026.Test
import Ecma.Utf16

/-!
# Annex B's syntax

The kernel runs the parser on each program.
-/

namespace EcmaParse.Es2026.AnnexB.Test
open Ecma Ecma.Notation

/-- Whether the parser accepts the text as an instance of `goal`: `none` when it does not say. -/
def accepts (goal : Name) (src : Utf16) : Option Bool :=
  match edition.parse goal 0 false src.units with
  | .ok _ => some true
  | .error (.syntaxError _) => some false
  | .error _ => none

/-- The kernel checks each program in a theorem of its own, and forgets it after that. -/
local macro "each_program" : tactic => `(tactic| (repeat' apply And.intro) <;> decide +kernel)

/-- spec 015 FR1, FR14, spec 012 FR9: HTML-like comments (§B.1.1) are read in scripts and function bodies, `-->` only where nothing
but white space and comments comes before it on its line. A module does not have them. -/
theorem html_like_comment_cases :
    accepts n%"Script" u%"<!-- a\nb;" = some true ∧
    accepts n%"Script" u%"a <!-- b\n;" = some true ∧
    accepts n%"Script" u%"--> a\nb" = some true ∧
    accepts n%"Script" u%"  /**/ --> a\nb" = some true ∧
    accepts n%"Script" u%"a\n--> b\n;" = some true ∧
    accepts n%"Script" u%"a\n /*b*/ /*c*/ --> d\n;" = some true ∧
    accepts n%"Script" u%"/*\n*/ --> a" = some true ∧
    accepts n%"Script" u%"a /*\n*/ --> b\n+1" = some true ∧
    accepts n%"FunctionBody" u%"a <!-- b" = some true ∧
    accepts n%"Script" u%"a-->0" = some true ∧
    accepts n%"Script" u%"a; --> b" = some false ∧
    accepts n%"Module" u%"<!-- a\nb;" = some false ∧
    accepts n%"Module" u%"a\n--> b" = some false ∧
    accepts n%"Module" u%"a<!--b" = some true := by
  each_program

/-- spec 015 FR1, FR14: a function declaration can be a clause of an `if` statement in code that is not strict (§B.3.3);
no other kind of function can, and no other statement has one. -/
theorem if_function_cases :
    accepts n%"Script" u%"if (a) function f() {}" = some true ∧
    accepts n%"Script" u%"if (a) function f() {} else b;" = some true ∧
    accepts n%"Script" u%"if (a) b; else function f() {}" = some true ∧
    accepts n%"Script" u%"if (a) function f() {} else function g() {}" = some true ∧
    accepts n%"Script" u%"if (a) function f() { 'use strict' }" = some true ∧
    accepts n%"Script" u%"'use strict'; if (a) function f() {}" = some false ∧
    accepts n%"Script" u%"function g() { 'use strict'; if (a) function f() {} }" = some false ∧
    accepts n%"Module" u%"if (a) function f() {}" = some false ∧
    accepts n%"Script" u%"if (a) function* f() {}" = some false ∧
    accepts n%"Script" u%"if (a) async function f() {}" = some false ∧
    accepts n%"Script" u%"if (a) class C {}" = some false ∧
    accepts n%"Script" u%"while (a) function f() {}" = some false := by
  each_program

/-- spec 015 FR1, FR14: the variable of a `for`-`in` statement can have an initializer (§B.3.5), and nothing else can;
that code is not strict is an early error rule. -/
theorem for_in_initializer_cases :
    accepts n%"Script" u%"for (var a = 0 in b);" = some true ∧
    accepts n%"Script" u%"for (var a = (0 in b) in c);" = some true ∧
    accepts n%"Script" u%"for (let a = 0 in b);" = some false ∧
    accepts n%"Script" u%"for (var [a] = 0 in b);" = some false ∧
    accepts n%"Script" u%"for (var a = 0 of b);" = some false := by
  each_program

/-- The first `if` statement in a script: its alternative, and its clause after the condition. -/
def clause (src : Utf16) : Option (Name × ParseNode) :=
  match edition.parse n%"Script" 0 false src.units with
  | .ok n => (Es2026.Test.collect (fun n => if n.isInstance n%"IfStatement" then [n] else []) n).head?.bind
      fun n => (n.kids[4]?).map fun k => (n.alt, k)
  | .error _ => none

/-- The alternatives and ranges from a node down to a |FunctionDeclaration|, with one node in each of them. -/
def down : Nat → ParseNode → List (Name × Nat × Nat)
  | 0, _ => []
  | f + 1, n => (n.alt, n.start, n.stop) :: if n.isInstance n%"FunctionDeclaration" then [] else
      match n.kids.filter fun k => !Nat.beq k.alt 0 with
      | [k] => down f k
      | _ => []

/-- spec 015 FR4, FR8, FR14: the function is “the sole |StatementListItem| of a |BlockStatement| occupying that position
in the source text” (§B.3.3): the `if` statement matches the alternative with a |Statement| there, and the nodes of
the block have the range of the function. -/
theorem if_function_block :
    (clause u%"if (a) function f() {}").map (fun x => (x.1, down 9 x.2)) = some (n%"IfStatement.2",
      [(n%"Statement.1", 7, 22), (n%"BlockStatement.1", 7, 22), (n%"Block.1", 7, 22),
       (n%"StatementList.1", 7, 22), (n%"StatementListItem.2", 7, 22), (n%"Declaration.1", 7, 22),
       (n%"HoistableDeclaration.1", 7, 22), (n%"FunctionDeclaration.1", 7, 22)]) ∧
    (clause u%"if (a) function f() {} else b;").map (·.1) = some n%"IfStatement.1" := by
  each_program

/-- spec 015 FR8: every node has a number of its own, those of the block too. -/
theorem if_function_numbers :
    (match edition.parse n%"Script" 0 false u%"if (a) function f() {} else function g() {}".units with
    | .ok n => decide (Es2026.Test.collect (fun n => if Nat.beq n.alt 0 then [] else [n.id]) n).Nodup
    | .error _ => false) = true := by
  decide +kernel

end EcmaParse.Es2026.AnnexB.Test
