import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Meta.Decide
import EcmaParse.Es2026.Test

/-!
# Tests of which nodes have to answer early error rules

What a cover grammar is for was parsed twice, and the rules apply to both parses (§5.1.4), but for two of an |ObjectLiteral| (§13.2.5.1). The programs
that this refuses are in `tests/profiles/early-errors-of-a-first-parse.js`.
-/

namespace EcmaParse.Es2026.EarlyErrorsTest
open Ecma Ecma.Notation

/-- The nodes of some nonterminals whose early error rules a script has to answer: the alternative, where the node starts, and its parameters. -/
def asked (nts : List Name) (src : Utf16) : Option (List (Name × Nat × Nat)) :=
  match Test.script src with
  | .ok n => some <| (n.earlyErrorNodes false []).filterMap fun
      | .node i alt args strict start stop kids covers =>
        if (ParseNode.node i alt args strict start stop kids covers).isInstanceOfAny nts then some (alt, start, args) else none
      | _ => none
  | .error _ => none

/-- spec 015 FR4, FR5 (§5.1.4): “All Early Error rules for _N_ and its derived productions also apply to the _N_ that is covered by _P_”, beside
those of what _P_ was first parsed as. In a generator the `a` in the head of an async arrow function is a name for both parses. The first has [Yield]
and the second [Await], which are 1 and 2 here. A node that both parses have, as in `(a)`, has to answer once. -/
theorem both_parses_have_rules :
    asked [n%"IdentifierReference", n%"BindingIdentifier"] u%"function* g() { async (a) => 1 }" =
      some [(n%"BindingIdentifier.1", 10, 0), (n%"IdentifierReference.1", 16, 1), (n%"IdentifierReference.1", 23, 1),
        (n%"BindingIdentifier.1", 23, 2)] ∧
    asked [n%"IdentifierReference"] u%"(a)" = some [(n%"IdentifierReference.1", 1, 0)] ∧
    asked [n%"IdentifierReference"] u%"async(a)" =
      some [(n%"IdentifierReference.1", 0, 0), (n%"IdentifierReference.1", 6, 0)] := by
  kernel_decides

/-- `asked` about object literals. -/
def ofLiterals : (src : Utf16) → Option (List (Name × Nat × Nat)) := asked [n%"ObjectLiteral", n%"PropertyDefinition"]

/-- spec 015 FR4, FR5 (§13.2.5.1): “When |ObjectLiteral| appears in a context where |ObjectAssignmentPattern| is required the following Early Error
rules are *not* applied”, nor “when initially parsing” what can be the head of an arrow function. So `a = 1` in an |ObjectLiteral| and two entries
for *"__proto__"* have to answer only where the last parse has them. A method has to answer in both. -/
theorem first_parses_of_object_literals :
    ofLiterals u%"({a = 1} = b)" = some [] ∧ ofLiterals u%"({a = 1}) => b" = some [] ∧ ofLiterals u%"async ({a = 1}) => b" = some [] ∧
    ofLiterals u%"({a = 1})" = some [(n%"ObjectLiteral.2", 1, 0), (n%"PropertyDefinition.2", 2, 0)] ∧
    ofLiterals u%"[{a = 1}.b] = c" = some [(n%"ObjectLiteral.2", 1, 0), (n%"PropertyDefinition.2", 2, 0)] ∧
    ofLiterals u%"[{a() {}}.b] = c" =
      some [(n%"PropertyDefinition.4", 2, 0), (n%"ObjectLiteral.2", 1, 0), (n%"PropertyDefinition.4", 2, 0)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_decides

/-- spec 015 FR5 (§13.2.5.1): the rules of that clause that come after its sentence about patterns are those that `exceptAtFirst` names, and these
alternatives have no others. Before it are the rules for a |MethodDefinition|. -/
theorem excepted_alternatives : [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program].all (fun P =>
    let here := P.earlyErrors.toList.filter fun (_, cases) =>
      cases.any fun c => Nat.beq c.clause n%"sec-object-initializer-static-semantics-early-errors"
    decide (here.map (·.1) = [n%"ObjectLiteral.2", n%"ObjectLiteral.3", n%"PropertyDefinition.2", n%"PropertyDefinition.4"]) &&
      decide ((P.earlyErrors.toList.map (·.1)).filter ParseNode.exceptAtFirst =
        [n%"ObjectLiteral.2", n%"ObjectLiteral.3", n%"PropertyDefinition.2"]) &&
      (here.all fun (_, cases) => decide (cases.length = 1))) = true := by
  kernel_decides

end EcmaParse.Es2026.EarlyErrorsTest
