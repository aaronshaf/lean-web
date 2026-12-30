import Ecma.Meta.Decide
import Ecma.Meta.Link
import EcmaEngine.Test
import EcmaParse.Es2026.AnnexB.Parser

/-!
# Patterns that are matched

The kernel parses a pattern, compiles it with the steps of §22.2.2 and matches a text with it, as RegExpInitialize and
RegExpBuiltinExec do. The patterns are those that ES2026's text has no answer for, or another one than engines (spec 010 FR7,
DIFFERENCES.md).
-/

namespace EcmaParse.Es2026.AnnexB.MatchTest
open Ecma Ecma.Notation EcmaEngine.Test

/-- The end of the match at the start of _S_, or -1 when there is none, or -2 when the pattern has an error. _u_, _v_ and _i_
are the flags. An error is an object of a realm, which has only the prototype for it. -/
def matchAt : Alg := alg n%"MatchAt" [n%"P", n%"S", n%"u", n%"v", n%"i"] [
  .let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")]),
  .set 2 (.field (var n%"realm") n%"Intrinsics") (.prim .newRecord [.lit (.enum n%"Record")]),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"SyntaxError.prototype") (.lit .null),
  .let_ 4 n%"context" (.prim .newContext []),
  .set 5 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
  .act 6 .pushContext [var n%"context"],
  .let_ 7 n%"pattern" (.call n%"ParsePattern" [var n%"P", var n%"u", var n%"v"]),
  .if_ 8 (.isA (var n%"pattern") (.kind .list)) [.return_ 0x0800 (num (-2))] [],
  .let_ 9 n%"rer" (.record n%"RegExp Record"
    [n%"IgnoreCase", n%"Multiline", n%"DotAll", n%"Unicode", n%"UnicodeSets", n%"CapturingGroupsCount"]
    [var n%"i", .lit (.bool false), .lit (.bool false), var n%"u", var n%"v",
      .call n%"CountLeftCapturingParensWithin" [var n%"pattern"]]),
  .let_ 10 n%"matcher" (.sdo n%"CompilePattern" (var n%"pattern") [var n%"rer"]),
  .if_ 11 (.is (.call n%"HasEitherUnicodeFlag" [var n%"rer"]) (.lit (.bool true)))
    [.let_ 0x0B00 n%"input" (.call n%"StringToCodePoints" [var n%"S"])]
    [.let_ 0x0C00 n%"input" (.prim .codeUnits [var n%"S"])],
  .let_ 13 n%"r" (.apply (var n%"matcher") [var n%"input", num 0]),
  .if_ 14 (.is (var n%"r") (.lit (.enum n%"failure"))) [.return_ 0x0E00 (num (-1))] [],
  .return_ 15 (.field (var n%"r") n%"EndIndex")]

-- ES2026 with this operation.
set_option maxRecDepth 100000 in
link_literal Es := [Ecma.Gen.Es2026.AnnexB.program, { algs := .ofEntries [(matchAt.id, matchAt)] }]

abbrev M : Model := EcmaEngine.model .test262

/-- A match of a pattern at the start of a text. -/
structure Case where
  pattern : Utf16
  text : Utf16
  u : Bool := false
  v : Bool := false
  i : Bool := false

def Case.start (P : Machine.Program) (c : Case) : Except Stop (Machine.Config M (host .test262)) :=
  Machine.start P (host .test262) n%"MatchAt" [.text (M.strLit c.pattern), .str (M.strLit c.text), .bool c.u, .bool c.v, .bool c.i] (0 : Nat)

/-- What `matchAt` gives. -/
def Case.result (P : Machine.Program) (c : Case) : Option Int :=
  match c.start P with
  | .error _ => none
  | .ok c => match Machine.run 5000 P (host .test262) c [] with
    | .done (.math (.int n)) _ _ => some n
    | _ => none

/-- Patterns of properties, and what they give. -/
def properties : List (Case × Int) := [
  ({ pattern := u%"\\p{AHex}", text := u%"a", u := true }, 1),
  ({ pattern := u%"[\\p{Lt}&&\u01C6]", text := u%"\u01C6", v := true, i := true }, 1)]

/-- Patterns that only Annex B has, and what they give: with modifiers, -/
def modifiers : List (Case × Int) := [
  ({ pattern := u%"(?ii:a)", text := u%"a" }, -2),
  ({ pattern := u%"(?i-i:a)", text := u%"a" }, -2),
  ({ pattern := u%"(?-:a)", text := u%"a" }, -2),
  ({ pattern := u%"(?i-:a)", text := u%"A" }, 1)]

/-- with a `\` in front of `c`, -/
def backslashes : List (Case × Int) := [
  ({ pattern := u%"[\\c]", text := u%"\\", u := true }, -2),
  ({ pattern := u%"[\\c]", text := u%"\\" }, 1),
  ({ pattern := u%"[\\c1-\\c5]", text := u%"\u0015" }, 1)]

/-- and with a quantifier after a lookahead. -/
def quantified : List (Case × Int) := [
  ({ pattern := u%"(?=a)*a", text := u%"a" }, 1),
  ({ pattern := u%"(?!a){2}b", text := u%"b" }, 1)]

/-- The algorithms that these matches run. -/
def used : List AlgId :=
  let P := lower Es edition.ops
  (properties ++ modifiers ++ backslashes ++ quantified).foldl (fun seen (c, _) => match c.start P with
    | .ok c => Meta.calledBy P 5000 c 0 seen
    | .error _ => seen) []

literal_program Es2026 := lower Es edition.ops for used

/-- Whether these patterns give what is beside them. -/
def allGive (cases : List (Case × Int)) : Bool :=
  let P := lower Es edition.ops
  cases.all fun (c, n) => match c.result P with
    | some m => m == n
    | none => false

/-- spec 010 FR7 (§22.2.2.9, `lone-unicode-property`, `lone-general-category`): `\p{AHex}` is a property, which ES2026 asks the values
of General_Category for before that, with an assertion that fails; and `\p{Lt}` matches what folds to one of its characters. -/
theorem lone_properties : allGive properties = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

/-- spec 010 FR7 (§B.1.2, `annex-b-modifier-errors`): the errors for modifiers hold in Annex B's alternatives too. -/
theorem modifiers_have_their_errors : allGive modifiers = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

/-- spec 010 FR7 (§B.1.2, §B.1.2.3, `backslash-c-in-a-class`, `control-letter-in-a-range`): a `\` in front of `c` stands for itself in a
class, but not with the flag `u`, and `\c1` can be an end of a range. -/
theorem backslash_c_in_a_class : allGive backslashes = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

/-- spec 010 FR7 (§B.1.2, `annex-b-quantified-assertion`): a lookahead can have a quantifier. -/
theorem lookaheads_have_quantifiers : allGive quantified = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

end EcmaParse.Es2026.AnnexB.MatchTest
