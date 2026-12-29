import Ecma.Gen.Es2026.Clauses.RegexpRegularExpressionObjects
import Ecma.Gen.Es2026.Clauses.SourceText
import Ecma.Meta.Decide
import EcmaEngine.StepsTest

/-!
# Matches from inside of a surrogate pair

The kernel runs RegExpBuiltinExec with the matchers of §22.2.2.7 for characters and for back references, with each profile (spec 010
FR7, DIFFERENCES.md). Whole patterns are in `tests/profiles/`.
-/

namespace EcmaEngine.PairsTest

open Ecma Ecma.Notation Machine EcmaEngine.Test EcmaEngine.StepsTest

def closure (params captures : List Name) (steps : List Notation.Step) : Expr :=
  .closure false (params.map fun x => { name := x }) captures steps

/-- The RegExp Record of the flag `u`. -/
def flagU : Expr := .record n%"RegExp Record"
  [n%"IgnoreCase", n%"Multiline", n%"DotAll", n%"Unicode", n%"UnicodeSets", n%"CapturingGroupsCount"]
  [.lit (.bool false), .lit (.bool false), .lit (.bool false), .lit (.bool true), .lit (.bool false), num 0]

/-- `.` with the flag `s`: a character. -/
def character : Expr :=
  .call n%"CharacterSetMatcher" [flagU, .prim .allCodePoints [], .lit (.bool false), .lit (.enum n%"forward")]

/-- `(?:)`: nothing. -/
def nothing : Expr := .call n%"Nothing" []

/-- `(?!.)` in front of a matcher: there is no character behind this place. -/
def noCharacter (m : Expr) : Expr := .call n%"NoCharacter" [character, m]

/-- `\1`, for a group that has not matched. -/
def backReference : Expr := .call n%"BackreferenceMatcher" [flagU, .list [num 1], .lit (.enum n%"forward")]

/-- What `exec` finds in `😀x`, that is, in three code units, from this *"lastIndex"* on: its *"index"* and the length of its text, as the
two digits of a number. -/
def exec (lastIndex : Int) (matcher : Expr) : List End :=
  let regExp := object n%"R" [(n%"OriginalFlags", .lit (.string u%"gu")), (n%"RegExpMatcher", .call n%"MatcherOf" [matcher]),
    (n%"RegExpRecord", flagU)]
  let found := field n%"O" n%"Found"
  let keeps : Alg := { alg n%"CreateDataPropertyOrThrow" [n%"O", n%"P", n%"V"] [
    .if_ 1 (.is (var n%"P") (.lit (.string u%"index"))) [.set 1 found (.prim .mul [num 10, .prim .toMath [var n%"V"]])] [],
    .if_ 2 (.is (var n%"P") (.lit (.string u%"0"))) [.set 2 found (.prim .add [found, .prim .stringLength [var n%"V"]])] [],
    .return_ 3 none_] with completion := true }
  let state (input index captures : Expr) : Expr := .record n%"MatchState" [n%"Input", n%"EndIndex", n%"Captures"] [input, index, captures]
  byProfile [Ecma.Gen.Es2026.«RegExpBuiltinExec», Ecma.Gen.Es2026.«CharacterSetMatcher», Ecma.Gen.Es2026.«BackreferenceMatcher»,
      Ecma.Gen.Es2026.«Canonicalize», Ecma.Gen.Es2026.«HasEitherUnicodeFlag», Ecma.Gen.Es2026.«AdvanceStringIndex»,
      Ecma.Gen.Es2026.«GetStringIndex», Ecma.Gen.Es2026.«GetMatchString», Ecma.Gen.Es2026.«StringToCodePoints»,
      Ecma.Gen.Es2026.«CodePointAt», Ecma.Gen.Es2026.«UTF16SurrogatePairToCodePoint», keeps,
      -- `Pattern :: Disjunction` (§22.2.2.2), with a group that has not matched and that nobody asks for afterwards
      gives n%"MatcherOf" [n%"m"] (closure [n%"input", n%"index"] [n%"m"] [.return_ 1 (.apply (var n%"m") [
        state (var n%"input") (var n%"index") (.list [none_]),
        closure [n%"y"] [] [.return_ 1 (state (field n%"y" n%"Input") (field n%"y" n%"EndIndex") (.list []))]])]),
      gives n%"Nothing" [] (closure [n%"x", n%"c"] [] [.return_ 1 (.apply (var n%"c") [var n%"x"])]),
      gives n%"NoCharacter" [n%"m", n%"rest"] (closure [n%"x", n%"c"] [n%"m", n%"rest"] [
        .let_ 1 n%"r" (.apply (var n%"m") [var n%"x", closure [n%"y"] [] [.return_ 1 (var n%"y")]]),
        .if_ 2 (.is (var n%"r") (.lit (.enum n%"failure"))) [.return_ 2 (.apply (var n%"rest") [var n%"x", var n%"c"])] [],
        .return_ 3 (.lit (.enum n%"failure"))]),
      completes n%"Get" [n%"O", n%"P"] (num lastIndex), completes n%"ToLength" [n%"argument"] (.prim .toNumber [var n%"argument"]),
      completes n%"Set" [n%"O", n%"P", n%"V", n%"Throw"] none_, gives n%"HasGroupNames" [n%"R"] (.lit (.bool false)),
      completes n%"ArrayCreate" [n%"length"] (.prim .newObject [.list [.lit (.field n%"Found")]])]
    (main regExp (.field (.returnIfAbrupt
      (.call n%"RegExpBuiltinExec" [var n%"R", .lit (.string (.ofUnits [0xD83D, 0xDE00, 0x78]))])) n%"Found"))

/-- The index and the length with each profile: V8, SpiderMonkey, JavaScriptCore, test262, and ES2026's text. -/
def found (is : List Int) : List End := is.map fun i => .returns (.integer i)

/-- spec 010 FR7 (§22.2.7.2, `last-index-inside-a-pair`, `empty-match-inside-a-pair`): a match of a character from between the two halves of
a pair has the whole pair, and its index is that of the first half. As ES2026 writes the steps, its text is the second half alone.
JavaScriptCore finds the next character. -/
theorem a_match_has_whole_characters : exec 1 character = found [02, 02, 21, 02, 02] := by kernel_decides

/-- spec 010 FR7, spec 012 FR8 (§22.2.7.2, `last-index-inside-a-pair`, `pair-around-last-index`): what matches nothing does so at the first
half, where ES2026's steps stop at an assertion, and in JavaScriptCore between the halves. -/
theorem nothing_matches_at_the_whole_pair : exec 1 nothing = found [00, 00, 10, 00, 00] := by kernel_decides

/-- spec 010 FR7, spec 012 FR8 (§22.2.7.2, §22.2.2.7.1, `empty-match-inside-a-pair`): V8 and JavaScriptCore find no character between the
two halves of a pair, and so a match of nothing where none may follow. The others have no such place, and go on to the end. -/
theorem a_match_between_the_halves : exec 0 (noCharacter nothing) = found [10, 30, 10, 30, 30] := by kernel_decides

/-- spec 010 FR7, spec 012 FR8 (§22.2.2.7.2, `back-reference-inside-a-pair`): a back reference to a group that has not matched matches
nothing, but between the halves V8 does not match it at all. -/
theorem a_back_reference_between_the_halves : exec 0 (noCharacter backReference) = found [30, 30, 10, 30, 30] := by
  kernel_decides

end EcmaEngine.PairsTest
