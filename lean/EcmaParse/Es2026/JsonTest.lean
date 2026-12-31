import Ecma.Meta.Decide
import Ecma.Meta.Link
import EcmaEngine.Test
import EcmaParse.Es2026.Parser
import EcmaParse.Json.TextTest

/-!
# What the strings of a JSON text stand for

ECMA-404 says which characters an escape sequence represents, and leaves what is done with a text to others. ECMA-262 does it with ParseJSON (§25.5.2.1), which `JSON.parse` calls: it
checks that the text is one, and evaluates it as an expression. Here the kernel runs these steps, from the text to the String that they give.
-/

namespace EcmaParse.Es2026.JsonTest
open Ecma Ecma.Notation EcmaEngine.Test Ecma.Gen.Ecma404

/-- What ParseJSON gives for _S_, in a realm with nothing in it. -/
def readText : Alg := { alg n%"ReadText" [n%"S"] [
  .let_ 1 n%"context" (.prim .newContext []),
  .set 1 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (.prim .newRecord [.lit (.enum n%"Realm Record")]),
  .set 1 (.prim .component [var n%"context", .lit (.enum n%"ScriptOrModule")]) (.lit .null),
  .act 1 .pushContext [var n%"context"],
  .let_ 2 n%"result" (.returnIfAbrupt (.call n%"ParseJSON" [var n%"S"])),
  .return_ 3 (.field (var n%"result") n%"Value")] with completion := true }

-- ES2026 with this operation.
set_option maxRecDepth 100000 in
link_literal Es := [Ecma.Gen.Es2026.program, { algs := .ofEntries [(readText.id, readText)] }]

abbrev M : Model := EcmaEngine.model .test262

def start (P : Machine.Program) (s : List Nat) : Except Stop (Machine.Config M (host .test262)) :=
  Machine.start P (host .test262) n%"ReadText" [.str (M.strOfUnits s)] (0 : Nat)

/-- The code units of the String that ParseJSON gives for a text, or nothing where it gives none. -/
def stringOf (P : Machine.Program) (s : List Nat) : Option (List Nat) :=
  match start P s with
  | .error _ => none
  | .ok c => match Machine.run 100000 P (host .test262) c [] with
    | .done (.completion t (.str v) _) _ _ => if Nat.beq t n%"normal" then some (M.strUnits v) else none
    | _ => none

/-- A text of one string. -/
def quoted (inside : List Nat) : List Nat := [0x22] ++ inside ++ [0x22]

/-- `\u` and four digits. -/
def escape (digits : List Nat) : List Nat := [0x5C, 0x75] ++ digits

/-- Texts and the Strings that they stand for, by what §9 of ECMA-404 says: each escape sequence of its Table 3; and the example with a single reverse solidus, both ways. -/
def escapes : List (List Nat × List Nat) :=
  «table-escape-sequences».map (fun (sequence, character) => (Json.pointsOf sequence, Json.pointsOf character)) ++ [([0x5C, 0x5C], [0x5C]), (escape [0x30, 0x30, 0x35, 0x43], [0x5C])]

/-- Hexadecimal escape sequences with their code points: the 22 digits, each once and in the order of what they stand for, and a one at each of the four places. -/
def hexadecimal : List (List Nat × List Nat) :=
  [([0x30, 0x31, 0x32, 0x33], 0x0123), ([0x34, 0x35, 0x36, 0x37], 0x4567), ([0x38, 0x39, 0x41, 0x42], 0x89AB), ([0x43, 0x44, 0x45, 0x46], 0xCDEF), ([0x61, 0x62, 0x63, 0x64], 0xABCD), ([0x65, 0x66, 0x30, 0x30], 0xEF00),
    ([0x31, 0x30, 0x30, 0x30], 0x1000), ([0x30, 0x31, 0x30, 0x30], 0x0100), ([0x30, 0x30, 0x31, 0x30], 0x0010), ([0x30, 0x30, 0x30, 0x31], 0x0001)].map fun (digits, c) => (escape digits, [c])

/-- The four cases of §9 that "all produce the same result", -/
def solidus : List (List Nat) := [escape [0x30, 0x30, 0x32, 0x46], escape [0x30, 0x30, 0x32, 0x66], [0x5C, 0x2F], [0x2F]]

/-- and the G clef character (U+1D11E) by itself and as "the UTF-16 surrogate pair corresponding to the code point"; the first and the last code point that has one. -/
def pairs : List (List Nat × Nat) := [(escape [0x44, 0x38, 0x33, 0x34] ++ escape [0x44, 0x44, 0x31, 0x45], 0x1D11E), (escape [0x64, 0x38, 0x30, 0x30] ++ escape [0x64, 0x63, 0x30, 0x30], 0x10000),
  (escape [0x44, 0x42, 0x46, 0x46] ++ escape [0x44, 0x46, 0x46, 0x46], 0x10FFFF)]

/-- What must be a String of its own: half of a pair, and two halves the wrong way round. -/
def halves : List (List Nat × List Nat) := [(escape [0x44, 0x38, 0x33, 0x34], [0xD834]), (escape [0x44, 0x44, 0x31, 0x45] ++ escape [0x44, 0x38, 0x33, 0x34], [0xDD1E, 0xD834])]

/-- The algorithms that these runs use. -/
def used : List AlgId :=
  let P := lower Es edition.ops
  let texts : List (List Nat) := escapes.map Prod.fst ++ hexadecimal.map Prod.fst ++ solidus ++ pairs.map Prod.fst ++ halves.map Prod.fst
  match start P (quoted texts.flatten) with
  | .ok c => Meta.calledBy P 100000 c 0 []
  | .error _ => []

literal_program Es2026 := lower Es edition.ops for used

/-- Whether these texts, one behind the other in one string, give the Strings beside them in one: each stands for what it does wherever it is. -/
def allGive (cases : List (List Nat × List Nat)) : Bool := stringOf (lower Es edition.ops) (quoted (cases.flatMap (·.1))) == some (cases.flatMap (·.2))

/-- spec 015 FR9 (ECMA-404, §9), Table 3 and the example behind it: each escape sequence of the table represents the character of its row, "a string containing only a single reverse solidus character may be represented as
`"\\"`", and as `"\u005C"`. -/
theorem escapes_represent_their_characters : allGive escapes = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

/-- spec 015 FR9 (ECMA-404, §9): "Any code point may be represented as a hexadecimal escape sequence": four digits "that encode the code point", each worth 16 times as much as the one behind it, with the letters in both cases
meaning the same. -/
theorem hexadecimal_escapes_encode_a_code_point : allGive hexadecimal = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

/-- spec 015 FR9 (ECMA-404, §9): "The following four cases all produce the same result": `"\u002F"`, `"\u002f"`, `"\/"` and `"/"`. -/
theorem four_cases_of_a_solidus : allGive (solidus.map (·, [0x2F])) = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

/-- spec 015 FR9 (ECMA-404, §9): "a string containing only the G clef character (U+1D11E) may be represented as `"\uD834\uDD1E"`", and so for every code point beyond U+FFFF. "Whether a processor of JSON texts interprets such
a surrogate pair as a single code point or as an explicit surrogate pair is a semantic decision": a String has code units (§6.1.4 of ECMA-262), so it is both, and half of a pair is one, too. -/
theorem surrogate_pairs_are_code_points : allGive (pairs.map (fun (text, c) => (text, Json.unitsOf c)) ++ halves) = true := by
  unfold allGive
  rw [Es2026.eq_lower]
  kernel_decides

end EcmaParse.Es2026.JsonTest
