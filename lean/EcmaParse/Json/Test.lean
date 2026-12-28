import Ecma.Utf16
import EcmaParse.Json.Grammar

/-!
# Tests of the grammar of JSON
-/

namespace EcmaParse.Json
open Ecma Ecma.Notation

/-- The right-hand sides of a nonterminal. -/
def rightHandSides (nt : Name) : List (List Symbol) :=
  ((productions.find? nt).map fun p => p.alternatives.map (·.symbols)).getD []

/-- spec 015 FR9: the two examples of ECMA-404, §4: “`JSONObject : { }` is actually `JSONObject : { JSONWhiteSpace? }` and
`JSONMemberList : JSONMemberList , JSONMember` is actually `JSONMemberList : JSONMemberList JSONWhiteSpace? , JSONWhiteSpace?
JSONMember`”. -/
theorem white_space_cases :
    let space : Symbol := .opt (.nonterminal n%"JSONWhiteSpace" [])
    (rightHandSides n%"JSONObject")[0]? = some [.terminal [0x7B], space, .terminal [0x7D]] ∧
    (rightHandSides n%"JSONMemberList")[1]? =
      some [.nonterminal n%"JSONMemberList" [], space, .terminal [0x2C], space, .nonterminal n%"JSONMember" []] :=
  ⟨rfl, rfl⟩

/-- Whether a text, in UTF-16 code units, is a JSON text; `none` when the parser has no answer. -/
def isJson (text : List Nat) : Option Bool :=
  match lexer.whole n%"JSONText" 0 (decode 0 text) with
  | some (.ok t) => some t.isSome
  | _ => none

/-- spec 015 FR9 (§25.5.2.1): valid JSON texts, as ECMA-404 specifies them. A string can have any code point but for the
quotation mark, the reverse solidus and those up to U+001F, so also U+007F, U+2028 and a surrogate that stands alone. -/
theorem json_texts :
    ([u%"{}", u%" [ ] ", u%"[1, -0, 2.50e+10, 0E-1]", u%"{\"a\": {\"\\u0041\": [true, false, null]}, \"b\": \"/\\/\"}",
      u%"0", u%"\"\"", u%"\t\n\r [\t1\n,\r2 ]", u%"{ \"a\" : 1 , \"a\" : { } }"].map Utf16.units ++
      [[0x22, 0x7F, 0x2028, 0xD800, 0x22], [0x22, 0xD83D, 0xDE00, 0x22]]).all (fun s => isJson s == some true) = true := by
  decide +kernel

/-- spec 015 FR9 (§25.5.2.1): texts that are not JSON, most of which JavaScript would read. -/
theorem not_json_texts :
    ([u%"", u%" ", u%"{", u%"[1,]", u%"[,1]", u%"{\"a\":1,}", u%"{a:1}", u%"'a'", u%"01", u%"-", u%"- 1", u%"1.", u%".5", u%"1e",
      u%"+1", u%"tru", u%"truee", u%"t rue", u%"1 2", u%"[1}", u%"\"\t\"", u%"\"\\x41\"", u%"\"\\u004\"", u%"\"a", u%"NaN",
      u%"[1 2]", u%"{\"a\" 1}", u%"[]]", u%"undefined", u%"1n", u%"0x1", u%"/**/1"].map Utf16.units ++
      [[0xA0, 0x31], [0xFEFF, 0x31], [0x0B, 0x31], [0x22, 0x1F, 0x22]]).all (fun s => isJson s == some false) = true := by
  decide +kernel

end EcmaParse.Json
