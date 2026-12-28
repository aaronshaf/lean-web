import Protocol.Json

/-! # Strings in JSON -/

namespace Protocol.Json.Test

/-- The string that a text of JSON is, as the numbers of its characters. -/
def string (text : String) : Option (List Nat) := match read text with
  | .ok (.str s) => some (s.toList.map Char.toNat)
  | _ => none

/-- What is wrong with a text of JSON. -/
def wrong (text : String) : Option String := match read text with
  | .error why => some why
  | .ok _ => none

/-- spec 004 FR18: what the strings of a request say: characters as they are, those that a backslash and a letter stand for, and
those that have a number, which is a pair of surrogates for the ones above U+FFFF. A string ends at its quote. -/
theorem strings_of_requests :
    string "\"\"" = some [] ∧ string "\"a é 😀/\"" = some [97, 32, 233, 32, 0x1F600, 47] ∧
    string "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"" = some [34, 92, 47, 8, 12, 10, 13, 9] ∧
    string "\"\\u0041\\u00e9\\uFFFD\\u0000x\"" = some [65, 233, 0xFFFD, 0, 120] ∧
    string "\"\\uD83D\\ude00\\uD800\\uDC00\\udbff\\udfff\"" = some [0x1F600, 0x10000, 0x10FFFF] ∧
    -- a key and the strings of a list
    ((read "{\"a\\\"b\":[\"c\",\"\"]}").toOption.bind (·.field? "a\"b")).bind (·.arr?.map (·.map str?)) = some [some "c", some ""] := by
  decide +kernel

/-- spec 004 FR18: a request with a string that JSON does not have, or that Lean cannot hold, says what is wrong. -/
theorem strings_that_are_refused :
    (["\"", "\"a", "\"a\\", "\"\\\""].map wrong).all (· = some "unterminated string") ∧
    (["\"\\u", "\"\\u12\"", "\"\\u12G4\"", "\"\\uD83D\\u12\"", "\"\\uD83D\\uDE0\""].map wrong).all (· = some "bad \\u escape") ∧
    (["\"\\uD83D\"", "\"\\uD83Dx\"", "\"\\uDE00\"", "\"\\uDE00\\uD83D\"", "\"\\uD83D\\u0041\"", "\"\\uD83D\\uE000\"", "\"\\uD83D\\n\""].map
      wrong).all (· = some "lone surrogate in a string") ∧
    (["\"\\x\"", "\"\\'\"", "\"\\U0041\""].map wrong).all (· = some "unknown escape in a string") ∧
    (["\"\n\"", "\"\x00\"", "\"\x1f\""].map wrong).all (· = some "control character in a string") := by
  decide +kernel

end Protocol.Json.Test
