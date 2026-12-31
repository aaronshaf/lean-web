import Ecma.Machine.Eval
import EcmaParse.Json.Test

/-!
# What ECMA-404 says of its grammar

The third edition gives the syntax of JSON twice: by productions, from which the parser is made, and in sentences, with three tables. Here the kernel holds the productions against the
sentences: on every text of a few characters that decide something, and on the tables with all of their rows.
-/

namespace EcmaParse.Json
open Ecma Ecma.Notation Ecma.Gen.Ecma404

/-- What the value of a JSON text is, by the name of the alternative of |JSONValue|, or nothing where the text is none. -/
def valueOf (cps : List Nat) : Option Name :=
  match lexer.whole n%"JSONText" 0 (decode 0 cps) with
  | some (.ok (some (.node _ _ [_, .node value _ _, _]))) => some value
  | _ => none

/-- Every text of at most `n` of these pieces. -/
def texts (pieces : List (List Nat)) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [] :: pieces.flatMap fun piece => (texts pieces n).map (piece ++ ·)

/-! ## Tokens (§4) -/

/-- The terminals of all productions but those that make up a string, a number and white space, each once. -/
def terminals : List (List Nat) :=
  let inside := [n%"JSONString", n%"JSONNumber", n%"JSONFraction", n%"JSONExponent", n%"JSONInteger", n%"JSONStringCharacter", n%"JSONEscapeSequence", n%"JSONWhiteSpaceChar",
    n%"JSONExponentIndicator", n%"JSONSign", n%"JSONDigit", n%"NonZeroDigit", n%"JSONEscapeCharacter", n%"JSONHexDigit", n%"JSONSourceCharacter"]
  (Gen.Ecma404.productions.toList.filter fun (nt, _) => !inside.contains nt).flatMap (fun (_, p) => p.alternatives.flatMap fun a => a.symbols.filterMap fun
    | .terminal cs => some cs
    | _ => none) |>.eraseDups

/-- The code points of a literal. -/
def pointsOf : Lit → List Nat
  | .text cs | .terminal cs => cs
  | .codePoint c => [c]
  | _ => []

/-- spec 015 FR9 (ECMA-404, §4): "The set of tokens includes six structural tokens, strings, numbers, and three literal name tokens": the terminals outside of strings and numbers are the tokens of Tables 1 and 2, and no
other, and each stands for the code points that its row has. -/
theorem tokens_are_those_of_the_tables :
    terminals.length = 9 ∧ (terminals.all fun cs => («table-structural-tokens» ++ «table-literal-tokens»).any fun (token, _) => pointsOf token == cs) = true ∧
    («table-structural-tokens» ++ «table-literal-tokens»).all (fun (token, points) => terminals.contains (pointsOf token) && pointsOf token == pointsOf points) = true ∧
    «table-structural-tokens».length = 6 ∧ «table-literal-tokens».length = 3 ∧
    («table-structural-tokens».all fun (token, _) => isStructural (.terminal (pointsOf token))) = true := by
  decide +kernel

/-- What can stand between two tokens: nothing, the four characters that §4 names, two of them, and others that look like white space elsewhere. -/
def spaces : List (List Nat × Bool) := [([], true), ([0x09], true), ([0x0A], true), ([0x0D], true), ([0x20], true), ([0x20, 0x0A, 0x09, 0x0D], true), ([0x0B], false), ([0x0C], false), ([0xA0], false),
  ([0xFEFF], false), ([0x2028], false), ([0x85], false)]

/-- Texts in pieces, each piece a token. -/
def inTokens : List (List (List Nat)) := [[[0x7B], [0x22, 0x61, 0x22], [0x3A], [0x31], [0x2C], [0x22, 0x62, 0x22], [0x3A], [0x74, 0x72, 0x75, 0x65], [0x7D]], [[0x7B], [0x7D]], [[0x5B], [0x5D]],
  [[0x5B], [0x5B], [0x5D], [0x2C], [0x6E, 0x75, 0x6C, 0x6C], [0x2C], [0x7B], [0x7D], [0x5D]], [[0x2D, 0x31]], [[0x22, 0x22]]]

/-- spec 015 FR9 (ECMA-404, §4): "Any token may be preceded and/or followed by insignificant white space consisting of an arbitrary combination of the following code points: character tabulation (U+0009), line feed (U+000A),
carriage return (U+000D), and space (U+0020)": in front of each token of these texts and behind the last there can be every one of them and several, and nothing else; and the value is the same. -/
theorem white_space_is_insignificant :
    inTokens.all (fun tokens => (List.range (tokens.length + 1)).all fun i => spaces.all fun (space, isAllowed) =>
      let text := (tokens.take i).flatten ++ space ++ (tokens.drop i).flatten
      valueOf text == if isAllowed then valueOf tokens.flatten else none) = true ∧
    inTokens.all (fun tokens => (valueOf tokens.flatten).isSome) = true := by
  decide +kernel

/-! ## Values (§5) to numbers (§8) -/

/-- What a value begins and ends with, by its kind: an object, an array, a number, a string, and the three names. -/
def kinds : List (Name × List Nat) := [(n%"JSONValue.1", [0x7B, 0x7D]), (n%"JSONValue.2", [0x5B, 0x5D]), (n%"JSONValue.3", [0x30]), (n%"JSONValue.4", [0x22, 0x22]), (n%"JSONValue.5", [0x74, 0x72, 0x75, 0x65]),
  (n%"JSONValue.6", [0x66, 0x61, 0x6C, 0x73, 0x65]), (n%"JSONValue.7", [0x6E, 0x75, 0x6C, 0x6C])]

/-- spec 015 FR9 (ECMA-404, §5): "A JSON value can be an object, array, number, string, `true`, `false`, or `null`": |JSONValue| has these seven alternatives, and each is there. -/
theorem seven_kinds_of_values :
    ((Gen.Ecma404.productions.find? n%"JSONValue").map fun p => p.alternatives.map (·.id)) = some (kinds.map (·.1)) ∧
    kinds.all (fun (kind, text) => valueOf text == some kind) = true := by
  decide +kernel

/-- A token of an object or an array. -/
inductive Token where
  | openBrace | closeBrace | openBracket | closeBracket | colon | comma | string | number
deriving DecidableEq

/-- How one is written. -/
def Token.text : Token → List Nat
  | openBrace => [0x7B]
  | closeBrace => [0x7D]
  | openBracket => [0x5B]
  | closeBracket => [0x5D]
  | colon => [0x3A]
  | comma => [0x2C]
  | string => [0x22, 0x61, 0x22]
  | number => [0x31]

/-- Every sequence of at most `n` of these tokens. -/
def sequences (tokens : List Token) : Nat → List (List Token)
  | 0 => [[]]
  | n + 1 => [] :: tokens.flatMap fun token => (sequences tokens n).map (token :: ·)

/-- What §6 calls "name/value pairs", for values that are a string or a number: "A name is a string. A single colon token follows each name, separating the name from the value. A single comma token
separates a value from a following name." -/
def arePairs : List Token → Bool
  | [.string, .colon, value] => value == .string || value == .number
  | .string :: .colon :: value :: .comma :: rest => (value == .string || value == .number) && arePairs rest
  | _ => false

/-- What §7 says of values: "The values are separated by commas." -/
def areValues : List Token → Bool
  | [value] => value == .string || value == .number
  | value :: .comma :: rest => (value == .string || value == .number) && areValues rest
  | _ => false

/-- A sequence of tokens as a text, with a space behind each: `1` and `1` are two numbers then, and not one. -/
def written (tokens : List Token) : List Nat := tokens.flatMap fun token => token.text ++ [0x20]

/-- The code units of a code point. -/
def unitsOf (c : Nat) : List Nat := Machine.Prim.encode [c]

/-- spec 015 FR9 (ECMA-404, §6): "An object structure is represented as a pair of curly bracket tokens surrounding zero or more name/value pairs": between the brackets there can be nothing, or what `arePairs` takes, and no
other sequence of up to four tokens; nor is a sequence with one bracket of the two an object. Two pairs, and one with an object as its value, have more tokens. -/
theorem objects_have_pairs :
    (sequences [.string, .colon, .number, .comma] 4).all (fun inside =>
      (valueOf (written ([.openBrace] ++ inside ++ [.closeBrace])) == some n%"JSONValue.1") == (inside.isEmpty || arePairs inside) &&
      valueOf (written (.openBrace :: inside)) == none && valueOf (written (inside ++ [.closeBrace])) == none) = true ∧
    [[.string, .colon, .number, .comma, .string, .colon, .string], [.string, .colon, .openBrace, .string, .colon, .number, .closeBrace, .comma, .string, .colon, .openBrace, .closeBrace]].all
      (fun inside => valueOf (written ([.openBrace] ++ inside ++ [.closeBrace])) == some n%"JSONValue.1") = true := by
  decide +kernel

/-- spec 015 FR9 (ECMA-404, §6): "The JSON syntax does not impose any restrictions on the strings used as names, does not require that name strings be unique, and does not assign any significance to the ordering of
name/value pairs": what stands for a name is |JSONString|, as everywhere, and the same one can be there twice, also when both are empty. -/
theorem names_are_any_strings :
    ((Gen.Ecma404.productions.find? n%"JSONMember").any fun p => match p.alternatives with
      | [{ guards := [], symbols := [.nonterminal n%"JSONString" [], .terminal [0x3A], .nonterminal n%"JSONValue" []], .. }] => true
      | _ => false) = true ∧
    [u%"{\"a\":1,\"a\":2}", u%"{\"\":1,\"\":1}", u%"{\"\\u0000\":1,\"__proto__\":null}", u%"{\"b\":1,\"a\":1}"].all (fun s => valueOf s.units == some n%"JSONValue.1") = true := by
  decide +kernel

/-- spec 015 FR9 (ECMA-404, §7): "An array structure is a pair of square bracket tokens surrounding zero or more values": between the brackets there can be nothing, or what `areValues` takes, and no other sequence of up to
five tokens. -/
theorem arrays_have_values :
    (sequences [.string, .number, .comma] 5).all (fun inside =>
      (valueOf (written ([.openBracket] ++ inside ++ [.closeBracket])) == some n%"JSONValue.2") == (inside.isEmpty || areValues inside)) = true ∧
    [u%"[[]]", u%"[{},[null,[]],true]", u%"[1,1]", u%"[2,1]"].all (fun s => valueOf s.units == some n%"JSONValue.2") = true ∧
    [u%"[", u%"]", u%"[1", u%"1]", u%"[[]", u%"[]]"].all (fun s => valueOf s.units == none) = true := by
  decide +kernel

/-! ## Numbers (§8) -/

/-- "The digits are the code points U+0030 through U+0039." -/
def isDigit (c : Nat) : Bool := Nat.ble 0x30 c && Nat.ble c 0x39

/-- One or more digits, and what comes behind them. -/
def digits (cs : List Nat) : Option (List Nat) := if (cs.takeWhile isDigit).isEmpty then none else some (cs.dropWhile isDigit)

/-- What §8 says of a number, from left to right: "It may have a preceding minus sign (U+002D)", "a sequence of decimal digits with no superfluous leading zero", "It may have a fractional part prefixed by a
decimal point (U+002E)", "It may have an exponent, prefixed by `e` (U+0065) or `E` (U+0045) and optionally `+` (U+002B) or `-` (U+002D)". -/
def isNumber (cs : List Nat) : Bool :=
  let unsigned := if cs.head? == some 0x2D then cs.drop 1 else cs
  let isShort := unsigned.head? != some 0x30 || (unsigned.takeWhile isDigit).length == 1
  let behind := (digits unsigned).bind fun rest => if rest.head? == some 0x2E then digits (rest.drop 1) else some rest
  let behind := behind.bind fun rest => match rest with
    | [] => some []
    | c :: rest => match c == 0x65 || c == 0x45 with
      | true => digits (if rest.head? == some 0x2B || rest.head? == some 0x2D then rest.drop 1 else rest)
      | false => none
  isShort && behind == some []

/-- spec 015 FR9 (ECMA-404, §8): |JSONNumber| has what these sentences say, and nothing else: on every text of up to four pieces out of a sign, two digits, a point and what an exponent begins with. -/
theorem numbers_are_what_the_text_says :
    (texts [[0x2D], [0x30], [0x31], [0x2E], [0x65], [0x2B]] 4).all (fun cs => (valueOf cs == some n%"JSONValue.3") == isNumber cs) = true ∧
    [u%"-0", u%"10", u%"100", u%"-10.01", u%"1E5", u%"1E+05", u%"1e-10", u%"0.0E-0", u%"9876543210.0123456789e+9876543210"].all
      (fun s => isNumber s.units && valueOf s.units == some n%"JSONValue.3") = true ∧
    [u%"00", u%"-01", u%"01.5", u%"1.e1", u%"1E", u%"1e+", u%"1e1.5", u%"--1", u%"1-1", u%"\u0661", u%"1/2", u%"1:", u%"0b1"].all
      (fun s => !isNumber s.units && valueOf s.units == none) = true := by
  decide +kernel

/-- spec 015 FR9 (ECMA-404, §8): "Numeric values that cannot be represented as sequences of digits (such as Infinity and NaN) are not permitted." -/
theorem no_infinity_and_no_nan :
    [u%"Infinity", u%"-Infinity", u%"+Infinity", u%"NaN", u%"-NaN", u%"infinity", u%"nan", u%"inf", u%"1e", u%"\u221E"].all (fun s => valueOf s.units == none && !isNumber s.units) = true := by
  decide +kernel

/-! ## Strings (§9) -/

/-- "All code points may be placed within the quotation marks except for the code points that must be escaped: quotation mark (U+0022), reverse solidus (U+005C), and the control characters U+0000 to U+001F." -/
def mustBeEscaped (c : Nat) : Bool := c == 0x22 || c == 0x5C || Nat.ble c 0x1F

/-- Code points to try: the first 256, and those at the ends of what UTF-16 and Unicode have. -/
def characters : List Nat := List.range 256 ++ [0x2028, 0x2029, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0xFEFF, 0xFFFD, 0xFFFE, 0xFFFF, 0x10000, 0x1D11E, 0x10FFFF]

/-- spec 015 FR9 (ECMA-404, §9): "A string is a sequence of Unicode code points wrapped with quotation marks (U+0022)": each of these code points can stand there by itself unless it must be escaped, and with a `z` on
both sides too; and one mark alone is no string. -/
theorem strings_have_any_other_character :
    characters.all (fun c => let c' := unitsOf c
      (valueOf ([0x22] ++ c' ++ [0x22]) == some n%"JSONValue.4") == !mustBeEscaped c && (valueOf ([0x22, 0x7A] ++ c' ++ [0x7A, 0x22]) == some n%"JSONValue.4") == !mustBeEscaped c) = true ∧
    [u%"\"", u%"\"a", u%"a\"", u%"\"\"\"", u%"'a'", u%"\u201Ca\u201D"].all (fun s => valueOf s.units == none) = true := by
  decide +kernel

/-- spec 015 FR9 (ECMA-404, §9): "There are two-character escape sequence representations of some characters": of all characters it is those of Table 3 that can stand behind a `\` by themselves. -/
theorem escapes_are_those_of_the_table :
    characters.all (fun c => (valueOf ([0x22, 0x5C] ++ unitsOf c ++ [0x22]) == some n%"JSONValue.4") == «table-escape-sequences».any fun (sequence, _) => pointsOf sequence == [0x5C, c]) = true ∧
    «table-escape-sequences».all (fun (sequence, _) => (pointsOf sequence).length == 2) = true := by
  decide +kernel

/-- "Hexadecimal digits can be digits (U+0030 through U+0039) or the hexadecimal letters `A` through `F` in uppercase (U+0041 through U+0046) or lowercase (U+0061 through U+0066)." -/
def isHexDigit (c : Nat) : Bool := isDigit c || Nat.ble 0x41 c && Nat.ble c 0x46 || Nat.ble 0x61 c && Nat.ble c 0x66

/-- spec 015 FR9 (ECMA-404, §9): "a six-character sequence: a reverse solidus, followed by the lowercase letter `u`, followed by four hexadecimal digits that encode the code point": of all characters it is those digits that can
stand at each of the four places, and with three of them the string has not ended. -/
theorem hexadecimal_escapes_have_four_digits :
    (List.range 4).all (fun i => (List.range 256).all fun c =>
      let digits := [0x30, 0x39, 0x61, 0x46]
      (valueOf ([0x22, 0x5C, 0x75] ++ digits.take i ++ [c] ++ digits.drop (i + 1) ++ [0x22]) == some n%"JSONValue.4") == isHexDigit c) = true ∧
    [u%"\"\\u\"", u%"\"\\u0\"", u%"\"\\u00\"", u%"\"\\u000\"", u%"\"\\U0000\"", u%"\"\\u{0}\"", u%"\"\\x00\"", u%"\"\\0\""].all (fun s => valueOf s.units == none) = true ∧
    [u%"\"\\u00000\"", u%"\"\\uD834\\uDD1E\"", u%"\"\\uDD1E\\uD834\""].all (fun s => valueOf s.units == some n%"JSONValue.4") = true := by
  decide +kernel

/-! ## Unicode (§3) -/

/-- spec 015 FR9 (ECMA-404, §3): "For undated references, the latest edition of the referenced document … applies": which edition of Unicode it is changes nothing here, for no production asks for more of a code point than
its number. A character that Unicode has not assigned can be in a string (§9, the last note). -/
theorem no_property_of_unicode_is_asked_for :
    Gen.Ecma404.productions.toList.all (fun (_, p) => p.alternatives.all fun a => a.symbols.all fun
      | .descriptive .anyCodePoint | .descriptive (.interval ..) => true
      | .butNot (.nonterminal ..) excluded => excluded.all fun | .terminal _ | .descriptive (.interval ..) => true | _ => false
      | .terminal _ | .nonterminal .. | .opt (.nonterminal ..) | .opt (.terminal _) => true
      | _ => false) = true ∧
    valueOf [0x22, 0x378, 0x22] = some n%"JSONValue.4" := by
  decide +kernel

end EcmaParse.Json
