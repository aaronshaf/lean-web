import EcmaEngine.PrimResult

/-!
# Tests of regular expressions' primitives

Characters without case, CharSets and Unicode's properties (§22.2.2). The kernel runs them.
-/

namespace EcmaEngine.PatternTest

open Ecma Ecma.Machine EcmaEngine.PrimResult

abbrev M : Model := model .v8

/-- Canonicalize (§22.2.2.7.3) with the flag `i`, and with `u` or `v` when `unicode`. -/
def canonical (unicode : Bool) (c : Nat) : Nat := Prim.canonicalize M.unicode unicode true c

/-- spec 012 FR6 (§22.2.2.7.3): K, the Kelvin sign and long s: simple case folding with `u`; without it upper case, which takes no
character that is not ASCII to one that is. *ẞ* folds to *ß*, but the upper case of *ß* is two characters, so *ß* stays. -/
theorem characters_without_case :
    canonical true 0x4B = 0x6B ∧ canonical true 0x212A = 0x6B ∧ canonical true 0x17F = 0x73 ∧ canonical true 0x1E9E = 0xDF ∧
    canonical false 0x6B = 0x4B ∧ canonical false 0x212A = 0x212A ∧ canonical false 0x17F = 0x17F ∧
    canonical false 0xDF = 0xDF ∧ canonical false 0x1E9E = 0x1E9E := by
  decide +kernel

def set (chars : Chars) (strings : List (List Nat) := []) : Arg M := .val (.charSet ⟨chars, strings⟩)
def result (chars : Chars) (strings : List (List Nat) := []) : Given M := .value (.charSet ⟨chars, strings⟩)
def int (n : Int) : Arg M := .val (.math (.int n))
def str (s : Utf16) : Arg M := .val (.str (M.strLit s))
def text (s : Utf16) : Arg M := .val (.text (M.strLit s))

/-- spec 011 FR2 (§22.2.2.9): CharSets of characters are kept as the places where membership changes. `a` to `z` and `x` to U+7F
overlap; two that touch become one; a sequence of characters is no character. -/
theorem char_sets :
    given .characterRange [int 0x61, int 0x7A] = result [0x61, 0x7B] ∧
    given .charSetUnion [set [0x61, 0x7B], set [0x78, 0x80]] = result [0x61, 0x80] ∧
    given .charSetUnion [set [0x61, 0x62], set [0x62, 0x63]] = result [0x61, 0x63] ∧
    given .charSetIntersection [set [0x61, 0x7B], set [0x78, 0x80]] = result [0x78, 0x7B] ∧
    given .charSetDifference [set [0x61, 0x7B] [[0x61, 0x62]], set [0x63, 0x64]] = result [0x61, 0x63, 0x64, 0x7B] [[0x61, 0x62]] ∧
    given .singleCharacters [set [0x61, 0x62] [[0x61, 0x62]]] = result [0x61, 0x62] ∧
    holds .hasOnlyCharacters [set [0x61, 0x62] [[0x61, 0x62]]] = some false ∧
    holds .hasOnlyOneCharacter [set [0x61, 0x62]] = some true := by
  decide +kernel

/-- spec 012 FR6 (§22.2.2.9.7): a property's value has a long and a short name, and names are exact. -/
theorem properties :
    holds .isPropertyValue [text u%"General_Category", text u%"Lu"] = some true ∧
    holds .isPropertyValue [text u%"General_Category", text u%"lu"] = some false ∧
    holds .isPropertyValue [text u%"Script", text u%"Grek"] = some true ∧
    given (M := M) .canonicalPropertyValue [text u%"Script", text u%"Grek"] = .value (.text (M.strLit u%"Greek")) ∧
    given (M := M) .charactersWithProperty [text u%"Script", text u%"Ogam"] = result [0x1680, 0x169D] ∧
    given (M := M) .elementsWithProperty [text u%"ASCII_Hex_Digit"] = result [0x30, 0x3A, 0x41, 0x47, 0x61, 0x67] := by
  decide +kernel

/-- spec 011 FR2 (§22.2.6.13.1): a slash and a line terminator are escaped in the text of a pattern, but not a slash in a class. -/
theorem pattern_texts :
    given (M := M) .escapedPattern [str u%"a/[/]\n", str u%""] = .value (.str (M.strLit u%"a\\/[/]\\n")) := by
  decide +kernel

end EcmaEngine.PatternTest
