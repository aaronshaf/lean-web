import EcmaEngine.Binary64.Bits
import EcmaEngine.PrimResult

/-!
# Tests of text

White space, case, normal forms and comparison (§22.1.3), with the Unicode data that the model carries (spec 012 FR6). The
kernel runs them; what they expect is what V8 answers.
-/

namespace EcmaEngine.TextTest

open Ecma Ecma.Machine EcmaEngine.PrimResult

abbrev M : Model := model .v8

def str (s : Utf16) : Arg M := .val (.str (M.strLit s))
def result (s : Utf16) : Given M := .value (.str (M.strLit s))
def text (s : Utf16) : Arg M := .val (.text (M.strLit s))

/-- spec 012 FR5 (§22.1.3.32.1): white space and line terminators go, on the side that is asked for; other characters that show
nothing, as U+200B, stay. -/
theorem trims :
    given .trim [str u%"\u2028\uFEFF a \t", .val (.enum n%"start+end")] = result u%"a" ∧
    given .trim [str u%" a ", .val (.enum n%"start")] = result u%"a " ∧
    given .trim [str u%" a ", .val (.enum n%"end")] = result u%" a" ∧
    given .trim [str u%"\u200Ba", .val (.enum n%"start+end")] = result u%"\u200Ba" := by
  decide +kernel

/-- What a mapping gives for a text: a List of code points. -/
def mapped (p : Notation.Prim) (s : Utf16) : Given M := given p [text s]
def codePoints (cps : List Int) : Given M := .elements (cps.map fun c => .math (.int c))

/-- spec 012 FR6 (§22.1.3.28, §22.1.3.30): characters that become more than one, a final sigma and one that is not final, and
the dotted capital I. -/
theorem case_mappings :
    mapped .toUppercase u%"ßŉ" = codePoints [0x53, 0x53, 0x2BC, 0x4E] ∧
    mapped .toLowercase u%"ΑΣ ΑΣΑ" = codePoints [0x3B1, 0x3C2, 0x20, 0x3B1, 0x3C3, 0x3B1] ∧
    mapped .toLowercase u%"İ" = codePoints [0x69, 0x307] := by
  decide +kernel

/-- spec 012 FR6 (§22.1.3.15): the four normal forms of long s with two dots, the ligature fi and a Hangul syllable. -/
theorem normal_forms :
    given .normalize [str u%"\u1E9B\u0323\uFB01\uAC01", str u%"NFC"] = result u%"\u1E9B\u0323\uFB01\uAC01" ∧
    given .normalize [str u%"\u1E9B\u0323\uFB01\uAC01", str u%"NFD"] = result u%"\u017F\u0323\u0307\uFB01\u1100\u1161\u11A8" ∧
    given .normalize [str u%"\u1E9B\u0323\uFB01\uAC01", str u%"NFKC"] = result u%"\u1E69fi\uAC01" ∧
    given .normalize [str u%"\u1E9B\u0323\uFB01\uAC01", str u%"NFKD"] = result u%"s\u0323\u0307fi\u1100\u1161\u11A8" := by
  decide +kernel

/-- What comparing two Strings gives, with what is passed as the locale. -/
def compared (s t : Utf16) (locale : Value M := .undefined) : Given M :=
  given .localeCompare [str s, str t, .val locale, .val .undefined]
def number (n : Int) : Given M := .value (.num (M.numOf (.int n)))

/-- spec 012 FR8 (§22.1.3.12): canonically equivalent Strings compare as *+0*𝔽; ASCII is in the order that the engines take from
ICU; and what the model does not know stops the run: other text, and another locale. -/
theorem compares :
    compared u%"Å" u%"A\u030A" = number 0 ∧ compared u%"a" u%"B" = number (-1) ∧ compared u%"re-sent" u%"resent" = number (-1) ∧
    compared u%"b" u%"a" = number 1 ∧ compared u%"é" u%"f" = .fault (.unsupported n%"localeCompare") ∧
    compared u%"a" u%"b" (.str (M.strLit u%"de")) = .fault (.unsupported n%"locales") := by
  decide +kernel

/-- spec 011 FR2, FR8 (§22.1.3.17.2): a String that is repeated and cut off, and the limit for one that is too long for V8. -/
theorem repeats :
    given .cycle [str u%"xyz", .val (.math (.int 5))] = result u%"xyzxy" ∧ given .cycle [str u%"", .val (.math (.int 0))] = result u%"" ∧
    given .cycle [str u%"a", .val (.math (.int 536870889))] = .fault (.limit n%"String length") ∧
    given .cycle [str u%"a", .val (.math (.int (2 ^ 30)))] = .fault (.limit n%"String length") := by
  decide +kernel

/-- 600 code units, all different: three pieces. -/
def three : Text := Text.ofUnits (List.range 600)

/-- spec 005 FR13, spec 011 FR3, spec 012 FR5: the laws of a model refuse Strings that go wrong between two pieces: a code unit that is looked for
in the first piece only, a part that ends with the piece in which it begins, a concatenation that begins a new piece for its second String,
and two Strings that are the same if their first pieces are. -/
theorem laws_refuse_wrong_strings :
    ¬ Laws { ops .v8 with strUnit := fun s i => s.unit? (i % 256) } ∧
    ¬ Laws { ops .v8 with strSub := fun s a b => s.sub a (Nat.min b (256 * (a / 256 + 1))) } ∧
    ¬ Laws { ops .v8 with strConcat := fun s t => Text.ofUnits (s.units ++ List.replicate (256 * s.pieces.size - s.length) 0 ++ t.units) } ∧
    ¬ Laws { ops .v8 with strIs := fun s t => Nat.beq s.length t.length && Nat.beq (s.pieces.getD 0 0) (t.pieces.getD 0 0) } := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.strUnit_eq three 300) (by decide +kernel)
  · exact absurd (h.strUnits_sub three 200 300) (by decide +kernel)
  · exact absurd (h.strUnits_concat (Text.ofLiteral u%"a") (Text.ofLiteral u%"b")) (by decide +kernel)
  · exact absurd ((h.strIs_iff three (Text.ofUnits (List.range 300 ++ List.replicate 300 7))).1 (by decide +kernel)) (by decide +kernel)

/-- spec 005 FR13, spec 011 FR3 (§6.1.4): so do they refuse two Strings with one sequence of code units, as where the first one is forgotten: a program could not tell them apart by
anything that the text says of a String. -/
theorem laws_refuse_two_strings_with_the_same_units : ¬ Laws { ops .v8 with strUnits := fun s => s.units.drop 1 } := fun h =>
  absurd (h.strUnits_inj (Text.ofLiteral u%"ab") (Text.ofLiteral u%"cb") (by decide +kernel)) (by decide +kernel)

end EcmaEngine.TextTest
