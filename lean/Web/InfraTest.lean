import Web.InfraRun

/-!
# The algorithms of the Infra Standard, run: numbers, bytes, code points, JSON

`InfraRun.lean` says how a case runs. `InfraStringsTest.lean` has those of strings, `InfraBase64Test.lean` those of base64, and `InfraListsTest.lean` those of lists, sets and maps.
-/

namespace Web.InfraTest

open Ecma Machine Notation

/-- spec 004 FR17: a case about an algorithm that is not there, or with other arguments than it takes, is no case that agrees with anything:
what comes back is that nothing ran. -/
theorem nothing_ran_is_said :
    [gives n%"NoSuch" [], gives n%"StrictlySplit" []].all (fun v => !same v .other && (match v with | .stops _ => true | _ => false)) = true := by
  decide +kernel

/-! ## Numbers and bytes (§4.3–§4.5) -/

/-- The kinds of integers, each with its least and its greatest, as §4.3 writes them out. -/
def integers : List (Name × Int × Int) := [
  (n%"IsAn8BitUnsignedInteger", 0, 255), (n%"IsA16BitUnsignedInteger", 0, 65535), (n%"IsA32BitUnsignedInteger", 0, 4294967295),
  (n%"IsA64BitUnsignedInteger", 0, 18446744073709551615), (n%"IsA128BitUnsignedInteger", 0, 340282366920938463463374607431768211455),
  (n%"IsAn8BitSignedInteger", -128, 127), (n%"IsA16BitSignedInteger", -32768, 32767), (n%"IsA32BitSignedInteger", -2147483648, 2147483647),
  (n%"IsA64BitSignedInteger", -9223372036854775808, 9223372036854775807)]

/-- spec 020 FR1 (Infra §4.3): both bounds are in the range, the next numbers outside are not, and a string is no integer. -/
theorem integers_agree : integers.all (fun (kind, lo, hi) => agree [(kind, [.n lo], T), (kind, [.n hi], T), (kind, [.n (lo - 1)], F),
    (kind, [.n (hi + 1)], F), (kind, [.s u%"1"], F)]) = true := by decide +kernel

def bytes : List (Name × List V × V) := [
  (n%"IsAByte", [0x00], T), (n%"IsAByte", [0xFF], T), (n%"IsAByte", [0x100], F), (n%"IsAByte", [.n (-1)], F),
  (n%"IsAnASCIIByte", [0x7F], T), (n%"IsAnASCIIByte", [0x80], F), (n%"Value", [0x2D], 0x2D),
  (n%"ByteSequenceLength", [.bs []], 0), (n%"ByteSequenceLength", [.bs [0x48, 0x54, 0x54, 0x50, 0xFF]], 5), (n%"ByteWithIndex", [.bs [1, 2, 3], 2], 3),
  -- "in the range 0x41 (A) to 0x5A (Z), inclusive, by 0x20"
  (n%"ByteLowercase", [.bs [0x40, 0x41, 0x5A, 0x5B, 0x61, 0xC4]], .bs [0x40, 0x61, 0x7A, 0x5B, 0x61, 0xC4]),
  (n%"ByteUppercase", [.bs [0x60, 0x61, 0x7A, 0x7B, 0x41, 0xE4]], .bs [0x60, 0x41, 0x5A, 0x7B, 0x41, 0xE4]),
  (n%"IsAByteCaseInsensitiveMatch", [.bs [0x47, 0x65], .bs [0x67, 0x45]], T), (n%"IsAByteCaseInsensitiveMatch", [.bs [0x47], .bs [0x47, 0x47]], F),
  (n%"IsPrefix", [.bs [], .bs []], T), (n%"IsPrefix", [.bs [1, 2], .bs [1, 2, 3]], T), (n%"IsPrefix", [.bs [1, 2, 3], .bs [1, 2]], F), (n%"IsPrefix", [.bs [1, 3], .bs [1, 2, 3]], F),
  (n%"ByteSequenceStartsWith", [.bs [1, 2, 3], .bs [1, 2]], T),
  (n%"IsByteLessThan", [.bs [1, 2], .bs [1, 2]], F), (n%"IsByteLessThan", [.bs [1], .bs [1, 0]], T), (n%"IsByteLessThan", [.bs [1, 0], .bs [1]], F),
  (n%"IsByteLessThan", [.bs [1, 2, 9], .bs [1, 3]], T), (n%"IsByteLessThan", [.bs [2], .bs [1, 3]], F),
  (n%"IsomorphicDecode", [.bs [0x41, 0xFF]], .s u%"Aÿ"), (n%"IsomorphicEncode", [.s u%"Aÿ"], .bs [0x41, 0xFF]),
  (n%"ASCIIEncode", [.s u%"GET"], .bs [0x47, 0x45, 0x54]), (n%"ASCIIDecode", [.bs [0x47, 0x45, 0x54]], .s u%"GET")]

/-- spec 020 FR1 (Infra §4.4, §4.5): bytes and byte sequences. -/
theorem bytes_agree : agree bytes = true := by decide +kernel

/-! ## Code points (§4.6) -/

/-- The numbers around the bounds of all classes of code points. -/
def codePoints : List Int := [0x00, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x1F, 0x20, 0x21, 0x2F, 0x30, 0x39, 0x3A, 0x40, 0x41, 0x46, 0x47, 0x5A, 0x5B, 0x60, 0x61, 0x66,
  0x67, 0x7A, 0x7B, 0x7E, 0x7F, 0x80, 0x9F, 0xA0, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0xFDCF, 0xFDD0, 0xFDEF, 0xFDF0, 0xFFFD, 0xFFFE, 0xFFFF, 0x10000,
  0x1FFFD, 0x1FFFE, 0x1FFFF, 0x10FFFD, 0x10FFFE, 0x10FFFF]

/-- Those of them that are in a class. -/
def inClass (kind : Name) : List Int := codePoints.filter fun c => same (gives kind [.n c]) (.b true)

/-- spec 020 FR1 (Infra §4.6): each class of code points has exactly those of the numbers around all bounds that its sentence says. -/
theorem classes_of_code_points :
    inClass n%"IsALeadingSurrogate" = [0xD800, 0xDBFF] ∧ inClass n%"IsATrailingSurrogate" = [0xDC00, 0xDFFF] ∧
    inClass n%"IsASurrogate" = [0xD800, 0xDBFF, 0xDC00, 0xDFFF] ∧
    inClass n%"IsAScalarValue" = codePoints.filter (fun c => c < 0xD800 || c > 0xDFFF) ∧
    inClass n%"IsANoncharacter" = [0xFDD0, 0xFDEF, 0xFFFE, 0xFFFF, 0x1FFFE, 0x1FFFF, 0x10FFFE, 0x10FFFF] ∧
    inClass n%"IsAnASCIICodePoint" = codePoints.filter (· ≤ 0x7F) ∧ inClass n%"IsAnASCIITabOrNewline" = [0x09, 0x0A, 0x0D] ∧
    inClass n%"IsASCIIWhitespace" = [0x09, 0x0A, 0x0C, 0x0D, 0x20] ∧ inClass n%"IsAC0Control" = codePoints.filter (· ≤ 0x1F) ∧
    inClass n%"IsAC0ControlOrSpace" = codePoints.filter (· ≤ 0x20) ∧
    inClass n%"IsAControl" = codePoints.filter (fun c => c ≤ 0x1F || 0x7F ≤ c && c ≤ 0x9F) := by decide +kernel

/-- spec 020 FR1 (Infra §4.6): the classes of ASCII digits and letters. -/
theorem classes_of_digits_and_letters :
    inClass n%"IsAnASCIIDigit" = [0x30, 0x39] ∧ inClass n%"IsAnASCIIUpperHexDigit" = [0x30, 0x39, 0x41, 0x46] ∧
    inClass n%"IsAnASCIILowerHexDigit" = [0x30, 0x39, 0x61, 0x66] ∧ inClass n%"IsAnASCIIHexDigit" = [0x30, 0x39, 0x41, 0x46, 0x61, 0x66] ∧
    inClass n%"IsAnASCIIUpperAlpha" = [0x41, 0x46, 0x47, 0x5A] ∧ inClass n%"IsAnASCIILowerAlpha" = [0x61, 0x66, 0x67, 0x7A] ∧
    inClass n%"IsAnASCIIAlpha" = [0x41, 0x46, 0x47, 0x5A, 0x61, 0x66, 0x67, 0x7A] ∧
    inClass n%"IsAnASCIIAlphanumeric" = [0x30, 0x39, 0x41, 0x46, 0x47, 0x5A, 0x61, 0x66, 0x67, 0x7A] := by decide +kernel

/-! ## JSON (§6)

What parses or makes an object needs a realm of ECMA-262, and runs with the pages. The values that stand for themselves do not. -/

def json : List (Name × List V × V) := [
  -- §4.3 in docs/open-points.md: a number of a text becomes a Number, and one of the language stays as it is
  (n%"ConvertAnInfraValueToAJSONCompatibleJavaScriptValue", [5], .num 5), (n%"ConvertAnInfraValueToAJSONCompatibleJavaScriptValue", [.num 5], .num 5),
  (n%"ConvertAnInfraValueToAJSONCompatibleJavaScriptValue", [.s u%"a"], .s u%"a"), (n%"ConvertAnInfraValueToAJSONCompatibleJavaScriptValue", [T], T),
  (n%"ConvertAnInfraValueToAJSONCompatibleJavaScriptValue", [.null], .null), (n%"ConvertAJSONDerivedJavaScriptValueToAnInfraValue", [.num 5], .num 5),
  (n%"ConvertAJSONDerivedJavaScriptValueToAnInfraValue", [.null], .null)]

/-- spec 020 FR1 (Infra §6): the JSON of a value that is no list and no map. -/
theorem json_agrees : agree json = true := by decide +kernel

end Web.InfraTest
