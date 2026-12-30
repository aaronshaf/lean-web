import Web.InfraRun

/-!
# The algorithms of the Infra Standard, run: numbers, bytes, code points, strings, JSON, base64

`InfraRun.lean` says how a case runs, and `InfraListsTest.lean` has those of lists, sets and maps.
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

/-! ## Code points and strings (§4.6, §4.7) -/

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

/-- A string of code units, for those that no literal can have. -/
def units (us : List Nat) : V := .s (.ofUnits us)

/-- U+1F47D EXTRATERRESTRIAL ALIEN, the example of §4.7. -/
def alien : V := units [0xD83D, 0xDC7D]

def strings : List (Name × List V × V) := [
  (n%"StringLength", [alien], 2), (n%"CodePointLength", [alien], 1), (n%"CodePointLength", [units [0xDC7D, 0xD83D]], 2), (n%"CodePointWithIndex", [alien, 0], 0x1F47D),
  (n%"IsAnASCIIString", [.s u%"a~"], T), (n%"IsAnASCIIString", [.s u%"é"], F), (n%"IsAnASCIIString", [.s u%""], T),
  (n%"IsAnIsomorphicString", [.s u%"ÿ"], T), (n%"IsAnIsomorphicString", [.s u%"Ā"], F),
  (n%"IsAScalarValueString", [alien], T), (n%"IsAScalarValueString", [units [0xD83D]], F),
  (n%"ConvertToScalarValueString", [units [0x61, 0xD83D, 0x62, 0xDC7D]], units [0x61, 0xFFFD, 0x62, 0xFFFD]), (n%"ConvertToScalarValueString", [alien], alien),
  (n%"IsCodeUnitPrefix", [.s u%"", .s u%""], T), (n%"IsCodeUnitPrefix", [.s u%"ab", .s u%"abc"], T), (n%"IsCodeUnitPrefix", [.s u%"abc", .s u%"ab"], F),
  (n%"IsCodeUnitPrefix", [.s u%"ac", .s u%"abc"], F), (n%"StartsWith", [.s u%"!important", .s u%"!"], T),
  (n%"IsCodeUnitSuffix", [.s u%"bc", .s u%"abc"], T), (n%"IsCodeUnitSuffix", [.s u%"abc", .s u%"bc"], F), (n%"IsCodeUnitSuffix", [.s u%"", .s u%"a"], T),
  (n%"IsCodeUnitSuffix", [.s u%"ac", .s u%"abc"], F), (n%"EndsWith", [.s u%"example.com.", .s u%"."], T),
  (n%"IsCodeUnitLessThan", [.s u%"ab", .s u%"ab"], F), (n%"IsCodeUnitLessThan", [.s u%"a", .s u%"aa"], T), (n%"IsCodeUnitLessThan", [.s u%"aa", .s u%"a"], F),
  -- "the code point U+FF5E FULLWIDTH TILDE (～) is obviously less than a code point such as U+1F600 (😀), but the tilde is composed of a single code unit
  -- 0xFF5E, while the smiley is composed of two code units 0xD83D and 0xDE00, so the smiley is code unit less than the tilde"
  (n%"IsCodeUnitLessThan", [units [0xD83D, 0xDE00], units [0xFF5E]], T), (n%"IsCodeUnitLessThan", [units [0xFF5E], units [0xD83D, 0xDE00]], F),
  -- "the code unit substring from 1 with length 3 within "Hello world" is "ell". This can also be expressed as the code unit substring from 1 to 4."
  (n%"CodeUnitSubstring", [.s u%"Hello world", 1, 3], .s u%"ell"), (n%"CodeUnitSubstringByPositions", [.s u%"Hello world", 1, 4], .s u%"ell"),
  (n%"CodeUnitSubstringToTheEnd", [.s u%"Hello world", 6], .s u%"world"),
  -- "the code point substring from 0 with length 1 within "👽" is "👽", whereas the code unit substring … is the string containing the single surrogate U+D83D"
  (n%"CodePointSubstring", [alien, 0, 1], alien), (n%"CodeUnitSubstring", [alien, 0, 1], units [0xD83D]),
  (n%"CodePointsFromTo", [units [0x61, 0xD83D, 0xDC7D, 0x62], 1, 3], units [0xD83D, 0xDC7D, 0x62]),
  (n%"CodePointSubstringToTheEnd", [units [0x61, 0xD83D, 0xDC7D, 0x62], 2], .s u%"b"), (n%"StringWithoutItsStart", [.s u%"data:x", 5], .s u%"x"),
  (n%"WithoutASingleLeading", [.s u%"??a", .s u%"?"], .s u%"?a"), (n%"WithoutASingleLeading", [.s u%"a?", .s u%"?"], .s u%"a?"),
  (n%"AsciiLowercase", [.s u%"@AZ[é"], .s u%"@az[é"), (n%"AsciiUppercase", [.s u%"`az{É"], .s u%"`AZ{É"),
  (n%"IsAnASCIICaseInsensitiveMatch", [.s u%"Utf", .s u%"uTF"], T), (n%"IsAnASCIICaseInsensitiveMatch", [.s u%"é", .s u%"É"], F),
  (n%"StripNewlines", [units [0x61, 0x0D, 0x0A, 0x62, 0x0A, 0x0D]], .s u%"ab")]

/-- spec 020 FR1 (Infra §4.7): strings, with the text's own examples. -/
theorem strings_agree : agree strings = true := by decide +kernel

def newStrings : List (Name × List V × V) := [
  -- CR LF, CR, LF and CR CR LF
  (n%"NormalizeNewlines", [units [0x0D, 0x0A, 0x61, 0x0D, 0x62, 0x0A, 0x63, 0x0D, 0x0D, 0x0A]], units [0x0A, 0x61, 0x0A, 0x62, 0x0A, 0x63, 0x0A, 0x0A]),
  (n%"StripLeadingAndTrailingASCIIWhitespace", [units [0x20, 0x09, 0x61, 0x20, 0x62, 0x0C, 0x0D]], .s u%"a b"), (n%"StripLeadingAndTrailingASCIIWhitespace", [.s u%"  "], .s u%""),
  (n%"StripLeadingAndTrailingASCIIWhitespace", [units [0xA0, 0x61]], units [0xA0, 0x61]),
  (n%"StripAndCollapseASCIIWhitespace", [units [0x20, 0x0A, 0x61, 0x09, 0x20, 0x62, 0x20]], .s u%"a b"),
  (n%"StrictlySplit", [.s u%"a;b;;", 0x3B], .xs [.s u%"a", .s u%"b", .s u%"", .s u%""]), (n%"StrictlySplit", [.s u%"", 0x3B], .xs [.s u%""]),
  (n%"SplitOnASCIIWhitespace", [units [0x20, 0x61, 0x20, 0x09, 0x62, 0x0A]], .xs [.s u%"a", .s u%"b"]), (n%"SplitOnASCIIWhitespace", [.s u%" "], .xs []),
  (n%"SplitOnCommas", [.s u%"a, b ,,c"], .xs [.s u%"a", .s u%"b", .s u%"", .s u%"c"]), (n%"SplitOnCommas", [.s u%""], .xs []),
  (n%"Concatenate", [.xs [.s u%"a", .s u%"b", .s u%"c"], .s u%", "], .s u%"a, b, c"), (n%"Concatenate", [.xs [.s u%"a", .s u%"b"]], .s u%"ab"),
  (n%"Concatenate", [.xs [], .s u%", "], .s u%""),
  (n%"Appended", [.s u%"a", 0x1F47D], units [0x61, 0xD83D, 0xDC7D]), (n%"Prepended", [.s u%"a", .s u%"b"], .s u%"ba"), (n%"Appended", [.bs [1], 2], .bs [1, 2]),
  (n%"Emptied", [.s u%"a"], .s u%""), (n%"Emptied", [.bs [1]], .bs []), (n%"Emptied", [.xs [1, 2]], .xs [])]

/-- spec 020 FR1 (Infra §4.7): strings that are made of others. -/
theorem new_strings_agree : agree newStrings = true := by decide +kernel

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

/-! ## Base64 (§8) -/

def encoded : List (Name × List V × V) := [
  -- some of the vectors for base64 (see RFC 4648, section 10), and one with the last two characters of the alphabet
  (n%"ForgivingBase64Encode", [.bs []], .s u%""), (n%"ForgivingBase64Encode", [.bs [0x66]], .s u%"Zg=="), (n%"ForgivingBase64Encode", [.bs [0x66, 0x6F]], .s u%"Zm8="),
  (n%"ForgivingBase64Encode", [.bs [0x66, 0x6F, 0x6F]], .s u%"Zm9v"), (n%"ForgivingBase64Encode", [.bs [0xFB, 0xFF, 0xFE]], .s u%"+//+")]

/-- spec 020 FR1 (Infra §8): forgiving-base64 encode. -/
theorem base64_is_encoded : agree encoded = true := by decide +kernel

def decoded : List (Name × List V × V) := [
  (n%"ForgivingBase64Decode", [.s u%""], .bs []), (n%"ForgivingBase64Decode", [.s u%"Zg=="], .bs [0x66]), (n%"ForgivingBase64Decode", [.s u%"Zg"], .bs [0x66]),
  (n%"ForgivingBase64Decode", [.s u%"Zm8="], .bs [0x66, 0x6F])]

/-- spec 020 FR1 (Infra §8): forgiving-base64 decode, with a remainder of one byte or two. The kernel keeps what a theorem needs until that is
done, and that is much for each letter that is decoded, so that there are several. -/
theorem base64_is_decoded : agree decoded = true := by decide +kernel

def decodedWithWhitespace : List (Name × List V × V) := [
  (n%"ForgivingBase64Decode", [.s u%" Zm\n9v\t"], .bs [0x66, 0x6F, 0x6F])]

theorem base64_is_decoded_with_whitespace : agree decodedWithWhitespace = true := by decide +kernel

def decodedToTheEnd : List (Name × List V × V) := [
  (n%"ForgivingBase64Decode", [.s u%"+//+"], .bs [0xFB, 0xFF, 0xFE]),
  -- the bits that are left are discarded, whatever they are
  (n%"ForgivingBase64Decode", [.s u%"Zh=="], .bs [0x66])]

theorem base64_is_decoded_to_the_end : agree decodedToTheEnd = true := by decide +kernel

def refused : List (Name × List V × V) := [
  -- a padding that does not fill up a group of four, a remainder of 1, and what is not in the alphabet
  (n%"ForgivingBase64Decode", [.s u%"Zg="], .e n%"failure"), (n%"ForgivingBase64Decode", [.s u%"Z"], .e n%"failure"), (n%"ForgivingBase64Decode", [.s u%"Zg==="], .e n%"failure"),
  (n%"ForgivingBase64Decode", [.s u%"Zm-_"], .e n%"failure"), (n%"ForgivingBase64Decode", [.s u%"===="], .e n%"failure")]

/-- spec 020 FR1 (Infra §8): the 64 characters of RFC 4648's table 1 have the numbers of their places. -/
theorem numbers_of_the_alphabet :
    sameAll ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.map fun c =>
      gives n%"NumberInTheBase64Alphabet" [.n c.toNat]) ((List.range 64).map fun (i : Nat) => .n i) = true := by decide +kernel

/-- spec 020 FR1 (Infra §8): what forgiving-base64 decode gives failure for. -/
theorem base64_is_refused : agree refused = true := by decide +kernel

end Web.InfraTest
