import Web.InfraRun

/-!
# Base64 as the Infra Standard has it, run (§8)

The kernel runs the algorithms of the text on strings that they take and on strings that they refuse. The rest of the standard is in `InfraTest`. -/

namespace Web.InfraTest

open Ecma Machine Notation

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
