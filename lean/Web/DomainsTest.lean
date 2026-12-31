import Web.Domains

/-!
# Tests of ToASCII and ToUnicode on Strings

`suite unicode/idna` has the operations themselves. Here is what the URL Standard gives them: Strings, whose characters beyond U+FFFF are two code units, and the flags of its two callers.
-/

namespace Web.DomainsTest

open Domains Unicode.Idna

/-- The code units of a text. -/
def units (s : String) : List Nat := unitsOf (s.toList.map (·.toNat))

/-- The flags of “domain parser ToASCII” with _beStrict_ (URL §3.3). -/
def ofParser (beStrict : Bool) : Flags := { checkHyphens := beStrict, useStd3AsciiRules := beStrict, verifyDnsLength := beStrict }

/-- spec 020 FR10: a domain with characters beyond ASCII and beyond U+FFFF becomes one in ASCII, and back. -/
theorem domains_are_strings :
    toAscii (ofParser false) (units "K\u00F6ln.😀.de") = some (units "xn--kln-sna.xn--e28h.de") ∧
      toUnicode (ofParser false) (units "xn--kln-sna.xn--e28h.de") = some (units "k\u00F6ln.😀.de") ∧ (units "😀").length = 2 ∧
      -- A lone surrogate is no text, so there is no domain.
      toAscii (ofParser false) [0xD83D] = none := by
  decide +kernel

/-- spec 020 FR10: what a page can write as a host is taken with the lenient flags, and refused with the strict ones, which only give a validation error (URL §3.3, domain parser, steps 1 to 3). -/
theorem strict_and_lenient_domains :
    ["a_b.c", "ab--c", "r3---sn-apo3", "-a.b-", "a..b", "a."].all (fun s =>
      toAscii (ofParser false) (units s) == some (units s) && toAscii (ofParser true) (units s) == none) = true := by
  decide +kernel

end Web.DomainsTest
