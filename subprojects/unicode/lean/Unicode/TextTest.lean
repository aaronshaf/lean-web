import Unicode.Text

/-!
# Tests of the functions for strings
-/

namespace Unicode.TextTest

open Unicode

/-- spec 061 FR2: the forms of a string: "é" with its accent apart and together, and the ligature U+FB01, which only the
compatibility forms take apart. -/
theorem forms_of_strings :
    "caf\u00E9".normalize .nfd = "cafe\u0301" ∧ "cafe\u0301".normalize .nfc = "caf\u00E9" ∧
    "\uFB01n".normalize .nfc = "\uFB01n" ∧ "\uFB01n".normalize .nfkc = "fin" ∧
    ("cafe\u0301".isNormalized .nfd, "cafe\u0301".isNormalized .nfc) = (true, false) := by
  decide +kernel

/-- spec 061 FR2: strings that are equivalent, though they are not equal, and strings that are so only by the compatibility
mappings. -/
theorem equivalent_strings :
    "caf\u00E9" ≠ "cafe\u0301" ∧ "caf\u00E9".isEquivalentTo "cafe\u0301" = true ∧ "caf\u00E9".isEquivalentTo "cafe" = false ∧
    "\uFB01n".isEquivalentTo "fin" = false ∧ "\uFB01n".isCompatibleWith "fin" = true := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: a comparison of strings that `isEquivalentTo_iff` refuses: one that only asks whether they are
equal. -/
theorem wrong_equivalences_are_refused :
    ¬∀ s t : String, (s == t) = true ↔ s.normalize .nfc = t.normalize .nfc := by
  intro h
  exact absurd ((h "caf\u00E9" "cafe\u0301").2 (by decide +kernel)) (by decide +kernel)

/-- spec 061 FR7: a character is taken for its number, and the version is an argument: the figure dash is in another line class
since 18.0.0, and U+1ADE, an accent of two marks, is new there, so that only 18.0.0 puts it behind a mark with a lower class. -/
theorem versions_are_arguments :
    (v17_0_0.lineBreak '\u2012', reference.lineBreak '\u2012') = (.HH, .BA) ∧
    (v17_0_0.generalCategory '\u1ADE', reference.generalCategory '\u1ADE') = (.Cn, .Mn) ∧
    "a\u1ADE\u0323".normalize .nfd v17_0_0 = "a\u1ADE\u0323" ∧ "a\u1ADE\u0323".normalize .nfd = "a\u0323\u1ADE" := by
  decide +kernel

/-- spec 061 FR20, spec 005 FR13: a form that loses a surrogate on the way through characters would break `codePoints_normalize`:
U+D800 is no character, and `ofCodePoints` has U+0000 for it. -/
theorem surrogates_are_no_characters :
    Database.isChar 0xD800 = false ∧ String.codePoints (ofCodePoints [0x41, 0xD800]) = [0x41, 0] ∧
    Database.isChar 0x10FFFF = true ∧ Database.isChar 0x110000 = false := by
  decide +kernel

end Unicode.TextTest
