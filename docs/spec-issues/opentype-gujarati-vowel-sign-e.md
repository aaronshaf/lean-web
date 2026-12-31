# A vowel sign of Gujarati that lost a digit

**Clause**: Developing OpenType Fonts for Gujarati Script, as Microsoft's pages about OpenType 1.9.1 have it, "Character reordering Classes for Gujarati:".

**What the text says.** The third row of the table is:

> 0AC5, 0AC, 0AC8 | AfterSubscript

**The problem.** `0AC` is no code point of this script: every other one in the table has four digits. The signs from U+0AC1 to U+0ACC are all in the table but one, U+0AC7, the vowel sign E. It would stand exactly where `0AC` is.

**What can be meant.** Only U+0AC7. The same signs of Devanagari, U+0945 to U+0948, are one row with the same class on that script's page.

**What the transcription does.** `fonts-tables` reads the row as `0AC5, 0AC7, 0AC8`, and a word that looks like a code point and is none stops it in every other place. Without the correction U+0AC7 has the class that follows from where Unicode says it stands, which is after the main consonant and before what is below it. `Fonts.Script.Test.the_sign_that_lost_a_digit` has the row.

**What engines do.** HarfBuzz 15.2.0 has the class of the row for U+0AC7, as for the two signs beside it: `src/gen-indic-table.py` gives all vowel signs above the base of Gujarati `AFTER_SUB` (read, and not run).

**Known elsewhere.** The issues of Microsoft's repository with these pages were not looked at yet.
