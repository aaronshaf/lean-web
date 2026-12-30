# Unicode and text algorithms

The Unicode Standard as data and algorithms: the Character Database, normalization, bidirectional text, line breaking, segmentation and collation. JavaScript, Intl, fonts and layout use these definitions.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Unicode`. Each block below is a whole file, and `-- …` has what a command prints.

`import Unicode.Casing.Text` has all of what is here, `import Unicode.Text` all but the case of texts, and `open Unicode` their names.

**A property of a character** is a function of a version. `reference` is the newest one, Unicode 18.0.0:

```lean
import Unicode.Text
open Unicode

#eval reference.generalCategory 'é'
-- Unicode.GeneralCategory.Ll
#eval Named.names (reference.generalCategory 'é')
-- ["Ll", "Lowercase_Letter"]
#eval reference.script 'я'
-- Unicode.Script.Cyrillic
#eval reference.isAlphabetic 'я'
-- true
#eval reference.numericValue '½'
-- some (1 : Rat)/2
#eval reference.lineBreak '猫'
-- Unicode.LineBreak.ID
#eval ofCodePoints (reference.uppercaseMapping 'ß')
-- "SS"
```

There is a function for each of the 106 properties, with the name that Unicode gives it, and it takes any code point, as `reference.generalCategory 0xD800`. `property? "Script"` finds a property by a name that a program reads, and `Named.ofLooseName? Script "latin"` a value.

**The four normal forms** of a string, and whether two strings are the same by them:

```lean
import Unicode.Text
open Unicode

#eval "café".length
-- 4
#eval ("café".normalize .nfd).length
-- 5
#eval ("café".normalize .nfd).normalize .nfc == "café"
-- true
#eval "ﬁn".normalize .nfkc
-- "fin"

-- "é" as one character, and as an "e" with an accent
#eval "\u00E9" == "e\u0301"
-- false
#eval "\u00E9".isEquivalentTo "e\u0301"
-- true
#eval "ﬁn".isEquivalentTo "fin"
-- false
#eval "ﬁn".isCompatibleWith "fin"
-- true
```

Every string has its forms, so nothing can fail here. A text with surrogates, which JavaScript has and Lean's `String` can't have, is a list of code points: `reference.normalize .nfd [0xD800, 0xE9]`.

**The case of a string,** and whether two strings are the same but for their case:

```lean
import Unicode.Casing.Text
open Unicode

#eval "Straße".uppercase
-- "STRASSE"
#eval "ΟΔΥΣΣΕΥΣ".lowercase
-- "οδυσσευς"

-- Turkish and Azerbaijani have an i with a dot and one without, and Lithuanian keeps the dot under an accent
#eval "ILIK".lowercase "tr"
-- "ılık"
#eval ("Ì".lowercase "lt").codePoints
-- [105, 775, 768]

#eval "Fuß".isCaselessMatch "FUSS"
-- true

-- Å as one character, and a small one with its ring apart
#eval ["\u00C5".isCaselessMatch "a\u030A", "\u00C5".isCaselessMatch "a\u030A" .canonical]
-- [false, true]
```

The four ways to match are the standard's (`CaselessMatching`), and `reference.titlecaseWords` gives title case to a text that is divided into words.

**Another version of Unicode** is another argument. Those that are here answer side by side:

```lean
import Unicode.Text
open Unicode

#eval editions.map (·.version)
-- ["17.0.0", "18.0.0"]

-- the figure dash changed its class for line breaks
#eval editions.map (·.lineBreak '\u2012')
-- [Unicode.LineBreak.HH, Unicode.LineBreak.BA]
#eval "é".normalize .nfd v17_0_0 == "é".normalize .nfd
-- true
```

**In a proof of your own:** what is said of the forms holds for every string, not only for those that somebody tried, and Lean's kernel has checked the data of each version for it. Here a table of users is asked by names in NFC, and whoever types an equivalent name finds the same user:

```lean
import Unicode.Text
open Unicode

def find (users : List (String × Nat)) (name : String) : Option Nat := users.lookup (name.normalize .nfc)

theorem find_same (users : List (String × Nat)) {a b : String} (h : a.isEquivalentTo b = true) : find users a = find users b := by
  rw [find, find, (isEquivalentTo_iff reference_mem a b .nfc rfl).1 h]

-- And a form of a form is the same form.
example (s : String) : (s.normalize .nfkd).normalize .nfkd = s.normalize .nfkd := normalize_normalize reference_mem s .nfkd
```

The laws of case are of the same kind: a string matches its lower case, and what is folded once is folded.

```lean
import Unicode.Casing.Text
open Unicode

example (s : String) : s.isCaselessMatch s.lowercase = true := isCaselessMatch_lowercase reference_mem s
example (s : String) : s.casefold.casefold = s.casefold := casefold_casefold reference_mem s false
```

**What isn't here yet:** the division of texts into clusters, words and sentences, line breaks, the order of bidirectional texts, collation and domain names; [the plan](specs/061-unicode/plan.md) has their order. The data for them are here already, as `reference.wordBreak` and `reference.bidiClass`. The names of characters, such as LATIN SMALL LETTER E, are left out on purpose, because nothing in a browser reads them ([spec 061](specs/061-unicode/spec.md) FR18).

## What is in this folder

- [Spec 061](specs/061-unicode/spec.md) says what it has to do, and which tests hold it to that.
- Its [plan](specs/061-unicode/plan.md) says in which order, and what is done.
- `lean/Unicode/` is its library, `Unicode`. It imports nothing but Lean's own library. The Character Database, normalization and case are there, in versions 17.0.0 and 18.0.0; the other algorithms come next.
- `crates/unicode-tables` generates the database's tables from the files that Unicode publishes, and `crates/unicode-tests` has the suites, which read them once more.
- `tests/` has what the suites are expected to do. The annexes are cited by the numbers of their sections and definitions, and none of their words are here ([spec 003](../../specs/003-repository-and-tooling/spec.md) FR14).

## Checking

To check it alone, from the root of the repository:

```
cargo xtask conformance unicode/database
cargo xtask conformance unicode/normalization
cargo xtask conformance unicode/casing
cargo xtask full-check --cycle --sub-project unicode
```
