# Unicode and text algorithms

The Unicode Standard as data and algorithms: the Character Database, normalization, bidirectional text, line breaking, segmentation and collation. JavaScript, Intl, fonts and layout use these definitions.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Unicode`.

**Ask about characters and texts.** A text is a list of code points:

```lean
import Unicode.Normalization.Forms

open Unicode

/-- The code points of a text. -/
def points (text : String) : List Nat := text.toList.map Char.toNat

#eval reference.version
-- "18.0.0"
#eval reference.generalCategory 0x41
-- Unicode.GeneralCategory.Lu

-- an e with an accent after it, composed, and é, decomposed
#eval reference.normalize .nfc [0x65, 0x301]
-- [233]
#eval reference.normalize .nfd (points "é")
-- [101, 769]
#eval reference.normalize .nfkc (points "ﬁ")
-- [102, 105]
#eval reference.areEquivalent false [0x65, 0x301] [0xE9]
-- true
```

`reference` is the latest version of Unicode here, and `ofProfiles` is the one that browsers have. `edition? "17.0.0"` finds one by its number. There is a function for every property of the Character Database: `reference.canonicalCombiningClass`, `reference.decompositionType`, and so on, in `Unicode.Database`.

**Prove something about it.** What is proved here holds for every text:

```lean
import Unicode.Normalization.Data

open Unicode

/-- Bringing a text into form C twice is the same as once. -/
example (text : List Nat) : reference.normalize .nfc (reference.normalize .nfc text) = reference.normalize .nfc text :=
  Database.normalize_idempotent (by simp [reference, editions]) .nfc text
```

**Not there yet:** bidirectional text, line breaking, segmentation into characters and words, and collation.

- [Spec 061](specs/061-unicode/spec.md) says what it has to do, and which tests hold it to that.
- Its [plan](specs/061-unicode/plan.md) says in which order, and what is done.
- `lean/Unicode/` is its library, `Unicode`. It imports nothing but Lean's own library. The Character Database and normalization are there, in versions 17.0.0 and 18.0.0; the other algorithms come next.
- `crates/unicode-tables` generates the database's tables from the files that Unicode publishes, and `crates/unicode-tests` has the suites, which read them once more.
- `tests/` has what the suites are expected to do. `spec-data/` is for what is transcribed from a standard, once there is something: the texts of the annexes may not be published again, so they are only fetched.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Unicode
cargo xtask conformance unicode/database
cargo xtask full-check --cycle --sub-project unicode
```
