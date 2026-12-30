# Unicode

The Character Database, normalization, bidirectional text, breaks and collation. Spec [061](../../specs/061-unicode/spec.md).

- `Unicode.Database` is where to begin: `reference.generalCategory 0x41`, a function for each property and each other file, for any version (`v18_0_0`, or by its role `reference` and `ofProfiles`), and properties and versions by their names.
- `Unicode.Text` has all of it for Lean's `String` and `Char`: `"é".normalize .nfd`, `reference.generalCategory 'é'`, and the laws of the forms for strings.
- `Unicode.Data` has the types that are no values of a property, and the loose matching of names; `Unicode.Property` a property as a value, with its names; `Unicode.Hangul` the arithmetic of the syllables.
- `Unicode.Table` has the trees that everything is in, with the theorems about them. `Unicode.Gen` is generated: `cargo xtask gen` writes it.
- `Unicode.Normalization.Forms` has the four forms (`reference.normalize .nfc text`) and all that UAX #15 builds on them; `Unicode.Combination` the kinds of characters that combine and their sequences.
- `Unicode.Normalization` has what is proved about them, for every text and every version, in two halves. `Ordering`, `Laws` and `QuickCheck` prove it for any data that fulfill what a structure lists (`IsNormalizing`, `IsQuick`, `IsStreamable`), and `Data` and `QuickCheckData` have Lean's kernel check that the versions here do.
- `Unicode.Collation` has the algorithm of UTS #10: `Elements` finds what a table has for a text, `Keys` makes the sort key and compares, `Search` looks for one text in another, `Terms` has the kinds of elements and mappings, tailored tables, clusters and the asymmetric search. `Laws` and `WellFormed` prove what holds for every table and for the ones here.
- `Unicode.Sets`, `Unicode.Entries` and `Unicode.Derived` prove something of every code point, or of every entry of a table, at once.
- `Unicode.Run.Main` is the program that the suites ask.
