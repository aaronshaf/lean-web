# Unicode

The Character Database, normalization, bidirectional text, breaks and collation. Spec [061](../../specs/061-unicode/spec.md).

- `Unicode.Database` is where to begin: `reference.generalCategory 0x41`, a function for each property and each other file, for any version (`v18_0_0`, or by its role `reference` and `ofProfiles`), and properties and versions by their names.
- `Unicode.Data` has the types that are no values of a property, and the loose matching of names; `Unicode.Property` a property as a value, with its names; `Unicode.Hangul` the arithmetic of the syllables.
- `Unicode.Table` has the trees that everything is in, with the theorems about them. `Unicode.Gen` is generated: `cargo xtask gen` writes it.
- `Unicode.Sets` and `Unicode.Derived` prove something of every code point of every version at once.
- `Unicode.Run.Main` is the program that the suites ask.
