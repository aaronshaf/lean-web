# Unicode and text algorithms

The Unicode Standard as data and algorithms: the Character Database, normalization, bidirectional text, line breaking, segmentation and collation. JavaScript, Intl, fonts and layout use these definitions.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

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
