# Unicode and text algorithms

The Unicode Standard as data and algorithms: the Character Database, normalization, bidirectional text, line breaking, segmentation and collation. JavaScript, Intl, fonts and layout use these definitions.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 061](specs/061-unicode/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Unicode/` is its library, `Unicode`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Unicode
cargo xtask full-check --cycle --sub-project unicode
```
