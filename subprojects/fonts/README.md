# Fonts, shaping and glyph rasterization

Text from a font file to pixels: font files, glyph outlines and their hinting, variable and color fonts, shaping, and the rasterization of glyphs.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 064](specs/064-fonts/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Fonts/` is its library, `Fonts`. It may import `Unicode`, `Compression` and `Raster`, and Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Fonts
cargo xtask full-check --cycle --sub-project fonts
```
