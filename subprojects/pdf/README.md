# PDF

PDF documents as browsers show them: the file and its objects, decryption, the stream filters and the decoders PDF adds (CCITT fax, JBIG2, JPEG 2000), fonts, content streams drawn as a display list, annotations and forms, and each browser's viewer as a profile.

**There is no code here yet.** How to use it from Lean will stand here with its first code.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 070](specs/070-pdf/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Pdf/` is its library, `Pdf`. It may import `Unicode`, `Compression`, `Crypto`, `Fonts`, `Raster` and `Images`, and Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data (Adobe's CMaps), `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Pdf
cargo xtask full-check --cycle --sub-project pdf
```
