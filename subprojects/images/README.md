# Image formats

Images, decoded exactly: PNG, APNG, GIF, JPEG, WebP, AVIF, JPEG XL, BMP and ICO, with the metadata that browsers read.

**There is no code here yet.** How to use it from Lean will stand here with its first code.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 066](specs/066-images/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Images/` is its library, `Images`. It may import `Compression`, `Raster` and `Codecs`, and Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Images
cargo xtask full-check --cycle --sub-project images
```
