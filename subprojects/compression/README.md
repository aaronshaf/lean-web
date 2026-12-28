# Compression formats

The compressed formats that a browser reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and the LZW of GIF. PNG, WOFF2, HTTP and Compression Streams decode through them.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 062](specs/062-compression/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Compression/` is its library, `Compression`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Compression
cargo xtask full-check --cycle --sub-project compression
```
