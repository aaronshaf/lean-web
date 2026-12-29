# Media codecs and containers

Video and audio as browsers decode them: containers, the video codecs, the audio codecs, and decoded video as RGB.

**There is no code here yet.** How to use it from Lean will stand here with its first code.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 068](specs/068-media-codecs/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Codecs/` is its library, `Codecs`. It may import `Raster`, and Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Codecs
cargo xtask full-check --cycle --sub-project codecs
```
