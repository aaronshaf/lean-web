# WebAssembly

The core language of WebAssembly, from its formal source, and the machine that runs it. Its JavaScript and Web APIs are in the main project.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 016](specs/016-webassembly/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Wasm/` is its library, `Wasm`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Wasm
cargo xtask full-check --cycle --sub-project wasm
```
