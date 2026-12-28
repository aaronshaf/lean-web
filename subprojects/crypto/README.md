# Cryptography

The cryptography that a browser computes, for Web Crypto and TLS: hashes, MACs, ciphers, key agreement, signatures, key formats and certificates.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 063](specs/063-cryptography/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Crypto/` is its library, `Crypto`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Crypto
cargo xtask full-check --cycle --sub-project crypto
```
