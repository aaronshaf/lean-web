# Cryptography

The cryptography that a browser computes, for Web Crypto and TLS: hashes, MACs, ciphers, key agreement, signatures, key formats and certificates.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 063](specs/063-cryptography/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Crypto/` is its library, `Crypto`. It imports nothing but Lean's own library.
- `crates/crypto-vectors` reads the test vectors that others publish, and `lean/Crypto/Run/` answers them. `tests/expectations/` has what does not pass, and why.
- `spec-data/` is for what it transcribes from a standard and other data, once there is some.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Crypto
cargo xtask full-check --cycle --sub-project crypto
```

To run the vectors of NIST, the older and the newer ones, and of Project Wycheproof:

```
cargo xtask fetch --sub-project crypto
cargo xtask conformance crypto/cavp
cargo xtask conformance crypto/acvp
cargo xtask conformance crypto/wycheproof
```
