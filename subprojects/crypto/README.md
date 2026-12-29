# Cryptography

The cryptography that a browser computes, for Web Crypto and TLS: hashes, MACs, ciphers, key agreement, signatures, key formats and certificates.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Crypto`.

**Hashes, MACs and derived keys:**

```lean
import Crypto.Hash.Function
import Crypto.Kdf.Pbkdf2
import Crypto.Mac.Hmac

open Crypto

/-- Bytes in hexadecimal digits. -/
def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b => String.ofList (Nat.toDigits 16 (256 + b.toNat)).tail!)

#eval hex (Hash.sha256.digest "abc".toUTF8)
-- "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#eval hex (hmac Hash.sha256 "key".toUTF8 "The quick brown fox jumps over the lazy dog".toUTF8)
-- "f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8"
#eval (Pbkdf2.derive Hash.sha1 "password".toUTF8 "salt".toUTF8 1 20).map hex
-- some "0c60c80f961f0e71f3a9b524af6012062fe037a6"
```

`Hash` has MD4, MD5, SHA-1, SHA-2, SHA-3 and SHAKE.

**Encrypt and decrypt.** What was changed on the way comes back as `none`:

```lean
import Crypto.Cipher.ChaCha20Poly1305

open Crypto

def key : ByteArray := zeros 32
def nonce : ByteArray := zeros 12
def aad : ByteArray := "header".toUTF8

def sealed : ByteArray := (ChaCha20Poly1305.encrypt key nonce "hello".toUTF8 aad).get!

#eval (ChaCha20Poly1305.decrypt key nonce sealed aad).map String.fromUTF8!
-- some "hello"
#eval (ChaCha20Poly1305.decrypt key nonce (sealed.set! 0 0) aad).isNone
-- true
```

**Sign and verify, and agree on a key:**

```lean
import Crypto.Curve.Ed25519
import Crypto.Curve.X25519

open Crypto

def seed : ByteArray := zeros 32
def publicKey : ByteArray := (Ed25519.publicKey seed).get!
def signature : ByteArray := (Ed25519.sign seed "hello".toUTF8).get!

#eval Ed25519.verify .rfc publicKey "hello".toUTF8 signature
-- true
#eval Ed25519.verify .rfc publicKey "Hello".toUTF8 signature
-- false

-- both sides compute the same secret
def a : ByteArray := ofNatLE 32 1234567
def b : ByteArray := ofNatLE 32 7654321
#eval (X25519.derive a X25519.basePoint).bind (X25519.derive b) == (X25519.derive b X25519.basePoint).bind (X25519.derive a)
-- true
```

**Prove something about it:**

```lean
import Crypto.Cipher.ChaCha20Poly1305

open Crypto

/-- What was encrypted is what comes out again, for every key and every text. -/
example (key nonce text aad sealed : ByteArray) (h : ChaCha20Poly1305.encrypt key nonce text aad = some sealed) :
    ChaCha20Poly1305.decrypt key nonce sealed aad = some text :=
  ChaCha20Poly1305.decrypt_encrypt h
```

There are also AES with its modes (`Crypto.Cipher`), HKDF (`Crypto.Kdf.Hkdf`), ECDSA and ECDH on NIST's curves (`Crypto.Curve`), RSA (`Crypto.Rsa`), and ML-KEM and ML-DSA (`Crypto.Lattice`).

**Not there yet:** key formats and certificates, and TLS. This library says what the right answers are, to compare with and to prove things about. It isn't made to keep secrets from somebody who measures how long it takes.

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
