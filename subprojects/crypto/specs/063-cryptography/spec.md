**ID**: `063-cryptography` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: crypto · **Builds on**: spec 014, spec 060

# Cryptography

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The cryptography a browser computes: hashes, MACs, ciphers, key agreement, signatures and key derivation for Web Crypto (spec 024 FR6) and TLS (spec 069 FR3), with DER, the key formats and X.509 certificate path validation. Each algorithm is specified exactly, so it is computed exactly; randomness is a choice (spec 014 FR3). Whether an implementation runs in constant time is observable only by timing, and this spec makes no claim about it. A standalone sub-project (spec 060).

## Terms

- **Test vectors**: NIST's Cryptographic Algorithm Validation Program vectors and Project Wycheproof's vectors, pinned (spec 003 FR7).

## Requirements

- **FR1 — Hashes, MACs and key derivation.** SHA-1, SHA-256, SHA-384 and SHA-512 (FIPS 180-4), SHA-3 where a profile ships it (FIPS 202), HMAC (RFC 2104), HKDF (RFC 5869) and PBKDF2 (RFC 8018) MUST be computed exactly and pass their test vectors.
- **FR2 — Ciphers.** AES (FIPS 197) in CBC, CTR, GCM and key wrap (RFC 3394), and ChaCha20-Poly1305 (RFC 8439), MUST be exact, tags and errors included.
- **FR3 — Public-key algorithms.** ECDH and ECDSA on P-256, P-384 and P-521 (FIPS 186-5, SEC 1), X25519 and Ed25519 (RFC 7748, RFC 8032), and RSA with OAEP, PSS and PKCS #1 v1.5 (RFC 8017) MUST be computed exactly, with every validation of inputs their specifications require; key generation, nonces and padding randomness MUST be `random` choices.
- **FR4 — Encodings and certificates.** ASN.1 DER, SPKI, PKCS #8, JWK (RFC 7517) and X.509 (RFC 5280) MUST be parsed exactly, and certificate path validation, with name constraints, key usage and validity periods against the clock (a choice), MUST follow RFC 5280 with each profile's trust store as data (spec 069 FR3).
- **FR5 — Theorems.** The field and group arithmetic SHOULD carry theorems that it stays in its field and group (for example, that adding two points of a curve gives a point of the curve), so that the layers above rest on proofs as well as on test vectors.
- **FR6 — Conformance.** NIST's and Wycheproof's vectors for every algorithm of this spec MUST pass, and WPT's `WebCryptoAPI` MUST run through spec 024 FR6.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite crypto/cavp` (hashes, MACs, key derivation) | conformance |
| FR2 | `TODO suite crypto/cavp` (ciphers); `TODO suite crypto/wycheproof` | conformance |
| FR3 | `TODO suite crypto/wycheproof` (public-key algorithms) | conformance |
| FR4 | `TODO certificate_paths_cases`; `TODO suite crypto/x509` | unit, conformance |
| FR5 | `TODO theorem Crypto.point_add_on_curve` | proof |
| FR6 | `TODO suite wpt/WebCryptoAPI` | conformance |

## Decision log

### DEC-1 — Exact, without timing claims

vjeux, Dec 28 2026: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The algorithms define their results exactly, so a browser's results can be checked bit for bit. Timing is not modeled (spec 001 FR2), so side channels are outside the claims. Coordinator's decision, Dec 28 2026.
