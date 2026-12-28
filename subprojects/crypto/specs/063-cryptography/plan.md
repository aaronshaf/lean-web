# Plan: cryptography

Lane: crypto. Order of work; each task names the requirements it serves and the test that shows it. Every task is handed over alone, with the vectors of its algorithms.

1. **Bytes, words and hash functions** (FR1): SHA-1 and the SHA-2 family (FIPS 180-4), the SHA-3 family with SHAKE128 and SHAKE256 (FIPS 202), for messages of any number of bits, as the standards define them. Shown by examples that the kernel computes, by theorems that every table of constants is what its standard computes, and by `suite crypto/cavp` (the slices `sha`, `sha3` and `shake`, with the 100,000 digests of each Monte Carlo test).
2. **HMAC, HKDF and PBKDF2** (FR1). Shown by the examples of RFC 4231, RFC 5869 and RFC 6070, `suite crypto/cavp` and `suite crypto/wycheproof`.
3. **The suites** (FR6): the readers of NIST's response files, of its newer JSON files (ACVP) and of Wycheproof's JSON, as cases of the suite runner; the pins in `external.toml`; the Lean program that answers them. A file of a suite that no reader takes is on a list with the reason, and a test says that none is missing from both. Shown by `suite crypto/cavp`, `suite crypto/wycheproof`.
4. **AES** (FR2; FIPS 197) and its modes: CBC with and without padding and CTR (SP 800-38A), GCM (SP 800-38D), key wrap (RFC 3394). Shown by the examples of the standards, `suite crypto/cavp` and `suite crypto/wycheproof`; and by `theorem Crypto.Aes.decrypt_encrypt` and the same for every mode: what was encrypted is what decryption gives, for every key and text.
5. **ChaCha20-Poly1305** (FR2; RFC 8439). Shown the same way.
6. **Prime fields** (FR5): numbers modulo a prime, inverses, square roots, powers. The primes of the curves and the orders of their groups are proved prime from certificates that the kernel checks (Pocklington's criterion). Shown by `theorem Crypto.Prime.pocklington`, `theorem Crypto.Field.mul_inv`.
7. **P-256, P-384 and P-521** (FR3, FR5; FIPS 186-5, SP 800-186, SEC 1): points and their addition, the encodings of points, ECDH and ECDSA. Shown by `theorem Crypto.point_add_on_curve`, `suite crypto/cavp` and `suite crypto/wycheproof`.
8. **X25519 and Ed25519** (FR3, FR5; RFC 7748, RFC 8032). Shown by `theorem Crypto.Edwards.add_on_curve`, `suite crypto/wycheproof`.
9. **RSA** (FR3; RFC 8017): the primitives, OAEP, PSS and PKCS #1 v1.5. Shown by `theorem Crypto.Rsa.decrypt_encrypt`, `suite crypto/cavp` and `suite crypto/wycheproof`.
10. **DER** (FR4; X.690): reading and writing, with every rule of clauses 8, 10 and 11 that DER has. Shown by `theorem Crypto.Der.read_write` (what is written is read back) and `theorem Crypto.Der.write_read` (what is read is written back, so nothing has two encodings).
11. **Keys** (FR4): SPKI (RFC 5280, 4.1.2.7, with the algorithms' own RFCs), PKCS #8 (RFC 5958), JWK (RFC 7517, 7518, 8037). Shown by `suite crypto/wycheproof` (the vectors whose keys are in these formats) and by round trips.
12. **Certificates** (FR4; RFC 5280): every field and extension of clause 4, exactly. Shown by `certificate_paths_cases`, `suite crypto/x509`.
13. **Path validation** (FR4; RFC 5280, clause 6): the algorithm of 6.1 with name constraints, policies, key usage and validity against a time that is given; then finding a path from a certificate to a trust store. Shown by `certificate_paths_cases` and `suite crypto/x509`: x509-limbo's 9,810 cases and NIST's PKITS.
14. **What each browser does** (FR4): its trust store as data, and where its verifier accepts more or less than RFC 5280, as parameters of a profile, each checked against the browser itself. Together with the lane of spec 069.

## Decisions

- **Definitions run as they are.** Words are `UInt32` and `UInt64`, whose addition is the one modulo 2^w of the standards, numbers of any size are `Nat`, and strings of bytes are `ByteArray`. Compiled code is quick with all three (SHA-256 of 100 MB takes a second), and the kernel computes with them too, so every algorithm has examples that are theorems. No `implemented_by`, no `extern`.
- **A definition follows its standard step by step** and says where each step is. Where the standard gives a table that it also defines, the table is used and a theorem says that it is the one defined: the S-box of AES, the constants of SHA-3, the initial values of SHA-512/t.
- **One definition for what differs in numbers only.** SHA-256 and SHA-512 are one definition over the size of a word; the three curves are one over their parameters; modes of operation are over any block cipher with blocks of 128 bits.
- **A faster way is a theorem.** Where a definition is too slow for the suites, a second function is proved equal to it and a `@[csimp]` theorem gives it to compiled code. Nothing is only tested. Points of curves need none of this: with the inverse from `Nat.extendedGcd` of Lean's own library, which comes with its theorem and is quick in compiled code and in the kernel, the addition rule of SEC 1 as it is written multiplies a point of P-256 in 2 ms and one of P-521 in 7 ms (measured on Dec 28 2026), so there are no projective coordinates.
- **Randomness is an argument.** Nonces, salts, seeds, padding and the numbers that keys come from are given to the functions, and the environment draws them as `random` choices (spec 014 FR3). A browser's result has to be possible, not equal, so each such operation also has a function that says whether a result is one of those it can give (spec 001 FR13): for an ECDSA signature by the only nonce that it can have, for PSS by the salt that verification finds.
- **An error is an answer.** A function gives `none` or a named error exactly where its standard says that there is no result, and a length that a standard does not allow is one of these.
- **What this library does not know stops with its name** (spec 004 FR17): an algorithm of a certificate that nothing here computes is `unsupported`, never an invalid signature.
- **Time is an argument** (FR4): validity is checked against the time that the environment gives, which draws it as a choice.
- **How names are compared is an argument.** RFC 5280, 7.1 compares the names in certificates after the LDAP string preparation of RFC 4518, which needs Unicode's normalization, and this library imports nothing (spec 060 FR2). So path validation takes the comparison of two strings from the profile. Strings of ASCII are compared here as the standard says; anything else stops with its name until a profile gives more.

## Needed from other lanes

- **tooling**: the interface of suites, the library `Protocol`, and inputs in `external.toml` that people read (the texts of the standards) or that never change (RFCs, NIST's files of 2011 to 2016). All three are on their way.
- **check** (later): the binding of Web Crypto (spec 024 FR6), with `crypto.getRandomValues`, and `suite wpt/WebCryptoAPI` (FR6).
- **coordinator**: the two proposals about scope, below; and who gives the comparison of names that RFC 5280 asks for, which needs `Unicode`: proposed, the environments, which import both libraries.

## Not yet

- **Post-quantum key agreement and signatures.** The browsers' TLS 1.3 offers a group that combines X25519 with ML-KEM-768 (FIPS 203), which spec 069 FR3 will need, and this spec does not name it. Proposed: add ML-KEM to FR3, after RSA.
- **The newer algorithms of Web Crypto.** The pinned WPT also tests ML-KEM, ML-DSA, SHA-3 with cSHAKE, KMAC, TurboSHAKE and KangarooTwelve, Argon2, AES-OCB, ChaCha20-Poly1305, X448 and Ed448 (`WebCryptoAPI/modern-algos`, `WebCryptoAPI/secure-curves`). FR6 asks for that directory. Proposed: a requirement of their own once FR1 to FR4 hold; until then they are `unsupported` by name.
- **Revocation** (CRLs, RFC 5280, clauses 5 and 6.3; OCSP) and Certificate Transparency, which spec 069 FR3 names per profile. The formats belong here, after task 14.
- **Generating primes.** The standards leave to an implementation how it finds the primes of an RSA key. Which pairs are allowed is defined here; how each browser finds them is not.
- **What the spec does not name**: MD5, DES, DSA, other curves, other modes of AES, and key wrap with padding (RFC 5649). NIST and Wycheproof have vectors for them; the suites list these files as left out, each with its reason.
