**ID**: `063-cryptography` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: crypto · **Builds on**: spec 001, spec 003, spec 004, spec 014, spec 060

# Cryptography

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The cryptography that a browser computes, as functions that run: hashes, message authentication codes, key derivation, ciphers, key agreement, signatures, the formats of keys, certificates, and whether a certificate is trusted. Each algorithm is defined as its standard defines it, so what a page computes with Web Crypto, what a connection sends, and whether it is trusted can be compared with a browser bit for bit. What is random is a choice (spec 014 FR3), and for a result that depends on one, this library says whether it is among the possible ones.

Web Crypto (spec 024 FR6), Node's `crypto` (spec 021 FR9), TLS, QUIC and WebRTC's transports (spec 069), Subresource Integrity and Content Security Policy's hashes (spec 029), WebAuthn (spec 024) and Encrypted Media's Clear Key (spec 027) use it. How they put it on the wire, and what JavaScript sees of it, is theirs. A standalone sub-project (spec 060).

Whether an implementation runs in constant time is observable only by timing, and this spec makes no claim about it (DEC-1).

## Terms

- **Shipped**: what a pinned browser's release does with its default settings: no flags, no policies of an administrator.
- **None**: the answer of a function where its standard says that there is no result (FR15).
- **Test vectors**: inputs with the outputs that a standards body or a test project publishes for them, pinned (spec 003 FR7).
- **Anchor**: a certificate or key that a profile trusts to begin with, with the conditions the profile puts on it.

## Requirements

- **FR1 — Hashes, MACs and key derivation.** These MUST be computed exactly, for every input that their standards define, messages of any number of bits included where the standard has them:
  - **SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224, SHA-512/256** (FIPS 180-4). Web Crypto has SHA-1, SHA-256, SHA-384 and SHA-512; the WebSocket handshake takes a SHA-1 (RFC 6455, 1.3).
  - **SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128, SHAKE256** (FIPS 202), on which FR7 is built; and **cSHAKE128, cSHAKE256, KMAC128, KMAC256** (SP 800-185) and **TurboSHAKE128, TurboSHAKE256, KT128, KT256** (RFC 9861), which Web Crypto's newer algorithms name.
  - **MD5** (RFC 1321), for HTTP's Digest authentication (RFC 7616), the keys of TURN (RFC 8489, 9.2.2) and Node's `crypto`; and **MD4** (RFC 1320), which NTLM's second version needs beside HMAC with MD5: Chromium and Firefox both offer that authentication (spec 069).
  - **HMAC** (RFC 2104) with each of these hash functions, whole and truncated to any number of bits (5).
  - **HKDF** (RFC 5869), its two steps apart and together; **PBKDF2** (RFC 8018, 5.2) with HMAC; and **Argon2d, Argon2i and Argon2id**, version 0x13 (RFC 9106), with the BLAKE2b (RFC 7693) that they use.
- **FR2 — Ciphers.** These MUST be exact, tags and errors included:
  - **AES** with keys of 128, 192 and 256 bits (FIPS 197), a single block included, which protects QUIC's headers (RFC 9001, 5.4.3).
  - **CBC** (SP 800-38A, 6.2) without padding and with that of RFC 5652, 6.3; **CTR** (SP 800-38A, 6.5) on texts of any number of bits, with a counter of the last *m* bits of the block, for *m* from 1 to 128 (B.1).
  - **GCM** and GMAC (SP 800-38D) with initialization vectors of every length and tags of 128, 120, 112, 104, 96, 64 and 32 bits.
  - **Key wrap** (RFC 3394) with its default initial value.
  - **ChaCha20**, **Poly1305** and **ChaCha20-Poly1305** (RFC 8439).
  - **OCB** with AES (RFC 7253), which Web Crypto's newer algorithms name.
- **FR3 — Public-key algorithms.** These MUST be computed exactly, with every validation of inputs that their specifications require:
  - **ECDH and ECDSA on P-256, P-384 and P-521** (SP 800-186, 3.2.1; SEC 1, 3.3.1; FIPS 186-5, 6): ECDSA with every hash of FR1, longer and shorter than the order, and the nonce that deterministic ECDSA computes from the key and the message (FIPS 186-5, A.3.3; RFC 6979); public keys validated (SEC 1, 3.2.2.1); points read and written, compressed ones too (SEC 1, 2.3.3 and 2.3.4).
  - **X25519 and X448** (RFC 7748, 5), with the check for an all-zero result (6.1) as a function of its own, since the RFC leaves it to the protocol and Web Crypto demands it.
  - **Ed25519 and Ed448** (RFC 8032, 5.1 and 5.2): signing, and verification with either of the equations that 5.1.7 allows and with or without a check for points of small order, as parameters (DEC-5).
  - **RSA** (RFC 8017): the four primitives of clause 5, with private keys as two numbers, as five and with more than two primes (3.2); OAEP (7.1) with a label; PSS (8.1) with any length of salt and any hash for each of its two uses; and PKCS #1 v1.5 for signatures (8.2) and for encryption (7.2), which the RSA key exchange of TLS 1.2 needs and Chromium and Firefox still offer.
  - **Pairs**: for each algorithm, which private key belongs to which public key, so that an imported pair is checked and a generated one is among the possible ones.
- **FR4 — Certificate path validation.** Whether a sequence of certificates is a valid path MUST be decided by RFC 5280, 6.1, with the documents that update it (RFC 6818, 9549, 9598, 9608, 9618, 9925 and 10007): signatures, validity at a time that is given, the chaining of names, name constraints for every form of name, certificate policies with their mappings and inhibitions, basic constraints with the length of the path, key usage, and extensions that are critical and not understood. Its inputs MUST be those of 6.1.1 and its answer the outputs of 6.1.6, or the first check that fails and on which certificate.
- **FR5 — Theorems.** The definitions SHOULD carry these theorems, so that the layers above rest on proofs as well as on test vectors:
  - Every table that a standard also defines is the one defined: the constants of FIPS 180-4 (4.2 and 5.3), the S-box of AES, the round constants and offsets of Keccak, the powers in FIPS 203's and 204's tables, the generators' orders.
  - What a cipher encrypts, it decrypts to the same text, and it decrypts nothing else: AES itself, each mode, key wrap and each authenticated cipher, for all keys and texts; and the same for RSA's primitives and for ML-KEM's key encapsulation up to its stated failure.
  - The moduli and orders of the curves are prime, by certificates that the kernel checks. Adding two points of a curve gives a point of the curve, and points form a commutative group, so that a multiple is the same however it is computed.
  - A signature that signing gives is one that verification accepts: ECDSA, Ed25519, RSA PSS and PKCS #1 v1.5.
  - What the DER writer writes, the reader reads back; and what the reader accepts, the writer writes back, so no value has two encodings.
- **FR6 — Conformance.** Every case of these suites that is about an algorithm of this spec MUST pass, and a file of a suite that is not read MUST be listed with the reason. The paths are those of the publisher:
  - `suite crypto/cavp`, NIST's response files, below `csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/`: `shs/sha{byte,bit}testvectors.zip`, `sha3/sha-3{byte,bit}testvectors.zip`, `sha3/shake{byte,bit}testvectors.zip`, `mac/hmactestvectors.zip`, `aes/KAT_AES.zip`, `aes/aesmct.zip`, `aes/aesmmt.zip`, `mac/gcmtestvectors.zip`, `mac/kwtestvectors.zip`, `dss/186-4ecdsatestvectors.zip`, `dss/186-3rsatestvectors.zip`, `dss/186-2rsatestvectors.zip` and `components/ecccdhtestvectors.zip`.
  - `suite crypto/acvp`, NIST's newer files, `gen-val/json-files/<algorithm>/internalProjection.json` of `github.com/usnistgov/ACVP-Server`, for what the response files do not have: `ACVP-AES-{CTR,GMAC,KW}-1.0`, `cSHAKE-*`, `KMAC-*`, `KDA-HKDF-*`, `PBKDF-1.0`, `ECDSA-*-FIPS186-5`, `DetECDSA-SigGen-FIPS186-5`, `EDDSA-*`, `XECDH-*`, `KAS-ECC-CDH-Component-*`, `RSA-*-FIPS186-5`, `ML-KEM-*`, `ML-DSA-*`, `X-WING-*`, `TLS-v1.2-KDF-RFC7627`, `TLS-v1.3-KDF-RFC8446` and `kdf-components-srtp-1.0`.
  - `suite crypto/wycheproof`, `testvectors_v1/*_test.json` of `github.com/C2SP/wycheproof`: `hmac_*`, `hkdf_*`, `pbkdf2_*`, `kmac*`, `aes_{cbc_pkcs5,gcm,gmac,wrap}`, `chacha20_*`, `ecdh_secp{256,384,521}r1*`, `ecdsa_secp{256,384,521}r1_*`, `ec_prime_order_curves`, `x25519*`, `x448*`, `ed25519*`, `ed448`, `rsa_*`, `mlkem_*`, `mldsa_*`, `hpke_*`, `json_web_*` and `primality`. A result that Wycheproof calls `acceptable` MUST be what the standard says, and the case says where.
  - `suite crypto/x509`: `limbo.json` of `github.com/C2SP/x509-limbo` (9,810 cases); NIST's `PKITS_data.zip` with every test that `PKITS.pdf` describes in clause 4, which are 247 cases in BoringSSL's list of them; and, for Chromium's profile, `pki/testdata/` of the BoringSSL that the pinned Chromium pins.
  - `suite crypto/examples`: the examples printed in the standards, and `crypto/hpke/hpke_test_vectors.txt` of BoringSSL for HPKE.
  - WPT's `WebCryptoAPI` through spec 024 FR6, and the comparison of FR16.
- **FR7 — Post-quantum algorithms.** **ML-KEM-512, -768 and -1024** (FIPS 203) and **ML-DSA-44, -65 and -87** (FIPS 204) with a context MUST be exact, with their checks of inputs; and so MUST the combinations with an elliptic curve that TLS and Web Crypto name: X25519MLKEM768 (RFC 10024), and MLKEM768-X25519, MLKEM768-P256 and MLKEM1024-P384 (`draft-irtf-cfrg-concrete-hybrid-kems`, the version that the pinned standard cites). **SLH-DSA** (FIPS 205), which no pinned browser ships, MUST be exact before a profile that ships it is added.
- **FR8 — DER.** ASN.1 values MUST be read and written by the Distinguished Encoding Rules (X.690, clauses 8, 10 and 11), with every type that FR9 to FR12 meet: BOOLEAN, INTEGER, ENUMERATED, BIT STRING, OCTET STRING, NULL, OBJECT IDENTIFIER, RELATIVE-OID, the character strings of X.509 (UTF8String, PrintableString, IA5String, TeletexString, BMPString, UniversalString, NumericString, VisibleString), UTCTime, GeneralizedTime, SEQUENCE, SET, SEQUENCE OF, SET OF, and implicit and explicit tags with numbers of any size. The reader MUST refuse what DER does not allow, each case with its clause: indefinite and longer than necessary lengths, constructed strings, numbers with unnecessary octets, unused bits that are not zero, a BOOLEAN other than `00` or `FF`, a default value that is written out, a set out of order, and data after the value.
- **FR9 — Formats of keys.** Each of these MUST be read and written exactly, for every algorithm of FR3 and FR7 that has it:
  - **SubjectPublicKeyInfo** (RFC 5280, 4.1.2.7): RSA with `rsaEncryption` (RFC 3279, 2.3.1), `id-RSASSA-PSS` and `id-RSAES-OAEP` (RFC 4055); the curves by name (RFC 5480, RFC 8813); X25519, X448, Ed25519 and Ed448 (RFC 8410, RFC 9295); ML-DSA (RFC 9881), ML-KEM (RFC 9935) and SLH-DSA (RFC 9909).
  - **PKCS #8** (RFC 5958, and RFC 5208's first version): with RSAPrivateKey (RFC 8017, A.1.2), ECPrivateKey (RFC 5915), CurvePrivateKey (RFC 8410, 7), and the seed, the expanded key or both for ML-DSA and ML-KEM (RFC 9881, 6; RFC 9935, 6).
  - **JSON Web Key** (RFC 7517): `RSA` with `oth`, `EC` and `oct` (RFC 7518, 6), `OKP` (RFC 8037) and `AKP` (RFC 9964), and the members that Web Crypto reads (`use`, `key_ops`, `alg`, `ext`), with base64url (RFC 4648, 5) read as strictly as each standard asks.
  - **Raw**: points (SEC 1, 2.3.3), the strings of RFC 7748 and RFC 8032, and ML-KEM's and ML-DSA's public keys and seeds.
  - **COSE_Key** (RFC 9052, 7; RFC 9053; RFC 9964), which WebAuthn's `getPublicKey()` turns into a SubjectPublicKeyInfo, with the CBOR (RFC 8949) it is written in.
  - **PEM** (RFC 7468), for Node and for the test suites.
- **FR10 — Certificates.** A certificate MUST be read into every field of RFC 5280, 4.1, and every extension below, each by its own syntax; an extension that is not on this list MUST be kept with its identifier, its critical flag and its bytes. A certificate MUST be written as well, since WebRTC makes its own (P-256 with SHA-256, or RSA with 2,048 bits).
  - RFC 5280, 4.2: authority and subject key identifiers, key usage, certificate policies, policy mappings, subject and issuer alternative names, subject directory attributes, basic constraints, name constraints, policy constraints, extended key usage, CRL distribution points, inhibit any-policy, freshest CRL, authority and subject information access.
  - What browsers read besides: the list of signed certificate timestamps and the poison of a precertificate (RFC 6962, 3.1 and 3.3), the TLS feature (RFC 7633), `id-pkix-ocsp-nocheck` (RFC 6960, 4.2.2.2.1), `noRevAvail` (RFC 9608), qualified certificate statements (RFC 3739, 3.2.6), the use for delegated credentials (RFC 9345, 4.2), Microsoft's application policies and Netscape's certificate type.
  - Signatures: RSA with SHA-1, SHA-256, SHA-384 and SHA-512 (RFC 8017), RSA PSS with its parameters (RFC 4055), ECDSA with the same hashes (RFC 3279, RFC 5758), Ed25519 and Ed448 (RFC 8410), ML-DSA (RFC 9881), and unsigned certificates (RFC 9925).
- **FR11 — Paths and anchors.** Whether there is a path from a certificate to an anchor MUST be decided from the certificates that are given (those of the connection, and those a profile knows or fetches): there is one when some sequence of them passes FR4 and the profile's own conditions. The search MUST find a path whenever there is one, and a profile's limits on the search (FR16) MUST be separate from that answer, so that a browser that gives up earlier differs by a parameter and not by another algorithm. Anchors MUST be data of the profile, with their conditions.
- **FR12 — Names, revocation and transparency.** Each of these MUST be a function of its own, since which of them counts is the profile's (spec 069 FR3):
  - whether a certificate is for a host name or an address (RFC 9525, 6): names of DNS with wildcards, addresses, and no falling back to the common name;
  - certificate revocation lists (RFC 5280, 5 and 6.3), and OCSP's requests and responses (RFC 6960, RFC 9654, RFC 9919) with who may sign them;
  - signed certificate timestamps, what they sign, and the hashes and proofs of Merkle trees (RFC 6962, 2.1 and 3.2).
- **FR13 — Constructions that several specs use.** Each MUST be defined once, here, on the algorithms above:
  - **HPKE** (RFC 9180), all four modes and every algorithm that it registers, and FR7's key encapsulations where a browser uses them with it: TLS's Encrypted Client Hello (RFC 9849) needs the first mode.
  - An **authenticated cipher** as TLS, QUIC and HPKE take it: its key, nonce and tag sizes, and its two functions (RFC 5116).
  - **TLS's key derivation**: HKDF-Expand-Label and Derive-Secret (RFC 9846, 7.1), and TLS 1.2's pseudorandom function (RFC 5246, 5) with the extended master secret (RFC 7627).
  - **SRTP's** key derivation (RFC 3711, 4.3), its cipher and its authentication, and AES-GCM in it (RFC 7714).
  - **Web Push's** message encryption (RFC 8291 with RFC 8188).
  - **Signatures over HTTP messages** with Ed25519 (RFC 9421), which signature-based integrity checks.
  - **WebAuthn's pseudorandom function**: the salts and the results of its `prf` extension (Web Authentication Level 3, 10.1.4), with HMAC and SHA-256.
  - **Encrypted media's schemes** `cenc`, AES in counter mode, and `cbcs`, AES in CBC mode on one block of ten (ISO/IEC 23001-7, as the Encrypted Media Extensions name them), and **WebM's own**, AES in counter mode from a vector of 64 bits in each frame, after a byte that says whether the frame is encrypted and whether only parts of it are (WebM Encryption, 4), for Clear Key (spec 027 FR6).
  - **SFrame** (RFC 9605), for the encoded transforms of WebRTC (spec 027 FR10): its five cipher suites, three of them AES in counter mode with a truncated HMAC, the derivation of keys, salts and nonces (4.4.2, 4.4.3), and the header with its counter (4.3).
  - **UUIDs** of version 4 from 16 random bytes (RFC 9562, 5.4), for `crypto.randomUUID`.
- **FR14 — Randomness is an argument.** A function MUST NOT draw a random value: nonces, salts, seeds, the padding of encryption and the numbers that keys come from MUST be arguments, which the environment draws as `random` choices (spec 014 FR3). For each operation that takes one, the library MUST also say whether a given result is one that some value of the argument gives: for ECDSA by the only nonce that the result can have, for PSS by the salt that verification finds, for OAEP, PKCS #1 v1.5 and key encapsulation with the private key, for a generated key by FR3's pairs. What the standards leave to the implementation, such as how the primes of an RSA key are found, MUST NOT be guessed (spec 001 FR13).
- **FR15 — Errors and limits.** A function MUST give no result exactly where its standard has none, and its documentation MUST list when, with the clause. These are the cases; what an API makes of them is the API's:

  | Algorithm | No result when |
  |---|---|
  | AES | the key has not 16, 24 or 32 bytes |
  | CBC | the text is not whole blocks; with padding, the ciphertext is empty, or its last block does not end in *n* bytes of value *n*, 1 ≤ *n* ≤ 16 (RFC 5652, 6.3) |
  | CTR | *m* is 0 or more than 128; or the text has more than 2^*m* blocks, so that a counter repeats (SP 800-38A, B): Web Crypto's text is silent on this one, and Chromium refuses it |
  | GCM | the vector is empty; plaintext over 2^39 − 256 bits; vector or additional data over 2^64 − 1 bits; a tag of another length than FR2's (SP 800-38D, 5.2.1); a tag that is not the right one |
  | Key wrap | fewer than two blocks of 64 bits, or not whole ones; an initial value that is not the default one (RFC 3394, 2) |
  | ChaCha20 | a key that has not 32 bytes, a nonce that has not 12, a block counter past 2^32 − 1 (RFC 8439, 2.3) |
  | Poly1305 | a key that has not 32 bytes (RFC 8439, 2.5) |
  | ChaCha20-Poly1305 | the same; plaintext over 2^38 − 64 bytes; a tag that is not the right one (2.8) |
  | OCB | a nonce over 120 bits; a tag of another length than 64, 96 or 128; a tag that is not the right one (RFC 7253, 4) |
  | SHA-1, SHA-2 | a message of 2^64 bits or more; of 2^128 for SHA-384 and SHA-512 (FIPS 180-4, 1). No computer holds one, so FR17's `digest` is total all the same and says so |
  | HMAC, truncated | more bits than a digest has (RFC 2104, 5) |
  | HKDF | more than 255 digests of output (RFC 5869, 2.3) |
  | PBKDF2 | no iterations, no output, or more than 2^32 − 1 digests of it (RFC 8018, 5.2); Web Crypto answers a length of zero by itself |
  | Argon2 | a tag under 4 bytes, no lane or over 2^24 − 1, under 8 KiB of memory for each lane, no pass, or an input over 2^32 − 1 bytes (RFC 9106, 3.1) |
  | Points | the encoding is of no point of the curve: a coordinate that is not below *p*, a point off the curve, no square root, a wrong first byte or length (SEC 1, 2.3.4) |
  | ECDH | a public key that is not valid; the point at infinity as the result (SEC 1, 3.3.1) |
  | ECDSA | signing with a nonce that gives *r* = 0 or *s* = 0 (FIPS 186-5, 6.4.1); a signature is refused unless 0 < *r*, *s* < *n* (6.4.2) |
  | X25519, X448 | a string of another length; as the caller asks, a result of zeros (RFC 7748, 6) |
  | Ed25519, Ed448 | verification refuses a point that does not decode, *S* not below the order (RFC 8032, 5.1.7), and what FR16 adds |
  | RSA | a number that is not below the modulus (RFC 8017, 5); for OAEP, a message over *k* − 2*hLen* − 2 bytes, or a ciphertext that does not decode (7.1); for PSS, a modulus too short for hash and salt (9.1.1); for PKCS #1 v1.5, a message over *k* − 11 bytes (7.2.1) or a modulus too short for the hash's identifier (9.2) |
  | ML-KEM | an encapsulation key of another length or with a coefficient not below *q* (FIPS 203, 7.2); a decapsulation key or ciphertext of another length, or a key whose hash is wrong (7.3). A ciphertext that was changed gives a key all the same, the implicit rejection of Algorithm 18 |
  | ML-DSA | a context over 255 bytes (FIPS 204, 5.2); a signature or key of another length, or a hint that does not decode |
  | DER and keys | FR8's list; an algorithm with parameters that its RFC does not allow; a private key that does not belong to the public key beside it |

- **FR16 — Profiles.** What a browser does where a standard leaves it open, or where it departs from one, MUST be a parameter of its profile (spec 012 FR8, spec 001 FR13), with the place in its source that shows it, and MUST be checked by running that browser: `cargo xtask differential <browser> --crypto` compares results, errors and refusals over the algorithms of Web Crypto, and connects to a scripted server with certificates of FR6's cases. Each profile MUST pin at least the following; what the pinned releases do was read in their sources on Dec 28 2026:
  - **Which algorithms Web Crypto has.** Chromium 159: AES-CBC, -CTR, -GCM and -KW, HMAC, HKDF, PBKDF2, SHA-1 and SHA-2, the three uses of RSA, ECDSA, ECDH, Ed25519, X25519, ChaCha20-Poly1305, ML-DSA-44, -65 and -87, ML-KEM-768 and -1024, and MLKEM768-X25519. Firefox 162, and WebKit on its main branch of that day: the same without the last four (Firefox has ML-KEM behind a setting that only its nightly builds turn on). None has X448, Ed448, SHA-3 as a digest, KMAC, Argon2, OCB or SLH-DSA.
  - **Which keys.** Chromium refuses AES keys of 192 bits; it generates RSA keys only with 512 to 8,192 bits, a multiple of 8, and a public exponent of 3 or 65537, and BoringSSL reads them with 512 to 16,384 bits and an exponent of at most 33 bits. Firefox and WebKit accept 192 bits.
  - **How Ed25519 is verified.** The pinned standard asks for the equation without the cofactor and refuses keys and signatures with a point of small order. The three browsers check that equation, but differ in what they refuse before it (Annex A).
  - **What TLS offers** (spec 069 FR3): Chromium the groups X25519MLKEM768, X25519, P-256 and P-384 in this order, and signatures with ML-DSA, ECDSA, PSS and PKCS #1 v1.5, none with SHA-1; Firefox the same groups and P-521, and ECDSA and PKCS #1 v1.5 with SHA-1 last.
  - **Which certificates.** Both refuse signatures with SHA-1 and curves other than FR3's. Chromium takes RSA keys from 1,024 bits, ML-DSA, and at most 200 days of validity for certificates of public anchors issued from March 15, 2026 (100 days from March 15, 2027; 47 from March 15, 2029); Firefox takes RSA keys from 2,048 bits, from 1,024 below an anchor that a user added, and ML-DSA only in its nightly builds. Names: Chromium folds the case of ASCII letters and runs of spaces and compares the rest byte by byte; Firefox compares all bytes. Merkle Tree Certificates, which Chromium has turned off by default, belong to a version set of their own (DEC-6).
  - **How far each searches.** Chromium stops after 20 steps of its search or 60 seconds, and at 2^20 pairs of a name and a constraint; Firefox after 200,000 steps, and takes at most six intermediate certificates.
  - **Its anchors, as data.** Chromium: `net/data/ssl/chrome_root_store/root_store.certs` and `root_store.textproto` of its release (version 45), with the conditions on timestamps and versions. Firefox: `security/nss/lib/ckfw/builtins/certdata.txt` of its release (version 2.94), with the dates after which it distrusts. WebKit for Linux: the store of the system that it runs on.
  - **What it asks of revocation and transparency**: Chromium's sets of revoked certificates and its policy on timestamps; Firefox's CRLite, OCSP and its policy.
  - **Which library computes.** BoringSSL (Chromium) and NSS (Firefox) are read and compared; WebKit for Linux builds with OpenSSL unless told otherwise; Safari's CommonCrypto and CryptoKit are compared only.
- **FR17 — The shape others build on.** The library MUST offer these, all of them total and computable in the kernel, over `ByteArray` for strings of bytes and `Nat` for numbers; `none` stands for FR15's cases, and a caller that has to say which one asks the checks, which are functions too:

  ```lean
  namespace Crypto

  structure Hash where                       -- sha1, sha224 … sha512_256, sha3_224 … sha3_512, md5
    digest : ByteArray → ByteArray
    blockSize : Nat
    outputSize : Nat
    size_digest : ∀ message, (digest message).size = outputSize

  def hmac (hash : Hash) (key text : ByteArray) : ByteArray
  def hmacTruncated (hash : Hash) (t : Nat) (key text : ByteArray) : Option Bits      -- the first `t` bits
  def Poly1305.mac (key message : ByteArray) : Option ByteArray
  def Hkdf.extract (hash : Hash) (salt ikm : ByteArray) : ByteArray
  def Hkdf.expand (hash : Hash) (prk info : ByteArray) (length : Nat) : Option ByteArray
  def Pbkdf2.derive (hash : Hash) (password salt : ByteArray) (iterations length : Nat) : Option ByteArray

  structure BlockCipher where                -- 128 bits; `Aes.withKey : ByteArray → Option BlockCipher`
    encrypt : Block → Block
    decrypt : Block → Block
    decrypt_encrypt : ∀ b, decrypt (encrypt b) = b
    encrypt_decrypt : ∀ b, encrypt (decrypt b) = b
  def Cbc.encryptPadded (cipher : BlockCipher) (iv : Block) (text : ByteArray) : ByteArray
  def Cbc.decryptPadded (cipher : BlockCipher) (iv : Block) (text : ByteArray) : Option ByteArray
  def Ctr.apply (cipher : BlockCipher) (bits : Nat) (counter : Block) (text : ByteArray) : Option ByteArray
  def Ctr.applyBits (cipher : BlockCipher) (bits : Nat) (counter : Block) (text : Bits) : Option Bits
  def KeyWrap.wrap (cipher : BlockCipher) (text : ByteArray) : Option ByteArray       -- and `unwrap`

  structure Aead where                       -- AES-GCM and ChaCha20-Poly1305 under a key
    nonceSize : Nat
    tagSize : Nat
    encrypt : (nonce text aad : ByteArray) → Option ByteArray      -- the ciphertext, then the tag
    decrypt : (nonce text aad : ByteArray) → Option ByteArray
    size_encrypt : encrypt nonce text aad = some sealed → sealed.size = text.size + tagSize
    decrypt_encrypt : encrypt nonce text aad = some sealed → decrypt nonce sealed aad = some text
    encrypt_decrypt : decrypt nonce sealed aad = some text → encrypt nonce text aad = some sealed

  structure Curve where …                    -- p256, p384, p521
  def Ecdh.derive (c : Curve) (d : Nat) (q : Point c) : Option ByteArray
  def Ecdsa.sign (c : Curve) (hash : Hash) (d k : Nat) (message : ByteArray) : Option (Nat × Nat)
  def Ecdsa.verify (c : Curve) (hash : Hash) (q : Point c) (message : ByteArray) (r s : Nat) : Bool
  def Ecdsa.isSignature (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) (r s : Nat) : Bool
  def X25519.derive (k u : ByteArray) : Option ByteArray
  def Ed25519.sign (seed message : ByteArray) : Option ByteArray
  def Ed25519.verify (rule : Ed25519.Rule) (key message signature : ByteArray) : Bool
  -- Rsa.{Oaep, Pss, Pkcs1}, MlKem, MlDsa, Hpke: the same way, each random value an argument

  inductive PublicKey where …                -- one case for each algorithm; `ofSpki`, `toSpki`, `ofJwk`, …
  inductive PrivateKey where …
  def Certificate.read (der : ByteArray) : Except Der.Error Certificate
  def Path.validate (input : Path.Input) : Except Path.Error Path.Output      -- RFC 5280, 6.1.1 and 6.1.6
  def Path.find (profile : Path.Profile) (target : Certificate) (known : List Certificate) (time : Time) :
    Except Path.Error Path.Output
  end Crypto
  ```

  A change to a signature that another library uses MUST be agreed with its lane before it lands.
- **FR18 — Nothing missing in silence.** Every algorithm name that the pinned Web Crypto standard and its extension for newer algorithms register, every signature algorithm and group that a pinned profile's TLS offers, and every signature algorithm that a certificate names MUST either be computed or stop as `unsupported` with its name (spec 004 FR17): never as an invalid signature or a wrong key. A test MUST read the names from the pinned standards and refuse one that is neither.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `suite crypto/cavp` (`sha*`, `shake*`, `hmac`); `suite crypto/acvp` (`KDA-HKDF`, `PBKDF`); `suite crypto/wycheproof` (`hmac`, `hkdf`, `pbkdf2`); `TODO suite crypto/wycheproof` (`kmac`); `TODO suite crypto/acvp` (`cSHAKE`, `KMAC`); `md4_examples` (RFC 1320, A.5); `md5_examples` (RFC 1321, A.5); `hmac_truncated_example`; `shake128_bits`; `TODO argon2_examples` (RFC 9106, 5) | conformance, unit |
| FR2 | `suite crypto/cavp` (`aes*`, `gcm`, `kw`); `suite crypto/acvp` (`ACVP-AES`); `suite crypto/wycheproof` (`aes`, `chacha20`); `poly1305_examples`; `TODO ocb_examples` (RFC 7253, A) | conformance, unit |
| FR3 | `TODO suite crypto/wycheproof` (`ecdh`, `ecdsa`, `x25519`, `x448`, `ed25519`, `ed448`, `rsa`); `TODO suite crypto/cavp` (`ecdsa`, `rsa`, `ecccdh`); `TODO suite crypto/acvp` (`EDDSA`, `XECDH`, `RSA`) | conformance |
| FR4 | `TODO suite crypto/x509` (`limbo`, `pkits`); `TODO certificate_paths_cases` | conformance, unit |
| FR5 | `theorem Crypto.Test.Tables.md4_constants`; `theorem Crypto.Test.Tables.md5_constants`; `theorem Crypto.Test.Tables.sha256_constants`; `theorem Crypto.Test.Tables.sha512_constants`; `theorem Crypto.Test.Tables.sha2_initial_values`; `theorem Crypto.Test.Tables.sha512_t_initial_values`; `theorem Crypto.Test.Tables.round_constants`; `theorem Crypto.Test.Tables.rho_pi`; `theorem Crypto.Test.Aes.sbox_values`; `theorem Crypto.Aes.invCipher_cipher`; `theorem Crypto.Cbc.decryptPadded_encryptPadded`; `theorem Crypto.Cbc.encryptPadded_decryptPadded`; `theorem Crypto.Block.toNat_increments`; `theorem Crypto.Block.increments_ne`; `theorem Crypto.Ctr.apply_apply`; `theorem Crypto.Ctr.applyBits_applyBits`; `theorem Crypto.Gcm.decrypt_encrypt`; `theorem Crypto.Gcm.encrypt_decrypt`; `theorem Crypto.KeyWrap.unwrap_wrap`; `theorem Crypto.KeyWrap.wrap_unwrap`; `theorem Crypto.ChaCha20Poly1305.decrypt_encrypt`; `theorem Crypto.ChaCha20Poly1305.encrypt_decrypt`; `TODO theorem Crypto.point_add_on_curve`; `TODO theorem Crypto.Ecdsa.verify_sign`; `TODO theorem Crypto.Rsa.decrypt_encrypt`; `TODO theorem Crypto.Der.read_write`; `theorem Crypto.Prime.pocklington`; `theorem Crypto.Primes.certified`; `pocklington_refuses`; `theorem Crypto.Field.mul_inv`; `theorem Crypto.Field.sqrt_isSome`; `field_seven`; `field_p256` | proof |
| FR6 | `every_file_of_a_suite_is_read_or_listed`; `a_file_of_an_unknown_algorithm_stops_the_suite`; `only_the_right_answer_passes`; `a_wrong_result_is_told_from_the_right_one`; `hkdf_is_asked_with_the_parties_and_the_length`; `groups_have_their_sections`; `TODO suite crypto/examples`; `TODO suite wpt/WebCryptoAPI` | conformance, unit |
| FR7 | `TODO suite crypto/acvp` (`ML-KEM`, `ML-DSA`, `X-WING`); `TODO suite crypto/wycheproof` (`mlkem`, `mldsa`) | conformance |
| FR8 | `TODO der_refuses_what_is_not_canonical` (a case for each rule of the list); `TODO theorem Crypto.Der.write_read` | unit, proof |
| FR9 | `TODO suite crypto/wycheproof` (`ecdh_*_{pem,webcrypto}`, `x25519_{asn,jwk,pem}`, `json_web_key`); `TODO keys_read_back` | conformance, unit |
| FR10 | `TODO suite crypto/x509`; `TODO certificate_extensions_cases` (each extension of the list) | conformance, unit |
| FR11 | `TODO suite crypto/x509` (`limbo/bettertls`); `TODO theorem Crypto.Path.find_complete` | conformance, proof |
| FR12 | `TODO server_names_cases` (RFC 9525); `TODO suite crypto/x509` (`limbo` with revocation lists, `pkits`); `TODO timestamps_cases` | unit, conformance |
| FR13 | `TODO suite crypto/examples` (RFC 9180, RFC 8291, RFC 3711, RFC 9001, RFC 9421, RFC 9605); `TODO suite crypto/wycheproof` (`hpke`); `TODO suite crypto/acvp` (`TLS`, `srtp`) | conformance |
| FR14 | `TODO possible_results_are_recognized` (each operation, with results of its own and changed ones); `review: no function of the library draws a value` | unit, review |
| FR15 | `aes_key_sizes`; `cbc_limits`; `padding_limits`; `ctr_limits`; `gcm_limits`; `keyWrap_limits`; `chacha20_limits`; `chacha20Poly1305_limits`; `poly1305_examples`; `hmac_truncated_example`; `hkdf_limit`; `pbkdf2_limits`; `TODO each_limit_has_its_case` (a case just inside and one just outside of each row); `TODO suite crypto/wycheproof` (`invalid`) | unit, conformance |
| FR16 | `TODO xtask differential chromium --crypto`; `TODO xtask differential firefox --crypto`; `TODO xtask differential webkit --crypto` | differential |
| FR17 | `xtask deps` (nothing but Lean's own library is imported); `review: the signatures against this list, with each lane that uses one` | integration, review |
| FR18 | `TODO every_registered_algorithm_is_known` | unit |

## Decision log

### DEC-1 — Exact, without timing claims

vjeux, Dec 28 2026: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The algorithms define their results exactly, so a browser's results can be checked bit for bit. Timing is not modeled (spec 001 FR2), so side channels are outside the claims. Coordinator's decision, Dec 28 2026.

### DEC-2 — Post-quantum algorithms are part of it

Chromium 159 ships ML-KEM, ML-DSA and their combination with X25519 in Web Crypto and accepts ML-DSA in TLS, and Chromium and Firefox both offer X25519MLKEM768 first. A browser's traffic and Web Crypto cannot be computed without them, so they are requirements (FR7), not later work. Coordinator's decision, Dec 28 2026.

### DEC-3 — What is left out

Left out because no pinned browser does it with its default settings: DES, Triple DES, RC4, DSA, Diffie-Hellman over finite fields, curves other than FR3's, AES in CFB, OFB, CCM, XTS and SIV modes, and key wrap with padding (RFC 5649). DES (in NTLM's first version), Triple DES and Diffie-Hellman are in Firefox behind settings that are off, and the first in Chromium too. The suites' files for these are on the list of FR6 with this reason. Node's `crypto` reaches more of them through OpenSSL; what spec 021 asks for of those joins this spec by a requirement of its own. Proposed by the crypto lane; coordinator's decision, Dec 28 2026.

### DEC-4 — No result is `none`, and the reason is asked for

A function that can fail in one way gives `none` (FR15): a decryption that told its reasons would say more than its standard, and an API that has to tell them apart has its own checks before it. Only parsing and path validation give a reason, since a browser shows which check failed. Proposed by the crypto lane; coordinator's decision, Dec 28 2026.

### DEC-5 — Verification of Ed25519 takes its rule as an argument

RFC 8032, 5.1.7 allows two equations, which differ for keys and signatures with a part of small order; the pinned Web Crypto standard asks for one of them and for checks that not every implementation does, as its own issue 423 says. One choice inside the definition would be wrong for one of the browsers, so the rule is an argument that the profile gives. Proposed by the crypto lane; coordinator's decision, Dec 28 2026.

### DEC-6 — The standards as they are today, with their errata

Where a document was replaced, the new one counts: RFC 9846 for TLS 1.3 (of July 2026, in place of RFC 8446), RFC 9919 for OCSP's lightweight profile, and RFC 5280 with its seven updates. NIST lists corrections that are not in the texts yet for FIPS 186-5, FIPS 203, FIPS 204 and SP 800-186; they are read with them, and one that changes an algorithm is applied and named where it applies. Drafts count at the version that the pinned standard or browser cites. Proposed by the crypto lane; coordinator's decision, Dec 28 2026. What a browser has but has turned off by default, such as Merkle Tree Certificates in Chromium 159, enters behind the version set in which it is on. Coordinator's decision, Dec 28 2026.

### DEC-7 — Names, Node's algorithms, and features other specs take in

The crypto lane's three open points, settled as it proposed. Comparing the strings of names (RFC 5280 §7.1 with RFC 4518's preparation, which needs Unicode's normalization) is an argument of path validation, which the environments give from `Unicode`: the pinned browsers do without it (Chromium folds ASCII only), so only the reference needs it, and `Crypto` keeps importing nothing (spec 060 FR2). Which of Node's `crypto` algorithms come in is decided with spec 021's phase 3, by its documentation's list. A feature that no spec of this repository named yet and that needs cryptography (Private State Tokens, now in spec 029 FR21; signed exchanges; device-bound sessions; signed web bundles) is named by the spec that takes it in, with its protocol, and the cryptography it adds becomes a requirement here. Coordinator's decision, Dec 28 2026.

## Annex A — What the pinned browsers do, and where it shows

Read on Dec 28 2026 in the sources of Chromium 159.0.8154.112 with its BoringSSL (`7968531b`), Firefox 162.0.2 with its NSS, and WebKit's main branch (`3e61919d`). Each row is a parameter of the profile (FR16) and a case of its comparison; an empty cell is one that nobody has read yet.

| What | Chromium | Firefox | WebKit |
|---|---|---|---|
| Web Crypto's algorithms | `components/webcrypto/algorithm_registry.cc`; the newer ones by the feature `WebCryptoPQC`, stable | `dom/crypto/WebCryptoTask.cpp`; ML-KEM by `dom.webcrypto.encapsulation.enabled`, on in nightly builds | `crypto/CryptoAlgorithmIdentifier.h`: none of the newer ones |
| AES keys | 128 and 256 bits; 192 is an `OperationError` | 128, 192, 256 | 128, 192, 256 |
| AES-CTR past its counter | `DataError` when the text has more than 2^m blocks (`algorithms/aes_ctr.cc`) | | no check of its own (`algorithms/CryptoAlgorithmAESCTR.cpp`) |
| RSA keys it generates | 256 to 8,192 bits, a multiple of 8, exponent 3 or 65537 (`algorithms/rsa.cc`); BoringSSL then refuses under 512 bits | | an odd exponent from 3, of 32 bits (`openssl/CryptoKeyRSAOpenSSL.cpp`) |
| RSA keys it reads | 512 to 16,384 bits, exponent of at most 33 bits (`crypto/fipsmodule/rsa/`) | 128 to 16,384 bits, exponent of at most 64 bits (`lib/freebl/blapit.h`) | |
| Ed25519, before the equation | *S* not below the order, a key that does not decode; compares *R* as bytes (`crypto/curve25519/curve25519.cc`) | *S* not below the order, a key or an *R* that does not decode; compares *R* as a point (`lib/freebl/verified/Hacl_Ed25519.c`) | the same as OpenSSL, and refuses a key or *R* of small order (`openssl/CryptoAlgorithmEd25519OpenSSL.cpp`) |
| Integrity metadata | `sha256`, `sha384`, `sha512`, `ed25519` (`platform/loader/subresource_integrity.cc`) | `sha256`, `sha384`, `sha512` (`dom/security/SRIMetadata.cpp`) | `sha256`, `sha384`, `sha512` (`loader/ResourceCryptographicDigest.cpp`) |
| WebAuthn's algorithms by name | ES256, EdDSA, RS256, ML-DSA-44, -65, -87 (`device/fido/public/fido_constants.h`) | ES256 and RS256 when the page names none (`dom/webauthn/WebAuthnHandler.cpp`) | ES256, EdDSA, RS256, ML-DSA-44, -65, -87 (`Modules/webauthn/WebAuthenticationConstants.h`) |
| HTTP's Digest | MD5, SHA-256, each also `-sess` (`net/http/http_auth_handler_digest.cc`) | the same (`netwerk/protocol/http/nsHttpDigestAuth.cpp`) | not in WebKit: the platform's network library |
| TLS groups, in order | X25519MLKEM768, X25519, P-256, P-384, with shares for the first two (`net/ssl/ssl_config_service.cc`) | X25519MLKEM768, X25519, P-256, P-384, P-521 (`security/manager/ssl/nsNSSIOLayer.cpp`) | the platform's network library |
| TLS signatures it accepts | ML-DSA-44, -65, -87; ECDSA on P-256 and P-384; PSS and PKCS #1 v1.5 with SHA-256, SHA-384, SHA-512 (`net/socket/ssl_client_socket_impl.cc`) | ECDSA on P-256, P-384 and P-521; PSS and PKCS #1 v1.5 with the same; ECDSA and PKCS #1 v1.5 with SHA-1; ML-DSA in its list too (`security/manager/ssl/EnabledSignatureSchemes.h`) | the platform's network library |
| Certificates: signatures | PKCS #1 v1.5, PSS and ECDSA with SHA-256, SHA-384, SHA-512; ML-DSA; not SHA-1 (`pki/simple_path_builder_delegate.cc`) | the same, ML-DSA only in nightly builds (`security/certverifier/NSSCertDBTrustDomain.cpp`) | |
| Certificates: RSA | from 1,024 bits (`net/cert/cert_verify_proc_builtin.cc`) | from 2,048 bits; from 1,024 below an anchor that is not built in (`security/certverifier/CertVerifier.cpp`) | |
| Certificates: validity below a built-in anchor | 398 days; 200 when issued from March 15, 2026; 100 from March 15, 2027; 47 from March 15, 2029 (`net/cert/cert_verify_proc.cc`) | no limit in the verifier | |
| Certificates: names | ASCII case and runs of spaces are folded, the rest compared as bytes (`pki/verify_name_match.cc`) | compared as bytes (`lib/mozpkix/lib/pkixbuild.cpp`) | |
| Certificates: extensions understood | those of `pki/parse_certificate.h` and `pki/certificate_policies.h`; any other critical one is an error | those of `lib/mozpkix/lib/pkixcert.cpp`; policy constraints are accepted and ignored | |
| Search for a path | 20 steps, 60 seconds; 2^20 pairs of name and constraint | six intermediates, 200,000 steps (`lib/mozpkix/lib/pkixbuild.cpp`) | |
| Anchors | `net/data/ssl/chrome_root_store/`, version 45, 95 certificates | `lib/ckfw/builtins/certdata.txt`, version 2.94, 167 certificates | the platform's store |
| Timestamps (Certificate Transparency) | two for up to 180 days of validity, three beyond, from logs of different operators (`components/certificate_transparency/chrome_ct_policy_enforcer.cc`) | two and three likewise (`security/ct/CTPolicyEnforcer.cpp`) | |
| Revocation | sets of revoked certificates that it is sent (`net/cert/crl_set.cc`) | CRLite, enforced; with it, OCSP only for certificates of extended validation, and a missing answer is tolerated (`modules/libpref/init/StaticPrefList.yaml`) | |
| Merkle Tree Certificates | off (`kVerifyMTCs` in `net/base/features.cc`) | none | none |
