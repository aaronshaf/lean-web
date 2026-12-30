# A type that nobody defines, in a TLS extension

**Clause**: RFC 6066, January 2011, §5.

**What the text says.** The structure of a certificate's address has a byte between the address and the hash:

```
struct {
  opaque url<1..2^16-1>;
  unint8 padding;
  opaque SHA1Hash[20];
} URLAndHash;
```

**The problem.** There is no type `unint8`. A byte is `uint8` in the language of these structures (RFC 5246 §4.4), and the sentences below speak of one byte: “The "padding" byte MUST be 0x01. It is present to make the structure backwards compatible.” It should be `uint8 padding;`.

**What the transcription does.** The generator refuses types that nobody defines, which is how this one was found. The sentence about the padding says what the field is, so it has its type from there, and its value: `Net.Tls.URLAndHash` is written with the byte `01` between the address and the hash. The Lean says that `unint8` is no type. Nothing is corrected.

**What the implementations do.** One byte is the only thing that the word can mean, so no message is read or written in another way. Among the connections with OpenSSL 3.5.9 that we have, none sends this message, `certificate_url`.

**Known elsewhere.** The RFC Editor has three errata for RFC 6066, as of Feb 12 2026, and none is about this place. We report nothing ourselves (spec 002 FR8).
