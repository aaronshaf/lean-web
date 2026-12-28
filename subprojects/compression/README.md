# Compression formats

The compressed formats that a browser reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and the LZW of GIF. PNG, WOFF2, HTTP and Compression Streams decode through them.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 062](specs/062-compression/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Compression/` is its library, `Compression`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

## The library

Every decoder takes a byte string and limits, and gives what it decoded, how much of the input that was, and how it ended, also when a stream is malformed, cut short, or too large:

```lean
import Compression.Zlib

Compression.Zlib.decode data { output := some 1_000_000 }
-- ⟨output, used, .done⟩, or .needsInput, .limit .output, .error .dataCheck, …
```

| Format | Module | What decodes it |
|---|---|---|
| DEFLATE (RFC 1951) | `Compression.Deflate.Inflate` | `Deflate.decode`, with a text that both sides know before it |
| zlib (RFC 1950) | `Compression.Zlib` | `Zlib.decode`, with preset dictionaries |
| gzip (RFC 1952) | `Compression.Gzip` | `Gzip.decode` for one member, `Gzip.decodeFile` for all of a file |
| CRC-32, Adler-32 | `Compression.Crc32`, `Compression.Adler32` | `of`, and `update` for the next piece |

A format is the reading of one element (`Format.next`), and one loop runs them all. What holds for every format is proved about that loop, in `Compression/Decode.lean`: a stream is exactly the bytes that are used, whatever follows them; fewer bytes ask for more; a decoder goes on from where it stopped (`Format.runFrom`, `Stop.goOn`); and limits only cut the output short.

## What the texts leave open

A decoder has to do something with every input, and the standards do not always say what. This is what the decoders here do, and why. Which error a stream has that has several, and how many bytes it takes to see it, is as in the reference decoder.

| Where | What the text says | What is done here |
|---|---|---|
| RFC 1951 §3.2.5, extra bits | “stored with the most-significant bit first, e.g., bits 1110 represent the value 14”, against §3.1.1 | The least-significant bit first, as every number. Erratum 7764, reported and not verified, says the same; zlib and all browsers do it |
| RFC 1951 §3.2.7, HDIST | Up to 32 distance codes, and a decompressor must accept them (§3.3) | `Rules.standard` accepts 32, `Rules.zlib` 30 ([DIFFERENCES.md](../../DIFFERENCES.md)) |
| RFC 1951 §3.2.7, one code of one bit | Allowed for distances | Allowed for literals and lengths too, as in zlib |
| RFC 1951 §3.2.1, codes that leave bits without a symbol | Every node of the tree has two edges | An error, but for one code of one bit, and for no distance codes at all |
| RFC 1951 §3.2.7, a code length code without lengths | Nothing | Every bit is a length of 0, as in zlib, so the block has no code for its end |
| RFC 1951 §3.2.5, code 284 with five bits of 1 | The table ends that row at 257 | 258, as in zlib |
| RFC 1951, bits after the last block | Nothing | Ignored |
| RFC 1950 §2.2, a distance beyond the window that CINFO gives | Nothing | Taken, as in all browsers. Node's own streams make it depend on where the output is cut |
| RFC 1952 §2.3.1, CRC16, CRC32 and ISIZE | A decompressor “need not examine” them (§2.3.1.2) | Checked, as in zlib |
| RFC 1952 §2.2, after the last member | Nothing | `Gzip.decode` leaves it to whoever asked; `Gzip.decodeFile` takes it for a member |

## Checking

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Compression
cargo xtask full-check --cycle --sub-project compression
```

What it is checked against:

```
cargo xtask conformance compression/vectors
cargo xtask conformance compression/encoders
cargo xtask differential compression/node
```

`vectors` are streams that others publish with what is right: those of zlib's own tests. `encoders` are streams that the encoders of the pinned Node write, at every level and with every other setting. The comparison writes streams of its own, damages them, and asks Node's decoders and these how they end, after which byte, and with what output; it keeps what differs in `target/differential/compression/node/`, for `--case`. `crates/compression-tests/` has all three.
