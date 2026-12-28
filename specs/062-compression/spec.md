**ID**: `062-compression` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: compression · **Builds on**: spec 011, spec 060

# Compression formats

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The compressed formats the stack reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard and GIF's LZW. PNG (spec 066), WOFF2 (spec 064), HTTP's content codings (spec 069), WebSocket's compression and Compression Streams all decode through them. Each format's specification defines decoding exactly, so decoding is exact here; encoding, which the formats leave open, gives any valid stream, checked by decoding it. A standalone sub-project (spec 060).

## Terms

- **Reference decoders**: zlib, Brotli's and Zstandard's reference implementations, used as the differential reference (FR5).

## Requirements

- **FR1 — Formats.** DEFLATE (RFC 1951) with zlib (RFC 1950) and gzip (RFC 1952), Brotli (RFC 7932, with its built-in dictionary as data), Zstandard (RFC 8878, with dictionaries and skippable frames) and the LZW of GIF MUST decode exactly, every error of a malformed stream included.
- **FR2 — Total decoders with limits.** Every decoder MUST be total and structural; the size of the output and the ratio of expansion MUST be named limits (spec 011 FR8), so that a decompression bomb stops at a limit instead of exhausting memory.
- **FR3 — Encoders as allowed sets.** Where the stack encodes (CompressionStream, permessage-deflate), the result MUST be a choice among the valid streams that decode to the input (spec 001 FR13); an engine profile MAY pin its engine's encoder for comparisons.
- **FR4 — Theorems.** Each decoder SHOULD carry a theorem that it consumes exactly the bytes of the stream it decodes, and that stored blocks decode to their contents; a pinned encoder SHOULD carry a theorem that decoding its output gives its input.
- **FR5 — Conformance.** Each format's published test vectors, and a corpus of streams written by the reference encoders at every level, MUST decode to what the reference decoders give; `cargo xtask differential --compression` MUST compare decoders on generated and mutated streams.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite compression/vectors` | conformance |
| FR2 | `TODO decompression_bombs_stop_at_a_limit` | unit |
| FR3 | `TODO encoded_streams_decode_to_their_input` | unit |
| FR4 | `TODO theorem Compression.inflate_consumes_its_stream` | proof |
| FR5 | `TODO xtask differential --compression` | differential |

## Decision log

### DEC-1 — Decoding exact, encoding as a set

vjeux, Dec 28 2026: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The formats define their decoders bit for bit and leave their encoders free, so the first are exact and the second are sets. Coordinator's decision, Dec 28 2026.
