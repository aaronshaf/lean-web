**ID**: `062-compression` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: compression · **Builds on**: spec 011, spec 060

# Compression formats

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The compressed formats the stack reads and writes: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and GIF's LZW, with the dictionaries that HTTP and WebSocket share between streams. Each format's specification defines decoding bit for bit, so decoding is exact here, down to which error a malformed stream has and how many bytes it takes to see it. The formats leave encoding open, so an encoder's result is any valid stream, checked by decoding it; where an engine's encoder is known, its profile pins the bytes.

Everything above reads through this one library: PNG's image data, color profiles and text (spec 066), GIF's pixels (spec 066), WOFF, WOFF2 and compressed SVG glyphs (spec 064), HTTP's content codings, WebSocket's compression and TLS's compressed certificates (spec 069), and `CompressionStream` and `DecompressionStream` (spec 020). A standalone sub-project (spec 060).

## Terms

- **Stream**: one compressed data set, from its first byte to the byte in which its format says it ends: a DEFLATE stream ends with its last block, a zlib stream with ADLER32, a gzip member with ISIZE, a Brotli stream with its last meta-block, a Zstandard frame with its last block or its checksum, a GIF's LZW data with its End of Information code.
- **Used bytes**: how many bytes of the input belong to what was decoded.
- **Element**: the smallest part of a stream that a decoder reads whole: a header, a literal, a pair of a length and a distance, a block's description.
- **Reference decoders**: zlib, Brotli's and Zstandard's reference implementations (FR14 says at which versions), and for GIF's LZW the decoder of each engine.
- **Rules**: the parameter of a decoder that says what to do where live decoders leave the text, or where the text is silent and they disagree (FR13, spec 060 FR6).
- **User**: what calls a decoder: an image decoder, HTTP, a stream of the web platform. What a user makes of an error, of an input that ends early and of bytes after the stream is the user's, not the format's.

## Requirements

- **FR1 — The formats and their texts.** The library MUST decode exactly, as these texts define them:
  - DEFLATE: RFC 1951, with errata 7764 (extra bits have their least significant bit first) and 8429 (what one distance code of length zero is);
  - zlib: RFC 1950; gzip: RFC 1952;
  - Brotli: RFC 7932, with erratum 6977 (an implicit distance reads no block switch), and RFC 9841's extensions as FR9 has them;
  - Zstandard: RFC 8878, with errata 6441, 6442, 8085 and 8195 (its tables and examples), 7297 (four streams have at least six literals), 8668, 9223, 9228, 9266 and 9267 (which tree, dictionary, checksum, repeat offsets and number of sequences are meant), updated by RFC 9659 (the window of the `zstd` content coding);
  - LZW as GIF has it: GIF89a's appendix F and its cover sheet.

  Few of these errata are verified. Each one used MUST be listed in the sub-project's README with its status, what it changes, and the run of the reference decoder that agrees with it. Formats that the texts leave out are out: Zstandard's frames from before version 0.8, frames without a magic number, and DEFLATE64.
- **FR2 — Total decoders with limits.** Every decoder MUST be total and structural, with a bound on its steps that follows from the size of its input and a theorem that the bound is never reached. These limits MUST be named, and be parameters (spec 011 FR8): `output`, the most bytes a stream may decode to; `ratio`, the most output for each used byte; `window`, the largest window a stream may ask for (Zstandard's Window_Size, Brotli's WBITS). A stream that would exceed a limit MUST stop with the limit's name; its output is then exactly the bytes that the stream says, up to the limit, never one fewer or more. Without limits, decoding MUST never stop for want of anything but input.
- **FR3 — Encoders as allowed sets.** The valid streams of each format that the stack writes MUST be a relation between an input and a stream, so that an encoder's result is a choice among the streams that decode to the input (spec 001 FR13), and any stream can be checked against it. The relation MUST include every stream that the format allows: how the input is split into blocks and elements, every code, every way of writing a length. It MUST exclude what the format's text forbids to encoders and lets decoders accept.
- **FR4 — Theorems.** For every decoder, a theorem MUST say each of the following, for all inputs, limits, rules and dictionaries:
  1. a stream that decodes uses exactly its bytes: whatever follows them, the result is the same, and any fewer bytes are no stream but ask for more input;
  2. decoding goes on: from where a run stopped for want of input, more input gives what the whole input gives, so that input may arrive in any pieces;
  3. output only grows, and stays within its limits;
  4. an input that is refused is refused whatever follows it, with the same error.

  For every encoder relation of FR3, a theorem MUST say that decoding a stream of the relation gives its input and uses all of it; for each format that stores bytes uncompressed, a theorem MUST say it of an encoder that only stores. For prefix codes, a theorem MUST say that the codes a list of lengths gives (RFC 1951 §3.2.2) are prefix-free exactly when the lengths satisfy Kraft's inequality, and complete exactly when they reach it.
- **FR5 — Conformance.** Every published vector of FR15 MUST decode to what it says, and every stream that the reference encoders write from the inputs of FR15 MUST decode to its input: at every level, with every value of each other setting (strategy, window, memory, block size, postfix bits and direct distances, kind of text), with and without dictionaries and checksums, and with each kind of flush. An input of more than a megabyte MAY have every level and every large window only. `cargo xtask differential compression/node` MUST write streams, damage them (bits, bytes, truncation, repetition, splicing of two streams), and compare for each the ending, the error by name, the byte that shows it, the output and the used bytes with the reference decoder's. `cargo xtask differential compression/<browser>` MUST do the same for `DecompressionStream`, for a response with each content coding, and for `CompressionStream`'s bytes.
- **FR6 — One interface.** Every decoder MUST be a function from a byte string, limits, rules and what else its format takes (a dictionary, a minimum code size) to one type of result, `Decoded ε`:

  ```lean
  structure Decoded (ε : Type) where
    output : ByteArray   -- what was decoded, also before an error, a limit or the end of the input
    used   : Nat         -- the bytes of the input that belong to it
    ended  : End ε       -- done | needsInput | limit (output | ratio | window) | error (e : ε)
  ```

  and MUST also be there as a `Format`, whose state, output and position a user can keep between pieces of input (FR12). Byte strings are `ByteArray`. The functions are `Deflate.decode`, `Zlib.decode`, `Gzip.decode` (one member), `Gzip.decodeFile`, `Lzw.decode`, `Brotli.decode`, `Zstd.decode` (one frame), `Zstd.decodeFrames`; `Crc32.of`, `Crc32.update`, `Adler32.of`, `Adler32.update` and `Xxh64.of` are there for others. The kernel MUST be able to run each on small inputs (spec 005), and compiled code SHOULD decode at least 10 MB of output each second.
- **FR7 — Every error has a name.** Each way in which a stream can be malformed MUST be one constructor of its format's error type, whose comment quotes the sentence of the text that the stream breaks. When a stream has several faults, the error MUST be the one that the reference decoder reports, after the same used bytes. The errors are at least:
  - DEFLATE: reserved block type; LEN and NLEN that are not complements; HLIT or HDIST out of range; a code length code, literal/length code or distance code whose lengths are those of no code; a repeat before the first length or past the last; no code for the end of the block; bits that are no literal/length code or no distance code, among them the codes 286, 287, 30 and 31 that never occur; a distance beyond the beginning of the output.
  - zlib: FCHECK, CM, CINFO above 7, an unknown or unexpected dictionary, ADLER32, and DEFLATE's.
  - gzip: ID1 and ID2, CM, reserved flags, CRC16, CRC32, ISIZE, and DEFLATE's.
  - LZW: a minimum code size out of range, a code beyond the table, a first code that is no color, no Clear at the beginning where the profile asks for one.
  - Brotli: the reserved WBITS; a reserved bit; MNIBBLES and MSKIPLEN longer than their number needs; an alphabet symbol out of range, or twice, in a simple prefix code; a code of code lengths, or a code, whose space is not used up exactly; a repeat in a context map past its end; a block switch with one block type; MLEN exceeded by literals, a copy or a word; a distance that is zero or less; a copy over the end of the LZ77 dictionary, where the rules refuse it; a dictionary word of a length that has none; a transformation out of range; padding bits that are not zero, before uncompressed data and metadata and after the last meta-block.
  - Zstandard: an unknown magic number; the reserved bit of the frame header; a window above the limit; a dictionary that is missing, of another identifier, or malformed; a reserved block type; a block larger than Block_Maximum_Size; Frame_Content_Size that is not the size of the content; the literals' sizes and streams; a Huffman description, or weights, of no tree; streams that are not used up exactly; an accuracy log out of range; an FSE distribution that does not add up; the reserved mode bits; a mode that repeats a table that is not there; an offset of zero, or beyond the window or the content; more literals or sequences than there are; the content checksum.
- **FR8 — DEFLATE, zlib and gzip.** The decoder MUST read: BFINAL and BTYPE; stored blocks of 0 to 65,535 bytes, whose padding bits are ignored; the fixed codes, with the 288 literal/length and 32 distance codes that make them complete; dynamic codes with HLIT, HDIST, HCLEN, the order of code lengths, and the repeats 16, 17 and 18, which may cross from the first code to the second; lengths of 3 to 258 and distances of 1 to 32,768, with copies that overlap themselves; and a history before the output, which preset dictionaries and context takeover are (FR9, FR12). zlib's header MUST be checked as RFC 1950 §2.3 asks; the window that CINFO declares MUST NOT limit distances, as no decoder of a browser does. gzip MUST read FTEXT, FHCRC, FEXTRA with XLEN, FNAME, FCOMMENT, MTIME, XFL and OS, check CRC16, CRC32 and ISIZE (modulo 2³²), and decode both one member, with what follows it left to the user, and a whole file of members.
- **FR9 — Dictionaries.** Each format's shared context MUST be a parameter of its decoder:
  - zlib's preset dictionaries, found by their Adler-32 (RFC 1950 §2.2), and DEFLATE's history without a header (RFC 7692 §7.1.1);
  - Zstandard's dictionaries (RFC 8878 §5): the magic number, Dictionary_ID, the entropy tables, the three repeat offsets and the content; and raw content, without any of these;
  - Brotli's LZ77 dictionary (RFC 9841 §3.2), one prefix of raw bytes that distances reach before they reach the static dictionary.

  HTTP's codings with a dictionary, `dcb` and `dcz` (RFC 9842 §4 and §5), MUST be read with their headers, the SHA-256 of the dictionary checked by the user (spec 063), and with their windows: at most 16 MB for `dcb`; for `dcz` at least 8 MB or 1.25 times the dictionary, whichever is more, up to 128 MB. RFC 9841's large windows (§6, WBITS up to 62) MUST be read where a rule allows them: no browser of the version set does, and a tentative test of WPT asks for them. Its custom static dictionaries (§3.1, §5) and its framing format (§8) SHOULD follow last, because nothing in a browser reads them.
- **FR10 — Brotli.** The decoder MUST read: WBITS (10 to 24); meta-blocks with ISLAST, ISLASTEMPTY, MNIBBLES, MLEN, MSKIPBYTES and MSKIPLEN with skipped metadata, and ISUNCOMPRESSED; the numbers of block types, their codes and first counts for literals, commands and distances; NPOSTFIX and NDIRECT; the four context modes with their lookup tables (§7.1); context maps with run lengths and the inverse move-to-front transform; simple prefix codes of 1 to 4 symbols and complex ones; the 704 insert-and-copy commands with their extra bits and implicit distance zero; block switches; distances through the ring buffer of the last four, direct, and with postfix; and references to the static dictionary with its 121 transformations, in the order of §8. The dictionary (122,784 bytes, whose CRC-32 is 0x5136cb04), the numbers of words by length, the transformations and the context lookup tables MUST be generated from the pinned text of RFC 7932 (spec 003 FR8), and the generator MUST check the CRC-32s that appendix C, appendix B and §7.1 give.
- **FR11 — Zstandard.** The decoder MUST read: frames with every field of their header (the descriptor's flags, Window_Descriptor, Dictionary_ID of 0, 1, 2 or 4 bytes, Frame_Content_Size of 0, 1, 2, 4 or 8 bytes); raw, RLE and compressed blocks up to Block_Maximum_Size; raw, RLE, compressed and treeless literals in one stream or four with a jump table; Huffman trees described directly or by FSE; sequences with their number in one, two or three bytes and predefined, RLE, compressed and repeated tables; the codes of literal lengths, match lengths and offsets with their extra bits; the three repeat offsets and their exceptions when there are no literals; the content checksum (the lower four bytes of XXH64); skippable frames; and files of several frames. The default distributions, the tables of codes and the decoding tables of appendix A MUST be data that is checked against the text (spec 010 FR3), and the tables that FSE builds from the default distributions MUST equal appendix A's.
- **FR12 — Pieces of input.** A decoder MUST take its input in pieces of any size, among them empty ones, and give after each piece the output that the input so far decides, as the reference decoder does when it is asked to flush: `DecompressionStream`, HTTP bodies that are shown while they arrive, and progressive images see this. WebSocket's permessage-deflate (RFC 7692) MUST be a run of DEFLATE that ends each message after the four bytes `00 00 FF FF` that the receiver appends, keeps the last bytes of the window (LZ77 window sizes of 2⁸ to 2¹⁵) for the next message or drops them, as the negotiated parameters say, and refuses a distance beyond that window.
- **FR13 — Where the text and live decoders part.** The rules `standard` MUST do what the text says. For each browser and engine profile, the rules MUST be what its decoder does, checked by running it, wherever that is something else or the text is silent. Every such case MUST have a line in the README with the clause, what it says, what each decoder does and the test; each case in which a decoder leaves the text MUST be in DIFFERENCES.md. The cases known are:
  - RFC 1951 §3.2.7 and §3.3 allow 31 and 32 distance codes in a header; zlib, and with it all three browsers, refuse them;
  - RFC 1951 §3.2.7 allows a distance code with one code of one bit, and does not say whether a literal/length code may be one too; zlib and all three browsers accept it, and refuse every other code that leaves bits without a symbol;
  - RFC 1950 does not say what a distance beyond the window of CINFO is; all three browsers accept it;
  - RFC 8878 §3.1.1.3.2.1 says that the reserved bits of the modes "must be all zeroes" and not what a decoder does with others (rejected erratum 9227); Zstandard refuses them since its version 1.5.6;
  - GIF89a does not say what a code beyond the table, a missing Clear or a missing End of Information means; the engines' readers differ (spec 066 FR2);
  - Zstandard's reference decoder limits the window to 2²⁷ bytes unless told otherwise, and browsers to 8 MB for the `zstd` coding (RFC 9659).
- **FR14 — The reference decoders are pinned.** Comparisons MUST run against the zlib, Brotli and Zstandard inside the pinned Node release, whose versions the comparison prints, and against each browser of the version set. What a browser's build takes from the system it runs on (WebKit's Linux builds take zlib, Brotli and Zstandard from there) MUST be pinned with it, or its results are not a profile.
- **FR15 — Vectors and corpora.** The suite `compression/vectors` MUST run, each from its pinned upstream (spec 003 FR7):
  - RFC 7692 §7.2.3: the six examples; RFC 1952 §8 and RFC 1950 §9: the check values of their sample code;
  - madler/zlib: the streams of `test/infcover.c` with the endings it asserts, and `contrib/puff/zeros.raw`;
  - google/wuffs: `test/data/artificial-deflate/*.deflate`, the `.deflate`, `.zlib` and `.gz` files of `test/data/`, its `.giflzw` files, and the LZW data of `test/data/artificial-gif/pixel-data-*.gif`;
  - google/brotli: `tests/testdata/*.compressed*`, the synthetic streams of `js/decode_synth_test.ts`, valid and not, and the streams in `js/test_data.tar`, whose names have the check value of their output;
  - facebook/zstd: `tests/golden-decompression/`, `tests/golden-decompression-errors/`, `tests/golden-dictionaries/`, `tests/dict-files/`, and the frames written out in `doc/decompressor_errata.md` and `doc/decompressor_permissive.md`;
  - the inputs of the reference encoders: the texts and binaries of `tests/testdata` in google/brotli and `tests/golden-compression` in facebook/zstd, empty and one-byte inputs, incompressible bytes, long runs, and sizes around each format's boundaries (65,535 and 65,536; 128 KB; each window size).

  The web platform's own tests of these formats (WPT's `compression/`, `fetch/content-encoding/`, `fetch/compression-dictionary/`, and the compressed messages of `websockets/`) run through the browser environment (spec 020, spec 069).
- **FR16 — Content codings.** The library MUST decode the body of a response by its content codings (RFC 9110 §8.4.1: `gzip` and `x-gzip`, `deflate`, `br`, `zstd`, RFC 9842's `dcb` and `dcz`, and lists of them, undone from the last to the first), and say for each profile what it makes of a body that is not what its coding says. Each point MUST be a named rule: a check value that is wrong; a body that ends early, within its data or within its trailer; bytes after the end; a second member or frame; an empty body; `deflate` without zlib's wrapper; a body that is not in the format at all; reserved bits; a dictionary that is asked for; the largest window; a coding that is unknown, or written in other cases; and whether an error fails the response, keeps what was decoded, or gives the body as it came. The rules `standard` are RFC 9110's and RFC 9659's. How far the browsers are from them, and from each other, is known from runs of all three: none checks gzip's CRC32 or ISIZE, a body that ends early is taken for a whole one, `deflate` without its wrapper is accepted, and WebKit's Linux build gives a damaged body as it came where the others fail.
- **FR17 — What the engines' encoders write.** For each profile whose `CompressionStream` is known, its encoder MUST be a function that gives the engine's bytes, and the sizes of the pieces in which they come out; each such encoder MUST carry FR4's theorem that decoding its output gives its input. What a profile pins is: the encoder and its version, the level, the window, the memory level, the strategy, whether the bytes depend on the pieces of the input, the gzip header's MTIME, XFL and OS, and the size of the output buffer. For a profile whose encoder is not known, the bytes are FR3's choice.
- **FR18 — Checksums.** Adler-32, CRC-32 and XXH64 with seed 0 MUST be their texts' definitions, each with a theorem that the checksum of two byte strings one after the other is the checksum of the second updated from that of the first. CRC-32 and Adler-32 are also what PNG, WOFF and others check, and MUST be used from here (spec 002 FR6).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `suite compression/vectors`; `hello_in_every_kind_of_block`, `hello_in_two_blocks`, `codes_of_the_standard`, `fixed_codes_of_the_standard` (the examples of RFC 7692 and RFC 1951); `zlib_streams`, `zlib_dictionary`, `gzip_members`, `gzip_files` | conformance, unit |
| FR2 | `decompression_bombs_stop_at_a_limit`; `theorem Compression.Format.decode_allows`, `theorem Compression.Format.decode_cut`, `theorem Compression.Brotli.brotli_unlimited`; `windows_above_the_limit_are_refused` | unit, proof |
| FR3 | `TODO encoded_streams_decode_to_their_input` | proof |
| FR4 | `theorem Compression.Deflate.inflate_consumes_its_stream`, `theorem Compression.Zlib.zlib_consumes_its_stream`, `theorem Compression.Gzip.gzip_consumes_its_stream`, `theorem Compression.Brotli.brotli_consumes_its_stream`; `theorem Compression.Format.decode_same`, `theorem Compression.Format.decode_needsInput`, `theorem Compression.Format.decode_more`; `TODO theorem Compression.Deflate.stored_blocks_decode_to_their_contents` | proof |
| FR5 | `suite compression/encoders`, `suite compression/corpora` (zlib's and Brotli's encoders); `xtask differential compression/node` (DEFLATE, zlib, gzip and Brotli, with random settings together); `TODO suite compression/encoders` with Zstandard's, `TODO xtask differential compression/chromium` | conformance, differential |
| FR6 | `TODO every_decoder_has_the_one_interface` | unit |
| FR7 | `every_error_has_a_name`, `every_error_of_brotli_has_a_stream`; `TODO every_error_of_zstandard_has_a_frame` | unit |
| FR8 | `every_error_has_a_name`, `a_copy_may_overlap_itself`; `suite compression/vectors` (zlib's), `suite compression/encoders` | unit, conformance |
| FR9 | `zlib_dictionary`, `hello_again`, `copies_from_a_dictionary`, `large_windows_have_their_distances`; `TODO dictionaries_of_zstandard`; `TODO dcb_and_dcz_bodies` | unit |
| FR10 | `suite compression/vectors` (Brotli's), `suite compression/words` (every word with every transformation); `words_of_the_dictionary`, `metadata_is_skipped`; `tables_are_held_to_the_text` (the check values of the generated tables) | conformance, unit |
| FR11 | `TODO suite compression/vectors`; `TODO default_tables_are_those_of_the_standard` | conformance, unit |
| FR12 | `hello_again`; `TODO messages_take_over_the_window`; `theorem Compression.Format.decode_more` | unit, proof |
| FR13 | `distance_codes_by_rules`; `xtask differential compression/node`; `TODO rules_match_their_decoders` (each line of the README, on the pinned decoders) | differential |
| FR14 | `TODO comparisons_name_their_decoders` | unit |
| FR15 | `suite compression/vectors` (zlib's and Brotli's), `suite compression/corpora`; `TODO suite compression/vectors` with Wuffs' and Zstandard's | conformance |
| FR16 | `TODO bodies_that_are_not_their_coding` (each rule, against each browser) | differential |
| FR17 | `TODO chromium_writes_these_bytes` | differential |
| FR18 | `checksums`; `TODO theorem Compression.Crc32.update_append` | unit, proof |

## Decision log

### DEC-1 — Decoding exact, encoding as a set

vjeux, Dec 28 2026: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The formats define their decoders bit for bit and leave their encoders free, so the first are exact and the second are sets. Coordinator's decision, Dec 28 2026.

### DEC-2 — Exact also where a stream is malformed

The texts say which streams are valid and little about the others, but programs see what a decoder does with them: the error arrives after a piece of the input, with output before it, and images and pages show that output. So an error's name and the bytes it takes to see it are part of the result, and are the reference decoder's, which is what browsers run.

### DEC-3 — The user decides what an error means

The same broken stream is a failed `DecompressionStream`, a body that HTTP cuts short without a word, and an image with a gray lower half. The library therefore gives the output, the used bytes and the ending, and never hides one of them; HTTP's rules, which every browser has in common with none of the formats, are here as rules by profile (FR16), and an image's are its format's (spec 066).

### DEC-4 — One definition, compiled and proved

Decoders are written once, as the reading of one element and a loop that carries elements out. Compiled, that decodes some 30 MB each second, enough for pages, fonts and images, so there is no second, faster implementation that would have to be proved equal to it.
