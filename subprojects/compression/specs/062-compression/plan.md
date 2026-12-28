# Plan: compression formats

Lane: compression. Order of work; each task names the requirements it serves and the tests that show it. Fonts wait for Brotli (WOFF2) and images for zlib and LZW (PNG, GIF), so each decoder lands as soon as it is right, and proofs about encoders come after.

1. **What every format shares** (FR2, FR4): reading bits, prefix codes, the elements that add to an output, and one loop that runs a decoder and holds it to its limits. Everything the formats have in common is proved here once, for every format whose readers keep to two laws: the bytes that are used decide the result whatever follows them, fewer are no stream, an error stays, a run that needed more input goes on where it stopped, and a limit stops a stream that says or asks for more and no other one. Shown by `theorem Compression.Format.faithful`, `theorem Compression.Format.obeys_asked`, `theorem Compression.Format.decode_more`, `theorem Compression.Format.hasSteps`, `decompression_bombs_stop_at_a_limit`, and by the decoders of `Compression.WrongTest` that these statements refuse (spec 005 FR13).
2. **DEFLATE, zlib and gzip** (FR1, FR4). Shown by `theorem Compression.Deflate.inflate_is_faithful` and its siblings for zlib and gzip, the examples of RFC 7692 §7.2.3 run by the kernel, and task 3.
3. **Suites and the comparison** (FR5). `lean-web-compression`, a program that decodes what it is asked to; a crate that runs the published vectors through it (`suite compression/vectors`) and the streams of every encoder and level of the pinned Node (`suite compression/encoders`), and one command that writes streams, damages them, and compares every result, error and used byte with Node's decoders (`xtask differential compression/node`).
4. **LZW of GIF** (FR1, FR4, FR13), with the rules of each browser's decoder. Shown by Wuffs' test data, `theorem Compression.Lzw.lzw_is_faithful`, `theorem Compression.Lzw.no_series_is_endless`, and by the browsers, which show the values of an image whose rows are a pixel each. So far that is a run by hand, of random series of codes in GIFs of up to five images, without a difference: 19,346 different images in Firefox, of which 917 depend on the ones before; 11,514 in WebKit, besides 3,069 where what it gives depends on what its memory had; and 6,500 in Chromium, one to a GIF, because its `ImageDecoder` does not finish damaged GIFs with several. 1,558 of them have 3,000 codes and more, enough to fill the table. It becomes a comparison with those of the browsers' streams (FR5).
5. **Brotli** (FR1, FR4, FR5, FR9, FR10), with the LZ77 dictionary and the large windows of RFC 9841, which the reference decoder has too. The dictionary and the list of word transformations are generated from the pinned text of RFC 7932 (`xtask gen --check`), whose check values the generator compares. Shown by Brotli's own test data, every word with every transformation, the comparison, and `theorem Compression.Brotli.brotli_is_faithful`.
6. **Zstandard** (FR1, FR4, FR5), with its dictionaries, skippable frames and XXH64. Shown by Zstandard's golden files and the comparison, the decoding tables of RFC 8878's appendix A, and `theorem Compression.Zstd.zstd_consumes_its_stream`.
7. **What an encoder may write** (FR3, FR4). The valid streams of a format as a relation between a sequence of elements and its bits, for which decoding gives back the elements: `theorem Compression.Deflate.stored_blocks_decode_to_their_contents`, one for each format that stores, and `encoded_streams_decode_to_their_input`. An environment then takes any member of the set.
8. **Pinned encoders** (FR3, FR4): the DEFLATE encoder of the engines' `CompressionStream`, level by level, with the theorem that decoding its output gives its input. Shown by comparing its bytes with the engines'.

## Decisions

- **One definition, which is run and proved about.** It decodes some 30 MB of output a second when compiled, so there is no faster twin to prove equal to it. A symbol is read by walking the tree of its code, as RFC 1951 §3.2.1 says.
- **A decoder is the reading of one element.** What an element adds to the output (a byte, a copy, a word) is data, and one loop carries it out. So streaming needs nothing of its own: the state, the output and the position are what a run gives when it needs more input, and the theorem says that going on from there is the same as starting again with all of the input. This is what `DecompressionStream` and WebSocket's compression will use.
- **Every result has its output.** What was decoded before an error, the end of the input or a limit is part of the result, because images show it. With a limit of _n_ bytes, the output is exactly the first _n_ bytes of what the stream says.
- **Errors have names, and come when the reference decoder's do.** Where a text says only that a stream is invalid, which error it is and how much input it takes to see it follow the reference decoder (zlib, Brotli, Zstandard), so that a comparison is about every stream and not only about the valid ones.
- **Where a text is silent, or the decoders do something else, it is written down.** Each case is listed in the README with what the text says and what the decoders do. A case in which all of them leave the text is a difference for DIFFERENCES.md, with runs of the browsers, through the coordinator. For DEFLATE these are known so far: more than 30 distance codes in a header (§3.2.7 allows 32, zlib refuses them), and a code that does not use every sequence of bits (§3.2.7 allows it for a single distance code, zlib also for a single literal code, and refuses all others).
- **The reference decoders are the ones inside the pinned Node.** Its zlib, Brotli and Zstandard are at their newest releases, so a comparison needs no C compiler and no new input.
- **Byte strings are `ByteArray`,** as in the host's effects and in `Crypto`.

## What this needs from others

- tooling: suites of a sub-project in `cargo xtask conformance`, a comparison in `cargo xtask differential`, and a generator from a sub-project's crate (spec 060 FR3); the library `Protocol` for the runner.

## Not yet

- Brotli's custom static dictionaries (RFC 9841 §3.1, §5) and framing format (§8), and the content codings `dcb` and `dcz` (RFC 9842).
- Zstandard's frames of versions before 0.8, which RFC 8878 leaves out.
- Encoders beyond the pinned one of task 8.
