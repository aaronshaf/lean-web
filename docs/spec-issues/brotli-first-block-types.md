# The block type before the first one in Brotli

**Clause**: RFC 7932, July 2016, §10, beside §6.

**What the text says.** Two sections say which block types there were before the first one. §6 has:

> The previous and current block types are initialized to 1 and 0, respectively, at the end of the meta-block header.

§10 has, for each category with two block types and more:

> initialize second-to-last and last block types to 0 and 1

**The problem.** The current block type is 0 in both. The one before it is 1 by §6 and 0 by §10. The block type symbol 0 of the first switch asks for it: “A block type symbol 0 means that the new block type is the same as the type of the previous block from the same block category, i.e., the block type that preceded the current type” (§6).

**A stream.** `4201 4004 0100 4084 8528 8148 0000`: one meta-block of 11 bytes with two types of blocks of commands. The first block has one command, and the switch after it has the symbol 0. A command of the type 1 has one letter and copies two, so that the meta-block ends with it. One of the type 0 has four letters, which is one more than the meta-block has left.

**What the transcription does.** §6 is followed: the generator reads §10 with the numbers in the other order (`corrections.txt` of RFC 7932). `Compression.Brotli.Test.block_types_go_back_and_around` has the stream.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.2.1) and a response with the content coding `br` in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 all give eleven letters `a`, on Dec 29 2026. By §10 the stream is malformed. The case `rfc7932/first-block-types` holds them to that.

**Known elsewhere.** The RFC Editor's errata of RFC 7932, as of Feb 12 2026, have none about the first block types. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
