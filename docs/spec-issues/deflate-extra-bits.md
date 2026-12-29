# The extra bits of a length in DEFLATE, and which of them comes first

**Clause**: RFC 1951, May 1996, §3.2.5, beside §3.1.1.

**What the text says.** §3.2.5 has, below the table of the codes for lengths:

> The extra bits should be interpreted as a machine integer stored with the most-significant bit first, e.g., bits 1110 represent the value 14.

§3.1.1 has, of everything in a block:

> Data elements other than Huffman codes are packed starting with the least-significant bit of the data element.

**The problem.** The two sentences give the extra bits two orders. By the first one the bits 1 and 0, as they come, are 2, and by the second one 1.

**A stream.** `4b4c 4ac6 8600`, a block with the fixed codes: the letters `abc`, a copy with the length code 269 from three bytes before, and the end. The code 269 stands for 19 and what its two extra bits say. They are 1 and then 0, so the copy has 20 bytes by §3.1.1, and 21 by §3.2.5.

**What the transcription does.** The generator reads §3.2.5 with erratum 7764 (`subprojects/compression/spec-data/rfc1951/1996-05/corrections.txt`): the first of the bits is the lowest. `Compression.Deflate.Test.errata_of_deflate` has the stream, and `Compression.TextsTest.extra_bits_are_numbers` the example of the sentence.

**What the decoders do.** Node 26.15.1 (zlib 1.4) and `DecompressionStream` of Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 all give 23 bytes, `abcabcabcabcabcabcabcab`, on Dec 29 2026. The suite `compression/vectors` holds Node to that (`errata/7764`).

**Known elsewhere.** Erratum 7764 of the RFC Editor is about this place, and is reported, of Jan 15 2024. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
