# A block of DEFLATE without distances

**Clause**: RFC 1951, May 1996, §3.2.7, beside §3.2.2.

**What the text says.** §3.2.7 has two sentences about blocks with few distances:

> If only one distance code is used, it is encoded using one bit, not zero bits; in this case there is a single code length of one, with one unused code. One distance code of zero bits means that there are no distance codes used at all (the data is all literals).

§3.2.2 says of the codes for given lengths: “Codes that are never used (which have a bit length of zero) must not be assigned a value.”

**The problem.** There is no code of zero bits: a length of zero says that the symbol has no code. So the second sentence describes a block that no header can write.

**A stream.** `05c0 0109 0000 0000 90ad fe9f 1004`, a block with dynamic codes whose HDIST is 0: the only distance code has the length 0. Its data are the letter `a` four times.

**What the transcription does.** The generator reads §3.2.7 with erratum 8429 (`corrections.txt` of RFC 1951): the sentence is about a code length of zero. A block whose distance codes all have the length 0 has no distances, and one that uses a distance all the same is malformed, `distanceCode`. `Compression.Deflate.Test.errata_of_deflate` has the stream.

**What the decoders do.** Node 26.15.1 (zlib 1.4) and `DecompressionStream` of Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 all give `aaaa`, on Dec 29 2026. The suite `compression/vectors` holds Node to that (`errata/8429`).

**Known elsewhere.** Erratum 8429 of the RFC Editor is about this place, and is reported, of May 25 2025. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
