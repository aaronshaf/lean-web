# Whether a decoder may ignore the checksum of a frame

**Clause**: RFC 8878, February 2021, §3, beside §3.1.1.

**What the text says.** §3 says of a decompressor that supports the parameters of a stream:

> It may also ignore informative fields, such as the checksum.

§3.1.1 says what the checksum is, “the result of the XXH64() hash function [XXHASH] digesting the original (decoded) data as input, and a seed of zero”, and nowhere what a decoder does when it is another one.

**The problem.** Two decoders that follow the text give two results for a frame whose checksum is wrong: the content, or an error.

**A frame.** `28b5 2ffd 0400 1100 0068 6900 0000 00` has the content `hi` and the checksum 0. Its checksum is `fa38 26ea`.

**What the transcription does.** A checksum is checked, and another one is an error, `checksum`, after all of the content: the generator reads §3 with erratum 9228 (`corrections.txt` of RFC 8878). `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame` has a frame for it.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 refuse the frame, on Dec 29 2026: the reference decoder calls it `checksum_wrong`, and the browsers' streams end with a *TypeError*. WebKit 2413 decodes no `zstd` and gives such a body as it came. The suite `compression/vectors` holds Node to that (`errata/9228`).

**Known elsewhere.** Erratum 9228 of the RFC Editor is about this place, and is held for an update of the document, of Oct 16 2026. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
