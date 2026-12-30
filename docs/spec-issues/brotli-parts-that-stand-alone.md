# Parts of a Brotli stream that stand alone need codes without contexts

**Clause**: RFC 7932, July 2016, §11.3, beside §7.1.

**What the text says.** §11.3 makes two parts of a stream, `C0` and `C1`, that "can be decompressed independently from each other". For the second one a compressor needs two changes:

> First, backward distances in C1 must not refer to static dictionary words or uncompressed bytes in U0. […] Second, the ring buffer of last four distances must be replenished first with distances in C1 before using it to encode other distances in C1.

**The problem.** There is a third thing that reaches back. §7.1 has the context of a literal from "the last two bytes in the stream", so the first two literals of `C1` are read with a prefix code that the last bytes of `U0` choose, when the block type has more than one tree.

**A stream.** `0c00 0000 8050 faff ffff ffff ffff 1361 2116 8804 30` is `C1` alone, behind the byte with the window: a meta-block of one literal with two trees, which are for the context 0 and for all others. It gives `a`. Behind the byte `x`, `0000 1078 0000 0080 50fa ffff ffff ffff ff13 6121 1688 0430`, the same meta-block gives `b`, for the context of `x` is another one.

**What the transcription does.** `Compression.Brotli.StandsAlone` says what a part has to be like: whatever is before it, it gives the same bytes. `Compression.Brotli.parts_are_independent` is what §11.3 claims, for such parts, and `Compression.Brotli.ContainerTest.contexts_reach_back` has the two streams. §11.3 is no part of the format, so no decoder does anything else.

**Known elsewhere.** The RFC Editor's errata of RFC 7932, as of Feb 12 2026, have none about this section. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
