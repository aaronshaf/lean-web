# The codes of two literals in an example of Zstandard

**Clause**: RFC 8878, February 2021, §4.2.2, table 26, beside §4.2.1.3, table 25.

**What the text says.** §4.2.2 encodes the literals 0, 1, 4 and 5 “using the above prefix code”. In table 26 the code of 4 is `0001` and that of 5 is `0000`, and the result is the two bytes `00010000 00001101`.

**The problem.** The codes above are those of table 25, which has them the other way round: `0000` for 4 and `0001` for 5. That is right, since “Within the same Weight, symbols keep natural sequential order” and codes “are distributed in sequential order” (§4.2.1.3). The stream of the example stands for 0, 1, 5 and 4.

**A frame.** `28b5 2ffd 0000 5500 0042 8001 8443 2010 010d 00` has the weights of the example and the corrected bytes, `01 0d`.

**What the transcription does.** The generator reads the table, the bytes and the drawing below them with erratum 8195 (`corrections.txt` of RFC 8878). `Compression.TextsTest.symbols_take_all_of_their_stream` reads the literals from the stream with the library's decoder. The rules are not touched.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 give the bytes 0, 1, 4 and 5 for the frame, on Dec 29 2026; for the one with the bytes of the text Node gives 0, 1, 5 and 4. WebKit 2413 decodes no `zstd` and gives such a body as it came. The suite `compression/vectors` holds Node and the library to that (`errata/8195`).

**Known elsewhere.** Erratum 8195 of the RFC Editor is about this place, and is reported, of Dec 2 2024. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
