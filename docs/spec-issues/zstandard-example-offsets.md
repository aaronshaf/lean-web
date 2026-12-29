# An offset that repeats, in an example of Zstandard

**Clause**: RFC 8878, February 2021, §3.1.1.5, table 18.

**What the text says.** The table shows the three offsets that can be used again, after each of nine sequences. Its last three rows are:

| offset_value | literals_length | Repeated_Offset1 | Repeated_Offset2 | Repeated_Offset3 |
|---|---|---|---|---|
| 3 | 33 | 2222 | 1111 | 3333 |
| 1 | 0 | 2221 | 2222 | 1111 |
| 1 | 0 | 2222 | 2221 | 3333 |

The rules are in the sentences above it: “when the current sequence's literals_length is 0, repeated offsets are shifted by 1, so an offset_value of 1 means Repeated_Offset2”, and “the existing values are pushed back from the first Repeated_Offset through to the Repeated_Offset selected by the offset_value”.

**The problem.** Two cells are wrong by these rules. The sequence of the second row takes the first offset less one byte, 2,221, which is the offset value 3 and not 1 (erratum 6442, which is verified). And the sequence of the third row uses the second offset, so that the first two change their places and the third one stays: it is 1,111, and the table has 3,333.

**A frame.** `28b5 2ffd 0000 4000 0061 6263 6465 6667 6844 0000 0869 0154 0103 0008 3c00 0000 0154 0001 0003 3c00 0000 0154 0000 0001 4500 0008 6a01 5401 0100 03` has sequences like the last ones of the table: after the offset values 3 and 1 without literals, one that uses the third offset. That is 1 by the rules, and 4 if it had stayed as in the row.

**What the transcription does.** The generator reads the table with errata 6442 and 8085 (`corrections.txt` of RFC 8878), and `Compression.TextsTest.offsets_repeat_as_in_the_standard` runs the library's rules on every row of it. The library follows the sentences.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 give `abcdefghiefgieffgijjjj` for the frame, on Dec 29 2026, as the rules say. WebKit 2413 decodes no `zstd` and gives such a body as it came. The suite `compression/vectors` holds Node and the library to that (`errata/8085`, `errata/6442`).

**Known elsewhere.** Erratum 8085 of the RFC Editor is about this place, and is reported, of Aug 19 2024. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
