# How many symbols the description of a table has

**Clause**: RFC 8878, February 2021, §4.1.1, within that section.

**What the text says.** The description of an FSE table lists probabilities:

> An FSE distribution table describes the probabilities of all symbols from 0 to the last present one (included) on a normalized scale of (1 << Accuracy_Log).

And at the end of the section:

> The context in which the table is to be used specifies an expected number of symbols. That expected number of symbols never exceeds 256. If the number of symbols decoded is not equal to the expected, the header should be considered corrupt.

**The problem.** A description ends with the last symbol that is present, so it has as many symbols as that says. The number that its use expects is always the same: 36 codes for the lengths of literals, 32 for offsets and 53 for the lengths of matches. By the last sentence a description would be right only when the last of all codes is present.

Following that sentence alone would refuse nearly every compressed frame that exists. Of 182 frames that the reference encoder writes from the 26 texts and binaries of Brotli's and Zstandard's tests, at seven levels, 77 have a description of a table. All 450 descriptions in them have fewer symbols than expected.

**A frame.** `28b5 2ffd 0000 4d00 0008 6101 9410 3f00 0023`: the table for the lengths of literals has two symbols with the probability 16 each.

**What the transcription does.** Only more symbols than expected are an error, `distribution` (`corrections.txt` of RFC 8878). `Compression.Zstd.Test.symbols_of_weights_by_rules` has a table with one too many, and the suite `compression/vectors` has the largest numbers (`zstd/edges/36-codes-of-literals-lengths` and `37-codes-of-literals-lengths`, and so on).

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 give `aaaa` for the frame, on Dec 29 2026. WebKit 2413 decodes no `zstd` and gives such a body as it came. The case `rfc8878/fewer-symbols` holds them to that.

**Known elsewhere.** The RFC Editor's errata of RFC 8878, as of Feb 12 2026 and with the five pages of Dec 29 2026 that are pinned, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
