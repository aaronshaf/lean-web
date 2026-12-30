# The windows that a frame of Zstandard can say

**Clause**: RFC 9842, September 2025, §5, beside RFC 8878, February 2021, §3.1.1.1.2.

**What the text says.** §5 has, about the window of a body with the content coding `dcz`:

> The window size used will be encoded in the content (currently, this can be expressed in powers of two only) and it MUST be lower than this limit.

RFC 8878 §3.1.1.1.2 has how a frame says its window: a byte with an exponent of five bits and a mantissa of three, for a power of two from 1 KB on and as many eighths of it more. A frame with a single segment doesn't have that byte, and its window is as large as its content, whatever that is.

**The problem.** What RFC 9842 has in brackets is not so. Between two powers of two a frame can say seven other sizes, and one with a single segment any size. It matters for the rule that the sentence has: the limit is 8 MB at least, so whoever believes the brackets goes down to 4 MB, and 7.5 MB is allowed.

**A stream.** `28b5 2ffd 0067 1100 0068 69` is a frame that says 7.5 MB: its Exponent is 12 and its Mantissa 7. It gives `hi`.

**What the transcription does.** The words in brackets change nothing: `Compression.Zstd.windowSize` is that of RFC 8878, and `Compression.DictionaryCoding.SendsDcz` asks for a window that is lower than the limit, whatever it is. `Compression.AllowedTest.windows_that_a_server_may_say` has 7.5 MB and 8 MB. What a client does with a window of just the limit is an [open point](../open-points.md#compressed-formats).

**What the decoders do.** Node 26.15.1 (Zstandard 1.6.0) gives `hi`, also when it is told a limit of 8 MB, on Dec 30 2026.

**Known elsewhere.** The RFC Editor's errata have none about RFC 9842, as of Feb 12 2026. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
