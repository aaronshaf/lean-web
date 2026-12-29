# An offset that is as large as the window

**Clause**: RFC 8878, February 2021, §3.1.1.4, beside §3.1.1.3.

**What the text says.** §3.1.1.4 has, about how far back a sequence copies from:

> Note that all offsets leading to previously decoded data must be smaller than Window_Size defined in Frame_Header_Descriptor (Section 3.1.1.1.1).

§3.1.1.3 lists what a decoder needs for a block:

> Previous decoded data, up to a distance of Window_Size, or the beginning of the Frame, whichever is smaller.

**The problem.** By the first sentence an offset of exactly Window_Size is not allowed. By the second one a decoder has to keep the byte that it leads to, and no offset would ever need it.

**A frame.** `28b5 2ffd 0000 0220 0078 0220 0079 4d00 0008 6101 5401 0a00 0304` has a window of 1,024 bytes, 1,024 letters `x`, 1,024 letters `y`, and a block with the letter `a` and a copy of three bytes from 1,024 before.

The reference encoder uses such offsets. For 1,024 random bytes twice, with a window of 1,024 bytes, it writes 1,044 bytes, and for the same with one byte between them 2,052: it copies from 1,024 bytes back, and not from 1,025. With windows of 2,048 and 131,072 bytes it does the same.

**What the transcription does.** An offset can be as large as Window_Size, and a larger one that leads to decoded data is an error, `windowOffset` (`corrections.txt` of RFC 8878). `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame` has one of 1,024 bytes and one of 1,025.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 decode the frame, on Dec 29 2026, and the copy is `yyy`. WebKit 2413 decodes no `zstd` and gives such a body as it came. They take the one with 1,025 as well, which is another matter (the case `rfc8878/offset-beyond-the-window`). The suite `compression/vectors` holds Node to that (`zstd/edges/an-offset-of-the-window`).

**Known elsewhere.** The RFC Editor's errata of RFC 8878, as of Feb 12 2026 and with the five pages of Dec 29 2026 that are pinned, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
