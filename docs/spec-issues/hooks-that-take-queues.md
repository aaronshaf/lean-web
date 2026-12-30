# The hooks of the Encoding Standard take queues, and nobody who calls them has one

**Section**: Encoding Standard (Review Draft of December 2026), §3 and §6: UTF-8 decode, UTF-8 decode without BOM, UTF-8 decode without BOM or fail, UTF-8 encode, decode and encode.

**What the text says.** “To UTF-8 decode _ioQueue_ (an I/O queue of bytes) given _output_ (an I/O queue of scalar values) with default « »”, and its last step is “Return _output_.” §6 says that these algorithms “are intended for usage by other standards”.

**The problem.** The other standards give them something else and take something else. “Let _string_ be the result of running UTF-8 decode on _bytes_” (Infra §6) has a byte sequence and goes on with a string, “Let _bytes_ be the UTF-8 encoding of _input_” (URL §1.3) has a string and goes on with a byte sequence. No text says where the one becomes the other; §3 only says: “The Infra standard is expected to define some infrastructure around type conversions.” Read as written, a decoder reads its first item from something that is no queue.

**What the transcription does.** The hooks convert, in one place for all callers: what is no I/O queue becomes one (“convert … into an I/O queue”, §3), and what a hook gives back is the string of the scalar values, or the byte sequence of the bytes, that were pushed to its output (“convert _ioQueue_ into a list, string, or byte sequence”, §3). A caller that gives an output of its own still finds the items there. The encode and flush algorithm of a `TextEncoderStream` (§7.6, step 1.1) is such a caller inside of the standard: it gives « 0xEF, 0xBF, 0xBD » where “create a `Uint8Array` object” takes an I/O queue, and reading it never comes to an end; here the three bytes are followed by end-of-queue. The corrections are in `spec-data/encoding/2026-12/corrections.txt`, `hooks-that-take-queues`; [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**What browsers do.** `new URL("https://ü.example/é").href` and `new TextDecoder().decode(…)` work in all three; a page cannot see the queues.

**Known elsewhere.** The note in §3 names whatwg/infra issue 319. The upstream issues have not been searched beyond that; it comes before anything is reported (spec 002 FR8).
