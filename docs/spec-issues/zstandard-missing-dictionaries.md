# A frame that names a dictionary which the decoder does not have

**Clause**: RFC 8878, February 2021, §3.1.1.1.3.

**What the text says.** A frame can name its dictionary by a number. Those up to 32,767 and those from 2³¹ on are reserved for registered ones, and then:

> Any payload presented for decompression that references an unregistered reserved dictionary ID results in an error.

**The problem.** There is no registry: “this document has made no immediate request of IANA to create such a registry” (§7.4). So no decoder can tell whether a number is registered. And nothing says what a decoder does with a number that is not reserved, for a dictionary that it does not have. It cannot decode such a frame either.

**A frame.** `28b5 2ffd 0200 409c 1100 0068 69` names the dictionary 40,000, which is in neither range.

**What the transcription does.** The dictionary has to be there, whatever its number is: the generator reads the sentence with erratum 9223 (`corrections.txt` of RFC 8878). A frame that names another dictionary than the one that is given, or one when none is given, is an error, `dictionary`. `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame` and `Compression.Zstd.Test.dictionaries_of_zstandard` have both.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 refuse the frame, on Dec 29 2026: the reference decoder calls it `dictionary_wrong`, and the browsers' streams end with a *TypeError*. A frame that names the dictionary 1 and gets one with the number 1 is decoded by the reference decoder, though the number is reserved. WebKit 2413 decodes no `zstd` and gives such a body as it came. The suite `compression/vectors` holds Node to that (`errata/9223`).

**Known elsewhere.** Erratum 9223 of the RFC Editor is about this place, and is held for an update of the document, of Oct 15 2026. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
