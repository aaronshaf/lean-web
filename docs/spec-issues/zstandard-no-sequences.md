# A number of sequences that is 0 in two bytes

**Clause**: RFC 8878, February 2021, §3.1.1.3.2.1.

**What the text says.** The number of sequences of a block has one, two or three bytes, by the first one:

> if (byte0 == 0): there are no sequences. The sequence section stops here. Decompressed content is defined entirely as Literals_Section content. The FSE tables used in Repeat_Mode are not updated.
>
> if (byte0 < 128): Number_of_Sequences = byte0. Uses 1 byte.
>
> if (byte0 < 255): Number_of_Sequences = ((byte0 - 128) << 8) + byte1. Uses 2 bytes.

**The problem.** The bytes `80 00` are the number 0 as well, and only the first case says what a block without sequences has. After these two bytes, does the section go on with Symbol_Compression_Modes, and maybe with tables? And are the tables that Repeat_Mode uses others afterwards?

**A frame.** `28b5 2ffd 0000 4400 0008 6101 5401 0200 0424 0000 0862 8000 2d00 0008 6301 fc05` has three blocks. The first one has a sequence with a table of one symbol for each of the three kinds of codes, the second one the number 0 in two bytes and nothing after it, and the third one a sequence that uses the tables again.

**What the transcription does.** A block has no sequences when the number is 0, in one byte or in two: the section ends there, and the tables stay. The generator reads §3.1.1.3.2.1 with erratum 9267 (`corrections.txt` of RFC 8878).

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 give `aaaabcbcb`, on Dec 29 2026: the last three letters are by the tables of the first block. WebKit 2413 decodes no `zstd` and gives such a body as it came. Zstandard's own documentation has it among the errors of its decoder up to version 1.5.5, which expected tables there, and says that its encoder never writes the number like this (`doc/decompressor_errata.md`). The suite `compression/vectors` holds Node and the library to that (`errata/9267`).

**Known elsewhere.** Erratum 9267 of the RFC Editor is about this place, and is held for an update of the document, of Nov 5 2026. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
