# How large the first offsets of a dictionary may be

**Clause**: RFC 8878, February 2021, §5.

**What the text says.** A dictionary begins with its number and its tables, and three offsets are the last of them. Then comes its content.

> Each repeat offset must have a value less than the dictionary size.

> The rest of the dictionary is its content. The content acts as a "past" in front of data to be compressed or decompressed, so it can be referenced in sequence commands.

**The problem.** “A dictionary has a size, defined either by a buffer limit or a file size”, so its size counts the tables too. An offset that is less than that can lead before the content, where there is nothing to copy. One that is as large as the content leads to its first byte. And an offset of 0 is less than the size of any dictionary, and leads nowhere.

**A dictionary.** `37a4 30ec 0100 0000 8010 f003 f003 f003 1000 0000 0400 0000 0400 0000 4142 4344 4546 4748 494a 4b4c 4d4e 4f50` has 44 bytes, of which 16 are content. Its first offset is 16.

**What the transcription does.** Each offset is from 1 to the size of the content, and anything else is an error, `dictionaryFormat`: the generator reads §5 with erratum 9266 (`corrections.txt` of RFC 8878). `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame` has a dictionary with one that is too large.

**What the decoders do.** The reference decoder is the only witness here: Zstandard 1.6.0 in Node 26.15.1 takes the offset 16, and refuses the dictionary with the offset 17, which is less than its size, and with 0, on Dec 29 2026. No browser reads such a dictionary. The coding `dcz` has only raw ones (RFC 9842 §5), Chromium takes this one as raw content too, and Firefox, which we ran without a window, asked for no dictionary at all. The suite `compression/vectors` holds Node and the library to all three (`errata/9266-16`, `errata/9266-17`, `errata/9266-0`).

**Known elsewhere.** Erratum 9266 of the RFC Editor is about this place, and is held for an update of the document, of Nov 5 2026. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
