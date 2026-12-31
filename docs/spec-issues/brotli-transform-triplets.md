# The three bytes of a transformation in a shared dictionary of Brotli

**Clause**: RFC 9841, September 2025, §5.

**What the text says.** For each transformation of a list, §5 has three bytes, in this order:

> Index of prefix in prefix/suffix data; must be less than NUM_PREFIX_SUFFIX.

> Index of suffix in prefix/suffix data; must be less than NUM_PREFIX_SUFFIX.

> Operation index; must be an index in the table of operations listed in Section 3.1.1.

**The problem.** The two programs that are known to read such dictionaries have the operation in the middle and the suffix last. So a dictionary that follows the text is another one for them, or none.

**A stream.** The dictionary `9100 0000 0103 0001 3c00 0101 0a00 0100 0000` has the built-in words and one transformation, whose three bytes are `01 0a 00`. With the operation in the middle it has no prefix, makes the first letter a capital (FermentFirst, 10) and puts `<` behind the word, and the stream `8200 0000 0440 0812 10` gives `Time<`. By the text its suffix would be the string with the number 10, and there are two of them. With `01 00 0a`, as the text has it, both programs refuse the dictionary.

**What the transcription does.** The operation stands in the middle: the generator reads §5 with the two paragraphs in the other order (`corrections.txt` of RFC 9841). `Compression.Brotli.ContainerTest.triplets_of_a_transformation` has the dictionary.

**What the decoders do.** Brotli's reference implementation 1.2.1, built with `BROTLI_EXPERIMENTAL`, and mbrotli 0.5.23 both take the dictionary with `01 0a 00` and decode the stream to `Time<`, and both refuse the one with `01 00 0a`, on Dec 31 2026. mbrotli writes the first of them, byte for byte, for this transformation; Brotli's C only reads dictionaries. The suite `compression/shared` asks both programs each time (`triplets/in-the-order-of-the-programs`, `triplets/in-the-order-of-the-text`). Node and the browsers take no such dictionary.

They are not two witnesses that know nothing of each other. mbrotli's encoder is a port of Brotli's C. Its decoder is written on its own by RFC 7932 and RFC 9841, with Brotli's C as a reference for the format and its tests held to what that one answers (its `NOTICE`).

**Known elsewhere.** The RFC Editor has no erratum about RFC 9841, as of Dec 31 2026. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
