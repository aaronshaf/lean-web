# The order of the colors in a suggested palette of PNG

**Clause**: PNG 3, June 24 2025, §11.3.4.4 sPLT, beside table 25.

**What the text says.** The table of the chunk has a line for each number of an entry, in this order: Red, Green, Blue, Alpha, Frequency. A sentence below it has:

> Each palette entry is six bytes or ten bytes containing five unsigned integers (red, blue, green, alpha, and frequency).

**The problem.** The sentence has blue before green, and the table has green before blue. The section calls the table's lines what the chunk contains, in their order, and everywhere else in the text the samples of a color are red, green and blue.

**A chunk.** `6100 0801 0203 0400 05` is a palette with the name `a`, a sample depth of 8 and one entry. By the table its green is 2 and its blue 3. By the sentence it is the other way round.

**What the transcription does.** The table says what the chunk contains, so the table is read, and nothing is corrected. The generator holds the sentence to what it prints, so that an edition with another one is noticed. `Images.PngTablesTest.texts_and_entries_are_whole` reads such entries.

**What the decoders do.** libpng 1.6.40, run on the chunk above on Dec 30 2026, gives red 1, green 2, blue 3, alpha 4 and frequency 5. No other decoder was looked at: a suggested palette is for a viewer that can show few colors, and the pixels of an image do not change with it.

**A report would say.** §11.3.4.4 sPLT, the first paragraph below table 25: `(red, blue, green, alpha, and frequency)` should be `(red, green, blue, alpha, and frequency)`. The table has the samples in that order, and libpng reads them so.

**Known elsewhere.** The third edition's [errata](https://www.w3.org/2025/06/REC-PNG-20250624-errata), as of Dec 30 2026, have nothing about it, and the editors' draft of the fourth edition of Dec 29 2026 has the same sentence. Not reported, as far as a search of the web by keyword shows. We report nothing ourselves (spec 002 FR8).
