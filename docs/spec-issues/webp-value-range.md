# The first value of prefix code 23 in WebP's lossless format

**Clause**: RFC 9649, §3.6.2.2, table 4, row "3072..4096", against the code below the table.

**What the text says.** The table has the prefix codes, how many extra bits follow each, and the values that it is for: "3072..4096" for the code 23 with 10 extra bits. The code below it computes a value from a prefix code: `extra_bits = (prefix_code - 2) >> 1`, `offset = (2 + (prefix_code & 1)) << extra_bits`, and `offset + ReadBits(extra_bits) + 1`.

**The problem.** For the code 23 that is 3072 and a number from 1 to 1024, so 3073 to 4096. The code 22 has the values 2049 to 3072, so 3072 is one of them. The row has 1025 values, and 10 bits tell 1024 apart. All other rows that are printed agree with the code.

**What the transcription does.** The code defines the values, so the row is read as "3073..4096" (`Images.Webp.prefixValue`). `Images.Gen.Webp.valueRanges` has the table as it is printed, and `Images.WebpTest.values_are_those_of_table_4` holds the two together but for this one number.

**What decoders do.** libwebp 1.6.0 computes what the code of the text does.

**A report would say.** §3.6.2.2, table 4: "3072..4096" should be "3073..4096".

**Known elsewhere.** RFC 9649 had no erratum on Dec 30 2026. We report nothing ourselves (spec 002 FR8).
