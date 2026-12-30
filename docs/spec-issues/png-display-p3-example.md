# The stored green of Display P3 in an example of PNG

**Clause**: PNG 3, June 24 2025, §11.3.2.7 mDCV, example 9.

**What the text says.** The example has the primaries of Display P3. The row of the green one has the actual values “(0.265, 0.69)”, the stored decimal values `13520, 34500` and the hexadecimal bytes `34 D0, 86 C4`.

**The problem.** A stored value is the actual one “divided by the divisor value”, which is “the unitless divisor of 0.00002”. 0.265 divided by it is 13,250, whose bytes are 33 C2. The example has two digits of it in the other order, 13,520, and the bytes of that number, which are for 0.2704.

**What the transcription does.** An example defines nothing, and the division by the divisor is the rule. Nothing is corrected. `Images.PngTablesTest.two_rows_are_printed_otherwise` has what is printed in this row, and what is calculated.

**What the decoders do.** None was looked at: the row is one of an example, and no datastream is read in another way.

**A report would say.** §11.3.2.7 mDCV, example 9, second row: `{ 13520, 34500 }` and `{ 34 D0, 86 C4 }` should be `{ 13250, 34500 }` and `{ 33 C2, 86 C4 }`, because 0.265 / 0.00002 is 13,250. It is in the same section as example 6, which the errata correct.

**Known elsewhere.** The [editors' draft](https://w3c.github.io/png/) of the next edition has the row right on Dec 30 2026, with 13250 and `33 C2`. The third edition's [errata](https://www.w3.org/2025/06/REC-PNG-20250624-errata) correct example 6 and not this one. Not reported, as far as a search of the web by keyword shows. We report nothing ourselves (spec 002 FR8).
