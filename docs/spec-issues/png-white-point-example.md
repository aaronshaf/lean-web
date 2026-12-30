# The stored white point in an example of PNG

**Clause**: PNG 3, June 24 2025, §11.3.2.7 mDCV, example 6.

**What the text says.** The example has the white point (0.3127, 0.3290) of a mastering display. Its row says that these are stored as the decimal values `{ 15635, 16450 }` and as the hexadecimal bytes `3C 05, 40 42`.

**The problem.** 15,635 is 3D13 in hexadecimal, and 3C05 is 15,365: two digits of the decimal number changed their places. Example 10 has the same white point with the same decimal values, and the bytes “{ 3D 13, 40 42 }”.

**What the transcription does.** An example defines nothing: a number of two bytes has its more significant one first, and so the library writes it. Nothing is corrected. `Images.PngTablesTest.mastering_displays_are_stored_as_printed` divides each actual value of the examples by the table's divisor, 0.00002, and compares the bytes that the library writes with the printed ones; `two_rows_are_printed_otherwise` has what is printed in this row, and what is calculated.

**What the decoders do.** None was looked at: the bytes are those of an example, and no datastream is read in another way.

**A report would say.** Nothing new: §11.3.2.7 mDCV, example 6, `3C 05, 40 42` should be `3D 13, 40 42`, because 15,635 is 3D13 in hexadecimal. W3C's errata propose this.

**Known elsewhere.** The third edition's [errata](https://www.w3.org/2025/06/REC-PNG-20250624-errata) have the same change, of Sep 10 2025, with the state `Proposed` on Dec 30 2026. The [editors' draft](https://w3c.github.io/png/) of the next edition has the row right.
