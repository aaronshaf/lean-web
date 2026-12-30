# What a fragment of a URL means, in two texts

**Clause**: RFC 8118 §3, beside ISO 32000-2:2020, annex O.

**What the texts say.** Both describe what stands behind the `#` of a URL that leads to a PDF, and RFC 8118 says that ISO 32000-2 counts where they disagree.

- “A fragment identifier for PDF has one or more parameters, separated by the ampersand (&) or pound (#) character.” Annex O has only the ampersand (O.2).
- “Coordinate values (such as <left>, <right>, and <width>) are expressed in the default user space coordinate system of the document: 1/72 of an inch measured down and to the right from the upper
  left corner of the (current) page ([ISOPDF2] 8.3.2.3 "User Space").” In default user space (8.3.2.3) they are measured from the lower left corner and up. Annex O names that space too (O.2.2), and
  then says for `zoom`, `viewrect` and `highlight` that they count from the upper left corner (table O.2).
- “If the "ef" parameter is not at the end of the fragment identifier, then the rest of the fragment identifier (after the ampersand or hash delimiter) is applied to the embedded file”: the same
  as in annex O, but for the second separator.

Beside that, annex O (O.2) gives the ampersand that separates parameters the number of another character: 28h, which is the opening parenthesis. The ampersand is 26h.

**What the transcription does.** `Pdf.Fragment.read` follows ISO 32000-2, as RFC 8118 asks: parts are separated by `&` alone, and a `#` in one belongs to its value. The corner of `zoom`,
`viewrect` and `highlight` count from the upper left corner, as table O.2 says of each, and the numbers of `view` are those of a destination, in the space of the page.

**What viewers do.** Nobody has looked yet: that comes with the browsers' viewers (spec 070 FR18).

**A report would say.** RFC 8118 §3 should name only the ampersand, and say for which parameters coordinates are counted from the top. ISO 32000-2 should give the ampersand its own number in
O.2.

**Known elsewhere.** The RFC Editor's list of errata, as of Feb 12 2026, has none for RFC 8118.
