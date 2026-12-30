# Plan: image formats

Lane: images. The order of work is that of the texts, each taken whole (spec 002 FR18): first everything that it says formally, by a reader for all of it at once, then its sentences in the order of its sections, then what browsers do beside it. Suites and browsers measure at the end of a format, and choose nothing. `cargo xtask coverage Images` has the counts at any time; those here are of Dec 30 2026.

**Where it is.** PNG 3 has a reader for its whole page (`images-texts`): 1,087 tables, pieces of code and paragraphs, of which 178 are left out, most of them because the text calls them notes, examples or informative. All of its 56 tables are read, 53 of them into Lean, and so are the bytes of the 25 types of chunks, the function `PaethPredictor` and the formulas of the filters: 142 units. Open are 215 paragraphs that ask for something, 33 pieces of code and formulas, 3 definitions in words, and 516 paragraphs that nobody has looked at.

1. **PNG** (FR1, FR17, FR18), PNG 3 by its sections. Its tables: done. Next its code and drawings: the passes of Adam7 (§8.1, §13.10), the formulas for depths, gamma and alpha (§12.4, §13.12, §13.13, §13.16), CRC (§5.5, annex D), which `Compression` has. Then the sentences in this order: the datastream (§5), filters and scanlines (§7, §9), compression (§10), interlacing (§8), chunks (§11), animation (§4.9, §11.3.6), color (§4.3, §11.3.2, §12, annex C), errors (§13.1, §13.2), viewers (§13). Shown by the examples of the text, `theorem Images.png_round_trip`, and, once all of it is there, by `suite images/pngsuite` and WPT's `png` and `apng`.
2. **JPEG** (FR3): T.81 with T.871 and T.872, which may only be cited by their numbers. Its marker segments and Huffman tables are tables; its procedures are flow charts, and each becomes a definition from its figure. All processes, sequential, progressive, lossless and hierarchical, with both entropy coders. The inverse transform is exact by the text; libjpeg-turbo's is the profile's.
3. **WebP** (FR4): RFC 9649, an RFC like those of `Compression`. VP8's key frames are media's (DEC-7).
4. **GIF** (FR2): GIF89a, cited by its numbers. Its blocks are lists of fields with bits in bytes, and `Compression` has its LZW.
5. **BMP, ICO and CUR** (FR6), from the structures in Microsoft's documentation.
6. **AVIF and HEIF** (FR5): their boxes and properties through media's reader of the syntax description language, the items and how they are put together from the sentences; AV1's frames are media's.
7. **Metadata and color** (FR7, FR13): Exif, XMP, where each format has them, gain maps.
8. **JPEG XL** (FR16), from ISO/IEC 18181, in a library of its own (DEC-6).
9. **Browsers** (FR8 to FR12, FR14, FR15), format by format as they are complete: what each does beside its text, from its source and from runs, in the project's one list of departures; the decoders that Blink has of its own; partial data, limits, animation in time, and the files that a canvas writes. Shown by the suites of FR10 and `xtask differential chromium --images`.

## Decisions

- **A page is read from its HTML, and not from the text that a browser shows of it.** Which paragraph is a note, a title, a definition or a cell is what the elements say. The reader knows every element that the page has, and refuses others; it prints the page back byte for byte, and every letter of it is in a paragraph or is listed as standing apart.
- **From there on a page is read like an RFC.** Sections, corrections, quotations, and the check that every change of a word is noticed are those of `rfc-text`, which `Compression` began.
- **Tables are printed back in the reader's own notation,** with `||` for a cell over two columns and `^^` for one that goes on in the next row.
- **Names in Lean are the text's:** chunks by their four letters, fields by the words of the table.
- **A sentence counts as done where it is read or quoted by what does it.** A quotation in a comment beside a definition that does less than the sentence says is wrong, and the reader of a hand-off looks for that.

## What this needs from others

- raster-images: the types for pixels, a space with a white point, three primaries and a gamma (spec 065 FR5, FR11).
- media: the reader of the syntax description language, AV1, VP8's key frames.
- tooling: a way for texts that each buyer has a copy of their own of (DEC-6).

## Not yet

- The lattice diagrams of PNG 3 §5.6 and its other figures are pictures, and only their titles are read. Table 7 has the rules of the order of chunks.
