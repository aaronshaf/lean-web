# Plan: PDF (spec 070)

Lane: pdf. Everything is in `subprojects/pdf/`. The text first, whole, by form (spec 002 FR18, spec 060 FR12); viewers and corpora last.

## The texts and their units

Counted from the texts on Dec 30 2026.

| Text | What it has |
|---|---|
| ISO 32000-2:2020 | 1,248 units: 459 tables, 306 of them with 1,712 entries of dictionaries; 757 clauses with text of their own and 15 pages of corrections, of which 607 ask for something, and 74 have figures; 17 remarks that put something in. 635 corrections are marked in the text |
| ISO/TS 32001 to 32005 | extensions: hashes, signatures, AES-GCM, integrity, structure types of both namespaces |
| T.4 clause 4 and T.6 | the same 195 code words for lengths of runs in both, 9 modes, 11 code words of the uncompressed mode, 1 flow chart |
| T.88 | 70 tables, 14 pictures of templates, 42 of structures and fields, 22 flow charts |
| T.800 (2019) | to be counted with step 8 |

## Steps, in the order of the units that each unlocks

1. **The tables of entries of ISO 32000-2** (FR3): 1,712 entries by one reader, `crates/pdf-tables`. **Done**, but for the sentences. The text is a tagged PDF, so its own marks say what is a table, a row and a cell, and its corrections are marks too. A cell of the third column has a form: required or not, since which version, default value, possible values. `phrases.txt` has what each form means, and `xtask gen --check` prints every cell back. All of the parentheses are terms, and so are 352 lists of values and 352 defaults. 3,962 sentences are none, or say more than their term, and count as open: 1,698 of them ask for something, and are read with the clauses that their tables are in.
2. **Its other tables** (FR3): 138 with a number, of some 60 forms, and 15 without one. **Done**, but for the sentences and for 14 small ones: 127 tables with 2,121 rows are lists of `Pdf.Gen`, by the lines of `rows.txt`, and 12 only show something. The 14 are pieces of a clause (the data of meshes, overprinting, which signatures know which hashes) and are read with it. Many facts stand in two tables, and `Pdf.DataTest` says that both agree: the operators in three places, the codes of PDFDocEncoding in two, the 712 relations of the structure from both sides. 1,590 sentences are open, 371 of which ask for something.
3. **Syntax and structure** (FR1, FR2, FR5 without the decoders below, FR8): clause 7, 139 sections. **Done**: objects, files with cross references, the filters but for pictures, encryption, the document with its trees, texts, dates and file specifications, extensions, and a writer of files. Each definition names the sentences that it does by their numbers, and `pdf-tables read open 7.5` lists those that nothing names. **To come**: functions (7.10, FR9), the hint tables of a linearized file (Annex F), and what waits for another text: revision 6 with passwords outside of ASCII (SASLprep, RFC 4013), AES-GCM (ISO/TS 32003) and the code against changes (ISO/TS 32004).
4. **Content streams** (FR12, FR13): clauses 8 to 11, 291 sections: the graphics state, every operator, color, patterns, images, text, fonts (FR10), halftones, transparency.
5. **Interactive features** (FR16): clause 12, 167 sections; then clauses 13 and 14, 235 sections.
6. **T.4 and T.6** (FR5): the code tables from the text, the modes, the decoder of a picture.
7. **T.88** (FR6): the fields of segments, the tables of Annexes B and E, then the procedures of clause 6 and Annexes A to E.
8. **T.800** (FR7), the edition of 2019 (DEC-5): the markers and boxes of Annexes A and I, then packets, the arithmetic coder and the passes of Annexes B to D, then the wavelets, colors and regions of Annexes E to H.
9. **What viewers do beside the text** (FR4, FR11, FR14, FR17 to FR19), and what measures (FR21): the ITU's conformance streams, the Arlington model against step 1, the corpora of PDFium and pdf.js.

Theorems (FR22) come with the step that has what they are about.

## What this needs from others

- **raster**: bounds of roots, angles and logarithms (`Raster.Real`), for functions.
- **images**: JPEG with four components and Adobe's marker. **fonts**: glyphs by their name and by their number, and the fonts that viewers draw as FreeType does. Type 1 fonts are ours, with an interpreter of their own: their charstrings differ from those of Type 2 in more than a few operators (FR10).

## Not yet

- JavaScript in documents and XFA stop by name (FR16).
- Files that public keys encrypt, and revision 5 of the standard security handler, which no standard describes, stop by name (FR8).
