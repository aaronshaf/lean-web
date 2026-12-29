# Plan: PDF (spec 070)

Lane: pdf. Everything is in `subprojects/pdf/`. The text first, whole, by form (spec 002 FR18, spec 060 FR12); viewers and corpora last.

## The texts and their units

Counted from the texts on Dec 30 2026.

| Text | What it has |
|---|---|
| ISO 32000-2:2020 | 440 tables, 306 of them with 1,712 entries of dictionaries; 981 sections with 1,973 paragraphs that ask for something; 140 figures; 635 corrections marked in the text |
| ISO/TS 32001 to 32005 | extensions: hashes, signatures, AES-GCM, integrity, structure types of both namespaces |
| T.4 clause 4 and T.6 | the same 195 code words for lengths of runs in both, 9 modes, 11 code words of the uncompressed mode, 1 flow chart |
| T.88 | 70 tables, 14 pictures of templates, 42 of structures and fields, 22 flow charts |
| T.800 (2019) | to be counted with step 8 |

## Steps, in the order of the units that each unlocks

1. **The tables of entries of ISO 32000-2** (FR3): 1,712 entries by one reader. The text is a tagged PDF, so its own marks say what is a table, a row and a cell, and its corrections are marks too. A cell of the third column has a form: required or not, since which version, default value, possible values. Shown by `xtask gen --check`, which prints every cell back.
2. **Its other tables** (FR3): 134, of some 60 forms: operators, flags, enumerations, character sets, hint tables, structure types with their parents.
3. **Syntax and structure** (FR1, FR2, FR5 without the decoders below, FR8): clause 7, 139 sections: objects, files with cross references, filters, the 16 algorithms of encryption, trees, functions (FR9).
4. **Content streams** (FR12, FR13): clauses 8 to 11, 291 sections: the graphics state, every operator, color, patterns, images, text, fonts (FR10), halftones, transparency.
5. **Interactive features** (FR16): clause 12, 167 sections; then clauses 13 and 14, 235 sections.
6. **T.4 and T.6** (FR5): the code tables from the text, the modes, the decoder of a picture.
7. **T.88** (FR6): the fields of segments, the tables of Annexes B and E, then the procedures of clause 6 and Annexes A to E.
8. **T.800** (FR7), the edition of 2019 (DEC-5): the markers and boxes of Annexes A and I, then packets, the arithmetic coder and the passes of Annexes B to D, then the wavelets, colors and regions of Annexes E to H.
9. **What viewers do beside the text** (FR4, FR11, FR14, FR17 to FR19), and what measures (FR21): the ITU's conformance streams, the Arlington model against step 1, the corpora of PDFium and pdf.js.

Theorems (FR22) come with the step that has what they are about.

## What this needs from others

- **tooling**: a way to take a text of which everybody has a copy of their own.
- **crypto**: the reader of PDFs as texts, to which step 1 adds the structure and the corrections; RC4, which spec 063 leaves out until something reaches it.
- **compression-unicode**: LZW with PDF's order of bits and `EarlyChange`. **images**: JPEG with four components and Adobe's marker. **fonts**: glyphs by their name and by their number, and the fonts that viewers draw as FreeType does. Type 1 fonts are ours, with an interpreter of their own: their charstrings differ from those of Type 2 in more than a few operators (FR10).

## Not yet

- JavaScript in documents and XFA stop by name (FR16).
