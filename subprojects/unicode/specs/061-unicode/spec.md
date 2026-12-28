**ID**: `061-unicode` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: unicode · **Builds on**: spec 012, spec 060

# Unicode and text algorithms

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The Unicode Standard as data and algorithms: the Character Database, normalization, bidirectional text, line breaking, segmentation, scripts, widths and emoji, and the collation algorithm with CLDR's data. JavaScript (case mapping, `normalize`, property escapes, `localeCompare`), Intl (spec 017), fonts and shaping (spec 064) and layout (spec 022) all use these one definitions, and Unicode's own conformance files check them. A standalone sub-project (spec 060).

## Terms

- **UCD**: the Unicode Character Database, at the pinned Unicode version (spec 003 FR7).
- **CLDR**: the Unicode Common Locale Data Repository, at the versions the profiles pin (spec 017 FR2).
- **Conformance files**: the test files Unicode publishes with each version: `NormalizationTest.txt`, `BidiTest.txt`, `BidiCharacterTest.txt`, `LineBreakTest.txt`, `GraphemeBreakTest.txt`, `WordBreakTest.txt`, `SentenceBreakTest.txt`, the `CollationTest` files and `emoji-test.txt`.

## Requirements

- **FR1 — The Character Database as data.** The properties the stack uses (general category, scripts and script extensions, case mapping and folding with SpecialCasing, decomposition and composition, bidi classes and mirroring, line break, East Asian width, vertical orientation, the grapheme, word and sentence break properties, the emoji properties, Indic syllabic and positional categories, joining types) MUST be generated from the UCD's own files by `cargo xtask gen` (spec 003 FR8). The tables `EcmaEngine` holds today MUST move here (DEC-1).
- **FR2 — Normalization.** NFC, NFD, NFKC and NFKD (UAX #15) MUST be computed by the standard's algorithm and pass `NormalizationTest.txt`; a theorem SHOULD state that each normalization form is idempotent.
- **FR3 — Bidirectional text.** The Unicode Bidirectional Algorithm (UAX #9), with its paragraph, explicit, weak, neutral and implicit rules, mirroring and reordering, MUST pass `BidiTest.txt` and `BidiCharacterTest.txt`.
- **FR4 — Breaks and segments.** Line breaking (UAX #14), with CSS Text's tailorings as parameters (spec 022 FR5), and grapheme cluster, word and sentence segmentation (UAX #29) MUST pass their conformance files. Scripts (UAX #24), East Asian width (UAX #11), vertical orientation (UAX #50) and emoji sequences (UTS #51) MUST be read from the data.
- **FR5 — Collation.** The Unicode Collation Algorithm (UTS #10) with the DUCET, CLDR's root collation and its tailorings MUST pass the `CollationTest` files, with the locale data of the CLDR version a profile pins (spec 017 FR2).
- **FR6 — One definition for every user.** *(review)* `Ecma`'s case mapping, normalization and property escapes, `Intl`, `Fonts` and the layout of `Web` MUST use these definitions, never copies of the tables.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` (the tables generated from the pinned files) | integration |
| FR2 | `TODO suite unicode/normalization`; `TODO theorem Unicode.normalize_idempotent` | conformance, proof |
| FR3 | `TODO suite unicode/bidi` (both files) | conformance |
| FR4 | `TODO suite unicode/breaks` (the four files of line, grapheme, word and sentence breaks) | conformance |
| FR5 | `TODO suite unicode/collation` | conformance |
| FR6 | `review: no table of the UCD outside subprojects/unicode/` | review |

## Decision log

### DEC-1 — One Unicode for the whole stack

vjeux, Dec 28 2026: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The machine generated the UCD's tables in `EcmaEngine` for ECMA-262 (spec 012 FR6); they move here so that fonts, layout and Intl use the same ones. Coordinator's decision, Dec 28 2026.
