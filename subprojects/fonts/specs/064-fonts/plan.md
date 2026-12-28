# Plan: fonts, shaping and glyph rasterization

Lane: fonts. Order of work; each task names the requirements it serves and the test that shows it.

1. **Reading fonts** (FR1). Structures written as the standard's own tables (`Fonts.Record`), font files and collections, and the tables that metrics and outlines need: `head`, `maxp`, `hhea`, `hmtx`, `vhea`, `vmtx`, `VORG`, `OS/2`, `post`, `name`, `cmap`, `loca`. Shown by `record_layouts_are_the_standards` (every structure of the pinned OpenType specification is one of ours, row by row, or is listed with the reason why not) and by `font_tables_parse` on the font corpus.
2. **Outlines** (FR2). `glyf` with composite glyphs, and the Type 2 charstrings of `CFF ` and `CFF2` with subroutines, hints and `blend`. Shown by `outlines_match_freetype`.
3. **Exact coverage** (FR8). A glyph's outline as a path of `Raster` (spec 065), which owns coverage. Shown by `theorem Fonts.coverage_between_0_and_1` and `theorem Fonts.exact_coverage_is_area`, which are Raster's theorems about that path.
4. **TrueType instructions** (FR4). The interpreter with every instruction, `fpgm`, `prep`, the control value table, and the ways FreeType's versions 35 and 40 differ from the documents, as parameters. Shown by `hinted_outlines_match_freetype`, for each version and rendering mode, on fonts whose instructions were written by hand (Liberation, DejaVu) and by ttfautohint (Noto).
5. **Variations** (FR3). `fvar`, `avar`, `gvar` with inferred deltas, `cvar`, the item variation store with `HVAR`, `VVAR` and `MVAR`, `STAT`, and CFF2's `blend`. Shown by `variable_instances_match_freetype`, and by theorems that a scalar is between 0 and 1 and that the default instance is the font without variations.
6. **WOFF and WOFF2** (FR1), over `Compression`. Shown by `font_tables_parse` on the W3C's test files of both formats.
7. **Color** (FR5). `CPAL`, `COLR` of both versions as paints for `Raster`, `sbix`, `CBDT` and `CBLC`, `SVG `. Shown by `color_glyphs_match`.
8. **Shaping** (FR6), from the bottom up: characters to glyphs with variation sequences; `GDEF`, every lookup of `GSUB` and `GPOS`, and `BASE`; the default model with normalization, features, `kern` and marks without anchors; then the models of the scripts, each from its document: Arabic and the scripts that join like it, Hebrew, Hangul, Thai and Lao, the Indic scripts, Khmer, Myanmar, and the Universal Shaping Engine; `morx`, `kerx`, `trak` and `ankr` last. Shown by `suite harfbuzz/shaping`, whose three parts take these in turn: the Adobe OpenType tests for the lookups, Unicode's text rendering tests, and HarfBuzz's own; and by `corpus_shaping_matches_harfbuzz`.
9. **FreeType's rasterizers** (FR8). The smooth one, the monochrome one with its drop-out control, and the LCD modes; what each profile does with a mask (gamma, contrast, subpixel positions). Shown by `glyph_images_match_freetype`, and by a theorem that the smooth rasterizer adds up the area of the lines it is given.
10. **FreeType's other hinters** (FR4). Adobe's hinter for CFF, and the automatic hinter. Light hinting (`FT_LOAD_TARGET_LIGHT`) takes these two and not a font's instructions, so FR9 needs them wherever a browser asks for it. Shown by `hinted_outlines_match_freetype`, in light mode and on CFF fonts.
11. **Matching and fallback** (FR7). CSS Fonts' matching, `@font-face`, `font-display` with time as choices, synthesized styles, and each profile's fallback lists. Shown by the `css/css-fonts` directory of WPT, once the CSS lane runs it, and before that by its cases as our own.
12. **Sanitizers** (FR1). What OTS refuses or drops, for the profiles of the browsers that use it. Shown by `sanitizer_refusals_match`, on OTS's own good and bad fonts.
13. **Browsers** (FR9). Text drawn by each pinned browser against its profile. Shown by `xtask differential chromium --text`.

Tasks 1 and 2 have a first version. On Dec 28 2026 it read all test fonts of HarfBuzz, OTS and Unicode that have `glyf` or `CFF `, and nine families that sites use: 1,117 different files. In 1,086 of them every unhinted outline and advance, in font units and at one size, was FreeType 2.15.0's to the last bit. Of the 31 others, 11 have bitmaps instead of outlines, 12 draw with `VARC` (see "Not yet"), and 8 are broken on purpose.

## Decisions

- **A structure is written once, as the standard writes it.** `record TableRecord in "otff" "TableRecord" where tableTag : Tag …` makes the Lean structure, its reader and the list of its rows. A test compares the rows with the tables on the standard's pages. So the 341 tables of the specification are transcribed in the open, and one that is missing is said to be.
- **A read beyond the end is a fault, never a zero.** Bytes are read through windows that cannot reach outside of the file, and a table's arrays are inside of it before anybody asks for an element. What an engine does with a broken font is its sanitizer's business (task 12).
- **The standard's answer and each engine's are two functions.** An outline from the file is exact, on rational numbers. FreeType scales to 1/64 of a pixel, rounds at each step, and cuts CFF coordinates to whole units first; its profile does the same steps on integers (`Fonts.FreeType`). Nothing falls back from one to the other.
- **What FreeType and HarfBuzz do comes from their sources**, under their licenses with the notices in `spec-data/` (spec 003 FR14), at the versions of `external.toml`. A place where they differ from a document is written down with both, and the browser profiles follow the engines (DEC-3).
- **A charstring runs into steps.** The interpreter gives the stems, masks, lines and curves in order. The exact outline and Adobe's hinter both read them. How precise a quotient is, the standard leaves open, so the numbers are a parameter.
- **Limits have names**: subroutines inside of each other, the argument stack, composite glyphs inside of each other, instructions run. Each engine's are in its profile.
- **References are compared by glyph, and kept as data.** What FreeType and HarfBuzz give for a small corpus is in `tests/`, so a landing needs neither of them nor a C compiler. The cycle builds them from their pinned sources with the machine's compiler and compares on the whole corpus.

## What the pinned browsers do

Read in their sources at the versions of `external.toml`, for tasks 9, 10 and 13:

- **Chromium on Linux** draws a page's fonts from outlines that its Rust libraries read and hint (skrifa, in Skia's `SkTypeface_fontations.cpp`), and Skia makes the pixels. FreeType's rasterizer has no part in them. So Chromium's glyph images are Raster's Skia over outlines from here, and skrifa's hinting has to be compared with FreeType's, which it ports.
- **Chromium shapes with HarfBuzz**; its Rust port is behind a flag for tests.
- Firefox and WebKit: to be read in task 9.

## Needed from other lanes

- **raster**: `Raster.Path` and `Raster.coverage` with their theorems (task 3, agreed); Skia's coverage of paths (task 13); paints, gradients, clips and composite modes for `COLR` version 1 (task 7).
- **compression**: zlib and Brotli decoders (task 6, agreed).
- **unicode**: for shaping, general category, script and script extensions, combining class, decomposition and composition, joining type and group, Indic syllabic and positional category, default ignorable, mirroring, vertical orientation and the emoji properties (task 8).
- **tooling**: suites of a sub-project (agreed). Inputs come into `external.toml` with the task that needs them: the OpenType specification, Apple's manual, FreeType, HarfBuzz, OTS, and the font corpus.

## Not yet

- **What the fifth edition of ISO/IEC 14496-22 added** (July 2026): fonts of more than 65,535 glyphs (`GLYF`, `LOCA`, `MAXP`, `HMTX`, `DMAP` and the like), cubic curves in `glyf`, `VARC`, and version 2 of `avar`. OpenType 1.9.1 has none of them. FreeType and HarfBuzz read them, and so may browsers. ISO sells the text; its authors' proposals are public.
- **PNG inside of `sbix` and `CBDT`, and SVG documents.** `Fonts` gives the bytes and where they go; `Images` and spec 023 draw them. `Fonts` does not import `Images`.
- **Tables that no browser reads**: `JSTF`, `MERG`, `PCLT`, `DSIG`, `EBSC`, `VDMX` and `hdmx` beyond what FreeType takes from them. The comparison of structures lists them.
