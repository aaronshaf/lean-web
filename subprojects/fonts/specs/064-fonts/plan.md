# Plan: fonts, shaping and glyph rasterization

Lane: fonts. Order of work; each task names the requirements it serves and the test that shows it.

1. **Reading fonts** (FR1, FR10, FR13, FR14, FR23). Structures written as the standard's own tables (`Fonts.Record`), font files and collections, and the tables that metrics and outlines need: `head`, `maxp`, `hhea`, `hmtx`, `vhea`, `vmtx`, `VORG`, `OS/2`, `post`, `name`, `cmap`, `loca`. Shown by the suite `fonts/structures` (every structure of the pinned OpenType specification is one of ours, row by row, or is listed with the reason why not), by `cmap_formats_match_harfbuzz`, and by `font_tables_parse` on the font corpus.
2. **Outlines** (FR2). `glyf` with composite glyphs, and the Type 2 charstrings of `CFF ` and `CFF2` with subroutines, hints and `blend`. Shown by `outlines_match_freetype`.
3. **Exact coverage** (FR8). A glyph's outline as a path of `Raster` (spec 065), which owns coverage. Shown by `theorem Fonts.coverage_between_0_and_1` and `theorem Fonts.exact_coverage_is_area`, which are Raster's theorems about that path.
4. **TrueType instructions** (FR4). The interpreter with every instruction, `fpgm`, `prep`, the control value table, and the ways FreeType's versions 35 and 40 differ from the documents, as parameters. Shown by `hinted_outlines_match_freetype`, for each version and rendering mode, on fonts whose instructions were written by hand (Liberation, DejaVu) and by ttfautohint (Noto).
5. **Variations** (FR3). `fvar`, `avar`, `gvar` with inferred deltas, `cvar`, the item variation store with `HVAR`, `VVAR` and `MVAR`, `STAT`, and CFF2's `blend`. Shown by `variable_instances_match_freetype`, and by theorems that a scalar is between 0 and 1 and that the default instance is the font without variations.
6. **WOFF and WOFF2** (FR12), over `Compression`. Shown by the suite `wpt/css/WOFF2`, whose files have the font that each one decodes to, or say that it has to be refused.
7. **Color and bitmaps** (FR5, FR21). `CPAL`, `COLR` of both versions as paints for `Raster`, `sbix`, `CBDT` and `CBLC`, `EBDT` and `EBLC`, `SVG `. Shown by `color_glyphs_match` and `bitmap_strikes_match_freetype`.
8. **Shaping** (FR6, FR15, FR16, FR17), from the bottom up: characters to glyphs with variation sequences; `GDEF`, every lookup of `GSUB` and `GPOS`, and `BASE`; the default model with normalization, features, `kern` and marks without anchors; then the models of the scripts, each from its document: Arabic and the scripts that join like it, Hebrew, Hangul, Thai and Lao, the Indic scripts, Khmer, Myanmar, and the Universal Shaping Engine; `morx`, `kerx`, `trak` and `ankr` last. Shown by `suite harfbuzz/shaping`, whose three parts take these in turn: the Adobe OpenType tests for the lookups, Unicode's text rendering tests, and HarfBuzz's own; and by `corpus_shaping_matches_harfbuzz`.
9. **FreeType's rasterizers** (FR8, FR20). The smooth one, the monochrome one with its drop-out control, and the LCD modes; what each profile does with a mask (gamma, contrast, subpixel positions). Shown by `glyph_images_match_freetype`, and by a theorem that the smooth rasterizer adds up the area of the lines it is given.
10. **FreeType's other hinters** (FR4). Adobe's hinter for CFF, and the automatic hinter. Light hinting (`FT_LOAD_TARGET_LIGHT`) takes these two and not a font's instructions, so FR9 needs them wherever a browser asks for it. Shown by `hinted_outlines_match_freetype`, in light mode and on CFF fonts.
11. **Matching, fallback and loading** (FR7, FR14, FR19, FR22). CSS Fonts' matching, `@font-face`, `font-display` with time as choices, synthesized styles, and each profile's fallback lists. Shown by the `css/css-fonts` directory of WPT, once the CSS lane runs it, and before that by its cases as our own.
12. **Sanitizers** (FR11). What OTS refuses or drops, for the profiles of the browsers that use it. Shown by `sanitizer_refusals_match`, on OTS's own good and bad fonts.
13. **Mathematics** (FR18). `MATH` and the algorithm that stretches glyphs. Shown by `math_table_matches_harfbuzz`, and by WPT's `mathml` once layout runs it.
14. **Browsers** (FR9, FR22). Text drawn by each pinned browser against its profile. Shown by `xtask differential chromium --text`.

The interface of FR24 grows with the tasks: outlines and metrics with 2 and 5, shaping with 8, masks with 9, matching with 11.

Tasks 1, 2 and 5 have a first version of what the standard says. It reads files and collections, and 61 of the 349 structures of the pages: `head`, `maxp`, `hhea`, `hmtx`, `vhea`, `vmtx`, `VORG`, `OS/2`, `loca`, `glyf`, `fvar`, `avar`, `gvar`, `cvar`, `HVAR`, `VVAR`, `MVAR`, `CFF2`, and `CFF ` by Adobe's note. It gives the exact outline of every glyph at every instance. Its tests are small fonts in bytes, whose glyphs the kernel computes. Left of these tasks are `post`, `name`, `cmap`, `STAT`, `BASE`, the outlines as an engine loads them, and the comparison with FreeType on whole fonts, which comes next.

## Decisions

- **A structure is written once, as the standard writes it.** `record TableRecord in "otff" "TableRecord" where tableTag : Tag …` makes the Lean structure, its reader and the list of its rows. A suite compares the rows with the 349 tables on the standard's pages. So they are transcribed in the open, and one that is missing is said to be.
- **A read beyond the end is a fault, never a zero.** Bytes are read through windows that cannot reach outside of the file, and a table's arrays are inside of it before anybody asks for an element. What an engine does with a broken font is its sanitizer's business (task 12).
- **The standard's answer and each engine's are two functions.** An outline from the file is exact, on rational numbers. FreeType scales to 1/64 of a pixel, rounds at each step, and cuts CFF coordinates to whole units first; its profile does the same steps on integers (`Fonts.FreeType`). Nothing falls back from one to the other.
- **What FreeType and HarfBuzz do comes from their sources**, under their licenses with the notices in `spec-data/` (spec 003 FR14), at the versions of `external.toml`. A place where they differ from a document is written down with both, and the browser profiles follow the engines (DEC-3).
- **A charstring runs into steps.** The interpreter gives the stems, masks, lines and curves in order. The exact outline and Adobe's hinter both read them. The numbers are rational and nothing is rounded; an engine's own interpreter is a port of its code, with its arithmetic, in the engine's namespace.
- **Limits have names**: subroutines inside of each other, the argument stack, composite glyphs inside of each other, instructions run. Each engine's are in its profile.
- **References are compared by glyph, and kept as data.** What FreeType and HarfBuzz give for a small corpus is in `tests/`, so a landing needs neither of them nor a C compiler. The cycle builds them from their pinned sources with the machine's compiler and compares on the whole corpus.

## What the pinned browsers do

Annex I of the spec has it, from the sources of each version. What it means for the order of work:

- **Chromium on Linux** draws a page's fonts from outlines that skrifa reads and hints, and Skia makes the pixels. So its glyph images are Raster's Skia over outlines from here, and skrifa's hinting has to be compared with FreeType's, which it ports.
- **Firefox and WebKit on Linux** load the system's FreeType, so the comparison runs them with the pinned one, and tasks 9 and 10 are about both.
- **Shaping** is HarfBuzz's in all three; its versions differ, and `external.toml` pins the newest.

## Needed from other lanes

- **raster**: `Raster.Path` and `Raster.coverage` with their theorems (task 3, agreed); Skia's coverage of paths (task 13); paints, gradients, clips and composite modes for `COLR` version 1 (task 7).
- **compression**: zlib and Brotli decoders (task 6, agreed).
- **unicode**: for shaping, general category, script and script extensions, combining class, decomposition and composition, joining type and group, Indic syllabic and positional category, default ignorable, mirroring, vertical orientation and the emoji properties (task 8).
- **tooling**: suites of a sub-project (agreed). Inputs come into `external.toml` with the task that needs them: the OpenType specification, Apple's manual, FreeType, HarfBuzz, OTS, and the font corpus.

## Not yet

- **What the fifth edition of ISO/IEC 14496-22 added** (July 2026): fonts of more than 65,535 glyphs (`GLYF`, `LOCA`, `MAXP`, `HMTX`, `DMAP` and the like), cubic curves in `glyf`, `VARC`, and version 2 of `avar`. OpenType 1.9.1 has none of them. FreeType and HarfBuzz read them, and so may browsers. ISO sells the text; its authors' proposals are public.
- **PNG inside of `sbix` and `CBDT`, and SVG documents.** `Fonts` gives the bytes and where they go; `Images` and spec 023 draw them. `Fonts` does not import `Images`.
- **Tables that no browser reads**: `JSTF`, `MERG`, `PCLT`, `DSIG`, `EBSC`, `VDMX` and `hdmx` beyond what FreeType takes from them. The comparison of structures lists them.
