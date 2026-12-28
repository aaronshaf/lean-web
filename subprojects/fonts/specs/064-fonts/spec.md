**ID**: `064-fonts` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: fonts · **Builds on**: spec 060, spec 061, spec 062, spec 065

# Fonts, shaping and glyph rasterization

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Text from a font file to pixels: font files read as the OpenType specification defines them, glyph outlines and their hinting, variable and color fonts, shaping by OpenType Layout and the script shaping models, font matching and fallback, and glyph rasterization, a TrueType rasterizer with its bytecode interpreter included. Layout measures text with it (spec 022 FR5) and frames draw text with it (spec 023 FR5), so a browser's text can be checked glyph by glyph against its profile. A standalone sub-project (spec 060).

## Terms

- **OpenType**: the OpenType specification and ISO/IEC 14496-22 (Open Font Format), with Apple's TrueType Reference Manual for the tables only Apple's systems use, at their latest published versions (spec 003 FR7).
- **Script shaping models**: the documents that specify shaping for scripts that need more than OpenType's lookups: Arabic, Hebrew, the Indic scripts, the Universal Shaping Engine, Hangul, Thai and Lao, Khmer, Myanmar.
- **Font corpus**: pinned font families used to test this spec: Noto, the families WPT uses (Ahem among them) and a sample of web fonts (spec 003 FR7).
- **Coverage**: the fraction of a pixel that a glyph's outline covers, from 0 to 1.

## Requirements

- **FR1 — Font files.** sfnt containers, WOFF and WOFF2 (with Brotli from spec 062 and WOFF2's glyph transforms), and every table that layout or rendering reads (`cmap`, `head`, `hhea`, `hmtx`, `vhea`, `vmtx`, `maxp`, `name`, `OS/2`, `post`, `loca`, `glyf`, `CFF`, `CFF2`, `kern`, `GDEF`, `GSUB`, `GPOS`, `BASE`, `MATH`, `fvar`, `avar`, `gvar`, `HVAR`, `VVAR`, `MVAR`, `STAT`, `COLR`, `CPAL`, `sbix`, `CBDT`, `CBLC`, `SVG`, and `morx` and `kerx` where a profile uses them) MUST be parsed as their specifications define; a font that a profile's sanitizer refuses MUST be refused as it does.
- **FR2 — Outlines.** TrueType quadratic outlines, composite glyphs included, and CFF and CFF2 outlines, through an interpreter of the Type 2 charstring language with its subroutines, hints and CFF2's `blend`, MUST give each glyph's outline exactly.
- **FR3 — Variations.** Variable fonts MUST be instanced by the OpenType variations model: axis normalization with `avar`, `gvar`'s deltas with the inferred deltas of untouched points, the item variation store, and CSS's `font-variation-settings` and `font-optical-sizing` (spec 022 FR2).
- **FR4 — Hinting.** The TrueType instruction set MUST be interpreted as OpenType and the TrueType Reference Manual define it: the graphics state, the stack, the storage area, the control value table, `fpgm` and `prep`, and every instruction. The interpreter's version and modes of each profile (for example FreeType's v40 interpreter, which ignores some instructions, or no hinting at all) MUST be profile parameters, and the limits of instructions and recursion named limits (spec 011 FR8).
- **FR5 — Color fonts and emoji.** `COLR` versions 0 and 1 (with version 1's graph of solid and gradient paints, transforms and composites, through spec 065), `CPAL`, the bitmap glyphs of `sbix` and `CBDT`, and the SVG glyphs of `SVG` (spec 023 FR4) MUST render as their tables define.
- **FR6 — Shaping.** OpenType Layout (`GSUB` and `GPOS` lookups of every type, features, scripts and language systems, `GDEF`'s classes, mark attachment and cursive connection) and the script shaping models MUST turn text into positioned glyphs, with CSS's `font-feature-settings`, `font-variant-*`, `letter-spacing` and `word-spacing` (spec 022 FR5), and AAT's `morx` and `kerx` where a profile shapes with them.
- **FR7 — Font matching and fallback.** CSS Fonts' font matching algorithm, `@font-face` loading (with spec 020 FR8's fetch), the `font-display` periods with time as choices, synthesized bold and oblique, and each profile's system fallback lists (the fonts its operating system offers, as data) MUST decide which font draws each character.
- **FR8 — Glyph rasterization.** Each glyph MUST be rasterized to its exact coverage (the area of each pixel inside the outline, with the nonzero rule) and, per profile, to the coverage its engine's rasterizer computes: FreeType's smooth rasterizer and LCD filters for the profiles that use FreeType, Skia's for glyphs drawn as paths, and an allowed set within a stated tolerance for closed rasterizers (spec 001 FR13). Gamma, contrast, LCD subpixel rendering and subpixel positioning MUST be profile parameters. Theorems MUST state that every coverage is between 0 and 1 and that the exact coverage of a pixel is the area of the outline inside it.
- **FR9 — Conformance.** HarfBuzz's shaping tests and the shaping of the font corpus MUST give what HarfBuzz gives (DEC-3); the glyph images of the font corpus MUST equal FreeType's, bit for bit, under the profiles that use FreeType; WPT's `css/css-fonts` and `css/css-text` MUST run through spec 022 FR9; `cargo xtask differential <browser> --text` MUST compare text drawn by the browsers with what their profiles give.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO font_tables_parse` (the font corpus, every table); `TODO sanitizer_refusals_match` | unit, differential |
| FR2 | `TODO outlines_match_freetype` (the font corpus) | differential |
| FR3 | `TODO variable_instances_match_freetype` | differential |
| FR4 | `TODO hinted_outlines_match_freetype` (each interpreter mode) | differential |
| FR5 | `TODO color_glyphs_match` (the color fonts of the corpus) | differential |
| FR6 | `TODO suite harfbuzz/shaping`; `TODO corpus_shaping_matches_harfbuzz` | conformance, differential |
| FR7 | `TODO suite wpt/css/css-fonts` (matching) | conformance |
| FR8 | `TODO theorem Fonts.coverage_between_0_and_1`, `TODO theorem Fonts.exact_coverage_is_area`; `TODO glyph_images_match_freetype` | proof, differential |
| FR9 | `TODO xtask differential chromium --text` | differential |

## Decision log

### DEC-1 — The whole stack, a TrueType rasterizer included

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 022 had text measured from metrics and complex shaping stopping as unsupported; text now comes from the font files themselves, through to pixels. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exact coverage, and each engine's coverage

No standard says how an outline becomes pixels: rasterizers differ in how they approximate coverage, in their gamma and in their subpixel rules. The exact coverage is the mathematical answer, about which theorems can be proved; each engine profile adds its engine's rasterizer, so that a browser's glyphs can be compared bit for bit when its rasterizer is known, and within a tolerance when it is closed. Coordinator's decision, Dec 28 2026.

### DEC-3 — Shaping transcribed, HarfBuzz as the reference to compare with

Shaping is transcribed from OpenType and the script shaping models, which answers spec 022's question about complex scripts. HarfBuzz shapes text in Chromium and Firefox, and in WebKit outside Apple's systems, so its output is the reference the transcription is compared with; where HarfBuzz and the documents disagree, the browser profiles follow what the browsers do and the difference is recorded (spec 002 FR1). Coordinator's decision, Dec 28 2026.
