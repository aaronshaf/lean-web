# Fifteen rows in the examples of OpenType

**Clause**: OpenType 1.9.1, the examples that show the bytes of a table, on the pages [“BASE”](https://learn.microsoft.com/en-us/typography/opentype/spec/base), [“OpenType Layout common table formats”](https://learn.microsoft.com/en-us/typography/opentype/spec/chapter2), [“GDEF”](https://learn.microsoft.com/en-us/typography/opentype/spec/gdef), [“GPOS”](https://learn.microsoft.com/en-us/typography/opentype/spec/gpos), [“GSUB”](https://learn.microsoft.com/en-us/typography/opentype/spec/gsub), [“JSTF”](https://learn.microsoft.com/en-us/typography/opentype/spec/jstf) and [“vhea”](https://learn.microsoft.com/en-us/typography/opentype/spec/vhea).

**What the text says.** The specification has 60 examples of whole tables, row by row: some bytes, or their place and their number, what they say, and which field they are. The structures are defined by other tables on the same pages, so an example can contradict them, or itself.

**The problem.** Fifteen rows do. Rows are counted from 0.

| Page | Example | Row | It says | It should say | Why |
|---|---|---|---|---|---|
| `BASE` | 3A | 12 | the title `HorizRomanBaseCoordinateForCyrl` | `HorizRomanBaseCoordForCyrl` | the row with the offset has the other name |
| `BASE` | 7 | 2 | no bytes for -280 | `FEE8` | the bytes are missing |
| `BASE` | 7 | 3 | `000C`, to `HorizMathMin deviceOffset` | `0006`, to `HorizMathMin CoordDeviceTable` | three numbers of two bytes are before the Device table, whose title is another one |
| common formats | 3 | 14 | `lookupListIndices[1]` | `lookupListIndices[0]` | it is the first one of this feature |
| `GDEF` | 4 | 12 | `000E` for `CaretFI` | `000A` | `CaretFI` is the first of the three tables, and 14 leads to the second |
| `GDEF` | 4 | 15 | `0006` for `CaretFFI1` | `000A` | `CaretFFI1` is the second of the three, and 6 leads to the first |
| `GPOS` | 9 | 14 | `glyphArray[1]` | `glyphArray[0]` | `glyphCount` is 1 |
| `GSUB` | 2 | 6 | no bytes for `rangeCount` | `0001` | the bytes are missing |
| `GSUB` | 2 | 9 | `0058` for 87 | `0057` | 87 is 0x57, and ten numerals from 78 on end there |
| `GSUB` | 10 | 2 | `0068` for `ThickExitCoverage` | `0066` | without the next row it is two bytes nearer |
| `GSUB` | 10 | 4 | `0000` for `backtrackCoverageOffsets[0]` | nothing | `backtrackGlyphCount` is 0, so the array has no elements |
| `GSUB` | 10 | 6 | `0026` for `ThickEntryCoverage` | `0024` | without that row it is two bytes nearer |
| `JSTF` | 2 | 5 | `50455220` for “FAR ” | `46415220` | the bytes are those of `PER `, and the tag of Persian is `FAR ` |
| `JSTF` | 3 | 35 | `gsubookupIndices` | `gsubLookupIndices` | a letter is missing |
| `vhea` | the only one | 11 | `24/4` for `reserved`, the offset and the length | `24/2` | the next number is at 26, and the field is an `int16` |

**An example.** Example 10 of `GSUB` begins with `0001 0068 0000 0000 0001 0026 000C 00A7`. It means no glyphs before the one that is replaced, one coverage table for the glyph after it, and 12 substitutes. But the array `backtrackCoverageOffsets` has `backtrackGlyphCount` elements, so with 0 of them the second `0000` is already `lookaheadGlyphCount`. A reader that goes by the page's own table finds no glyphs after it either, and one substitute, glyph 38.

**What the transcription does.** The structures are those of the tables, not of the examples. The suite `fonts/examples` compares the 59 examples of these and of other pages with what our readers find in the same bytes, with the fifteen rows as they should be: `CORRECTIONS` in `subprojects/fonts/crates/fonts-check/src/examples.rs` has them. It stops when a page has another row there, so that a correction goes when the page is corrected.

**What engines do.** Nothing here can be seen in one: fonts are read by the tables, which FreeType, HarfBuzz and skrifa agree on.

**Known elsewhere.** The specification's own list of errata has none of them. We have reported nothing.
