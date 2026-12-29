# Fonts, shaping and glyph rasterization

Text from a font file to pixels: font files, glyph outlines and their hinting, variable and color fonts, shaping, and the rasterization of glyphs.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Fonts`.

**Open a font and look at a glyph.** Put a font file such as `DejaVuSans.ttf` beside your Lean file:

```lean
import Fonts.Glyph
import Fonts.Table.Head

open Fonts

/-- What a font says of a glyph, at a weight if it has several. -/
def describe (font : Font) (glyph : Nat) (weight : Int) : Read String := do
  let coordinates ← font.instance [(.of "wght", weight * 0x10000)]
  let outline ← font.outline coordinates glyph
  return s!"{← font.numGlyphs} glyphs, {(← font.head).unitsPerEm} units per em; {outline.points.size} points in {outline.ends.size} contours"

/-- The same for a file, or why it can't be read. -/
def describeFile (data : ByteArray) : String :=
  match Font.ofFile data >>= (describe · 36 400) with
  | .ok text => text
  | .error (.broken why) => s!"a broken font: {why}"
  | .error _ => "not supported"

#eval return describeFile (← IO.FS.readBinFile "DejaVuSans.ttf")
-- "6253 glyphs, 2048 units per em; 11 points in 2 contours"
#eval describeFile (.mk #[1, 2, 3])
-- "a broken font: a read beyond the end"
```

An outline has exact coordinates: rational numbers in the font's own units, as the standard says, before any engine rounds them. `font.instance` picks an instance of a variable font by its axes. Every structure of OpenType can be read too: `font.table (.of "GSUB")` gives a table's bytes, and `Fonts.Gen.Gsub` has the functions that read it.

**Not there yet:** which glyph a character has, shaping, hinting, and drawing a glyph's pixels.

- [Spec 064](specs/064-fonts/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Fonts/` is its library, `Fonts`. It may import `Unicode`, `Compression` and `Raster`, and Lean's own library.
- `spec-data/opentype/` has the rows of the tables on the pages of the OpenType specification, and `spec-data/cff/` those of Adobe's notes on CFF, each with their own terms ([Microsoft's](spec-data/opentype/1.9.1/LICENSE.md), [Adobe's](spec-data/cff/2003-12/LICENSE.md)). `crates/fonts-tables/` makes the structures of the library and the tables of the notes from them. `crates/fonts-pages/` reads the pages whole, and compares each with what it prints again from what it has read. `crates/fonts-check/` has the suites, and `tests/` what they are expected to do.

## What there is

| Part | Modules |
|---|---|
| Font files: windows on bytes, the data types, structures written as the standard's tables, offsets with where they count from, the table directory and its rules | `Fonts.Bytes`, `Fonts.Shape`, `Fonts.Record`, `Fonts.Link`, `Fonts.Tree`, `Fonts.Sfnt`, `Fonts.Places`, `Fonts.Directory` |
| **Every structure of OpenType 1.9.1**, 350 of them, and its tables of masks and numbers | `Fonts.Gen.*`, generated, one module for each table or two; `Fonts.Gen.Common` for what layout tables share, and `Fonts.Gen.Numbers`. `Fonts.Table.*` for what is done with some of them |
| Variable fonts: axes and `avar`, regions and their scalars, the two kinds of stores, `gvar`, `cvar`, `HVAR`, `VVAR`, `MVAR` | `Fonts.Variations.*` |
| TrueType outlines: `glyf` and `loca`, and the glyph that they mean at an instance | `Fonts.TrueType.*` |
| CFF outlines: `CFF ` and `CFF2` with their operators, charsets and encodings, the interpreter of charstrings, and the glyph that they mean | `Fonts.Cff.*` |
| The outline of a glyph, for both kinds | `Fonts.Glyph` |
| Layout, its beginning: which glyphs a table is about, and their classes | `Fonts.Layout.Glyphs` |

What the tables of layout, color, bitmaps, mathematics and characters mean is still to come, step by step in [the plan](specs/064-fonts/plan.md): so far they are read, and nothing is done with them.

```lean
import Fonts.Glyph

-- the outline of glyph 36 at a weight of 650, on rational numbers, in units of the font
def outline (data : ByteArray) : Fonts.Read (Fonts.Outline Rat) := do
  let font ← Fonts.Font.ofFile data
  font.outline (← font.instance [(.of "wght", 650 * 0x10000)]) 36
```

The outline is what the standard says, on rational numbers, and no engine's roundings are in it. What an engine makes of the same font will be a second answer in a namespace of its own, compared bit for bit with the engine; neither falls back on the other.

A structure is generated from the standard's own table, with its names and types, and its offsets with what they lead to:

```text
/-- The glyphs that take the place of one. … -/
record Sequence in "gsub" "Sequence table" where
  glyphCount : uint16
  substituteGlyphIDs : uint16[glyphCount]

record MultipleSubstFormat1 in "gsub" "MultipleSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  sequenceCount : uint16
  sequenceOffsets : Offset16[sequenceCount] → Sequence
```

That gives the Lean structures, `MultipleSubstFormat1.read`, which reads one from a window of bytes, and `MultipleSubstFormat1.layouts`, the rows as they are written, with which a suite compares them with the page. Nothing behind an offset is read before somebody asks for it.

What a page says only in prose is in [prose.txt](crates/fonts-tables/src/prose.txt), in words of our own, below the page and the caption of the table that it is about:

```text
gpos | ValueRecord
  xPlacement if has valueFormat ValueFormat.X_PLACEMENT
```

A structure that is not in that file, or an offset to something that nothing here is called, stops the generator, so nothing of a new version of the pages goes in unseen.

## What is read, and what is refused

What breaks a rule of the format and still has one meaning is read, and what has none is a fault. A fault says which of four things it is:

- `broken`, with why: the font breaks its format. A read beyond the end of a table is one, and never a zero.
- `version`, with the structure's name: a table has a major version that is not known, so nothing of it is read. One that a font can do without counts as missing then, as OpenType says, and the font is read without it.
- `unsupported`, with where it is described: the font uses something that is not written yet. So far these are CFF glyphs that are stroked, and what is newer than OpenType 1.9.1 and known from the proposals of HarfBuzz's authors: glyphs in `GLYF` and in `VARC`, and version 2 of `avar`.
- `limit`, with its name: the font asks for more than a limit allows. Those that are no rule of the standard are fields of `OutlineOptions`: how many operators a charstring runs, how much work a TrueType glyph is, how many glyphs are inside of each other, and how many bits a number has. A font of a hundred bytes can ask for years of work, or for numbers that fit into no memory. The fonts that people use are far from every limit.

## What the texts leave open

Where OpenType, or Adobe's notes on CFF, leave a choice, say nothing or contradict themselves, and what is done then, is in the section "Fonts" of [docs/open-points.md](../../docs/open-points.md). What FreeType, HarfBuzz and skrifa do otherwise than these texts say is in [docs/disagreements.md](../../docs/disagreements.md#opentype).

## Checking

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Fonts
cargo xtask full-check --cycle --sub-project fonts
```

What it is checked against:

```
cargo xtask conformance fonts/structures
cargo xtask conformance fonts/values
cargo xtask conformance fonts/examples
cargo xtask conformance fonts/tables
cargo xtask coverage Fonts
```

- `structures` compares every structure with the tables of the OpenType specification, row by row, and `values` does the same with its tables of masks, of other numbers with a meaning, and of the tags of tables. Four of these are not written yet; they are of two instructions of TrueType.
- `examples` reads the bytes of the standard's 59 examples of whole tables, and compares what each number is, what it says, and where each offset leads. Fifteen of their rows are wrong: [a page](../../docs/spec-issues/opentype-examples.md) says which. The example of `CFF2` is a test in the kernel, `rectangle_of_the_standard`, which draws it; its DICTs and charstrings are not compared with their rows yet.
- `tables` reads every table of 1,055 fonts: DejaVu, Liberation, Lohit, Noto, STIX and others, and the test fonts of HarfBuzz. Every byte of a table has to be read as one number, or be one of up to three zeros that fill something up, and none as two. 92 of 14,040 tables do not pass, and [a page](tests/tables-that-are-not-whole.md) says what each of these fonts has. **What no font there has**, so that only the pages, their examples and the tests in the kernel speak for it: the tables `EBDT`, `EBLC`, `EBSC`, `MERG` and `PCLT`; bitmap images of the format 18 and an index of bitmaps of the format 4; coordinates by a contour point in `BASE` and `GDEF` (format 2); maps of delta sets with 32-bit counts; `FontDICTSelect` of the format 4; what `JSTF` says of a language; `kern` of the format 2, `name` of version 1, `post` of version 2.5, `STAT` of version 1.0, and collections of version 2.
- `coverage` counts the units of the specification's pages, and how many are done. A structure is when its suite passes and every sentence in its table that says what must be is cited here; a section when a comment cites its address, `` `gvar#processing` ``, and the same holds of its sentences. They are cited by their numbers, `` `gvar#processing:2` ``. `fonts-check coverage --input opentype=external/opentype/<version> --sentences`, run with `cargo run -p`, prints those that are open, each with its number.

They read Microsoft's pages, which `cargo xtask fetch` brings. The library is made from the rows in `spec-data/` and builds without the pages. `fonts-tables take` writes these rows again when newer pages are pinned, and `cargo xtask gen --check` compares them with the pages, where those are there. Microsoft may publish a page again and does not keep the one before. Then a new machine has to get the pinned pages from one that has them, until newer ones are pinned.

The rest is held to small fonts in bytes, about which the kernel computes every answer, in the modules whose names end in `Test`: `Fonts.FileTest` for files and metrics, `Fonts.Table.Test`, `Fonts.DirectoryTest`, `Fonts.Layout.GlyphsTest`, and those of `Fonts.Variations`, `Fonts.TrueType` and `Fonts.Cff`, where `Fonts.Cff.OperatorTest` has every operator of a charstring. Each choice of the page of open points that the code makes has a test, and so has each fault: the code was changed to the other choice, and a test noticed. The examples that the standard itself works out are among them.
