# Fonts, shaping and glyph rasterization

Text from a font file to pixels: font files, glyph outlines and their hinting, variable and color fonts, shaping, and the rasterization of glyphs.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 064](specs/064-fonts/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Fonts/` is its library, `Fonts`. It may import `Unicode`, `Compression` and `Raster`, and Lean's own library.
- `crates/fonts-check/` has the suites, and `tests/` what they are expected to do. `spec-data/` is for the notices of what is ported from other libraries, once there is something.

## What there is

| Part | Modules |
|---|---|
| Font files: windows on bytes, the data types, structures written as the standard's tables, the table directory | `Fonts.Bytes`, `Fonts.Shape`, `Fonts.Record`, `Fonts.Sfnt` |
| Headers and metrics: `head`, `maxp`, `hhea`, `hmtx`, `vhea`, `vmtx`, `VORG`, `OS/2` | `Fonts.Table.*` |
| Variable fonts: axes and `avar`, regions and their scalars, the two kinds of stores, `gvar`, `cvar`, `HVAR`, `VVAR`, `MVAR` | `Fonts.Variations.*` |
| TrueType outlines: `glyf` and `loca`, and the glyph that they mean at an instance | `Fonts.TrueType.*` |
| CFF outlines: `CFF ` and `CFF2`, the interpreter of charstrings, and the glyph that they mean | `Fonts.Cff.*` |
| The outline of a glyph, for both kinds | `Fonts.Glyph` |

```lean
import Fonts.Glyph

-- the outline of glyph 36 at a weight of 650, on rational numbers, in units of the font
def outline (data : ByteArray) : Fonts.Read (Fonts.Outline Rat) := do
  let font ← Fonts.Font.ofFile data
  font.outline (← font.instance [(.of "wght", 650 * 0x10000)]) 36
```

The outline is what the standard says, on rational numbers, and no engine's roundings are in it. What an engine makes of the same font will be a second answer in a namespace of its own, compared bit for bit with the engine; neither falls back on the other.

## What is read, and what is refused

What breaks a rule of the format and still has one meaning is read, and what has none is a fault. A fault says which of three things it is:

- `broken`, with why: the font breaks its format. A read beyond the end of a table is one, and never a zero.
- `unsupported`, with where it is described: the font uses something that is not written yet. So far these are CFF glyphs that are stroked, and three things that are newer than OpenType 1.9.1 and known from the proposals of HarfBuzz's authors: glyphs in `GLYF` and in `VARC`, and version 2 of `avar`.
- `limit`, with its name: the font asks for more than a limit allows. Those that are no rule of the standard are fields of `OutlineOptions`: how many operators a charstring runs, how much work a TrueType glyph is, how many glyphs are inside of each other, and how many bits a number has. A font of a hundred bytes can ask for years of work, or for numbers that fit into no memory. The fonts that people use are far from every limit.

## What the text leaves open

"OpenType" is version 1.9.1 of the specification, #5176 and #5177 are Adobe's Technical Notes on CFF and on Type 2 charstrings, and PLRM is Adobe's "PostScript Language Reference", third edition, which #5176 builds on. FreeType is 2.15.0 here, HarfBuzz 15.2.0 and skrifa 0.50.0.

| Where | What the text says | What is done here |
|---|---|---|
| OpenType, "Coordinate Scales and Normalization" | Normalization is done in 16.16; not how a quotient is rounded | To the nearest number, halves away from zero |
| The same, the formula for `avar` | A ratio, and then a product; not whether the ratio is rounded to 16.16 before | It is not: the product comes first, and the quotient is rounded once, as in FreeType. With a rounded ratio about one value in a hundred comes out one step beside it |
| `avar`, a record that does not come after the one before it, or goes back | It "may be ignored" | It is ignored, so the default and the ends of an axis always stay where they are |
| The table directory, two tables with one tag | "behaviour is unpredictable" | The first one counts |
| `maxp`, `fvar`, `gvar`, `CFF ` and the stores: how many glyphs and axes there are | They "must be the same" | Another number is a fault. A font whose `fvar` has no axes has no variations, and what is about them is ignored, as `fvar` says |
| Regions of a store whose peaks are all 0 | The algorithm gives them a scalar of 1 everywhere; the default instance has no adjustments | They count everywhere but at the default instance |
| A row of a store that names a region that is not there | Nothing | A fault |
| `CFF2`, a store that says a length of 65,535 | Nothing | It goes as far as its own parts do, as in HarfBuzz |
| Item variation stores, a row that is not there | It does not vary, if its part of the store is not there; nothing for a number that is too large | It does not vary in both cases |
| `CFF ` and `CFF2` in one font | Nothing | `CFF2` counts, as in FreeType, HarfBuzz and skrifa |
| A font of version `OTTO` with `glyf` alone, or of version 1.0 with `CFF ` alone | The version "should" be another one | The outlines that are there are read, as in HarfBuzz and skrifa. FreeType refuses both |
| `gvar`, deltas that have neither points of their own nor shared ones | Nothing | They are for all points |
| `gvar`, phantom points of a font without vertical metrics | Nothing | They stay at 0 |
| `glyf`, instructions after components (WE_HAVE_INSTRUCTIONS) | The prose has them when any component has the flag, the pseudo-code when the last one has it | The last one counts |
| `glyf`, USE_MY_METRICS on a component that is turned | It is undefined | A fault. A component that is only mirrored is not turned |
| #5176 §4, an operator twice in a DICT | Nothing; CFF2 forbids it | In `CFF ` the last one counts, in `CFF2` it is a fault. One that `CFF2` does not know is ignored however often it is there |
| #5176 §4, how a decimal number is written | Nothing; CFF2 has a regular expression and examples, which do not agree about `E5` | In `CFF ` zeros may come first, and a part may be missing. In `CFF2` the examples count |
| #5176 Table 9, a Top DICT with a FontMatrix, beside `unitsPerEm` of `head` | OpenType does not say which one counts; in CFF2 they "must correspond" | `unitsPerEm`: the matrix is divided by its own scale |
| #5176 §18, a Font DICT with a FontMatrix, beside one in the Top DICT | Nothing; PLRM §5.11, after Table 5.14, says that "the concatenation" of the two counts | That is done: first the one of the Font DICT and then the other one, and `unitsPerEm` says how many units an em has. How the scale is divided between the two does not matter |
| #5177 §4.3 and CFF2, a mask with bits for more stems than there are | They "must be zero", and are unused | They mean nothing, so the mask is read without them, as in FreeType, HarfBuzz and skrifa |
| #5177 §4.3, numbers before the first mask | They are vertical stems, if there are horizontal ones before them | They are without those, too: they can be nothing else |
| #5177 §4.1, a flex | It is a line when it is less deep than fd/100 pixels | Without a size it is two curves |
| #5177 §4.4, `random` | A pseudo-random number greater than 0 and not above 1 | Whoever asks for the glyph can say which. Otherwise they are SplitMix64's, from the seed in the Private DICT, and the same each time |
| #5177 §4.4, `div`, `mul`, `sqrt` | Undefined when they overflow, and 0 when they underflow | Exact, so neither happens until a number is longer than the limit, which is reported; a root that is not rational is cut to 1/65536 |
| #5177, a division by zero, the root of a negative number, `get` before `put`, an unknown operator | Undefined | A fault. In `CFF2` an unknown operator is ignored, as its text says |

## Checking

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Fonts
cargo xtask full-check --cycle --sub-project fonts
```

What it is checked against:

```
cargo xtask conformance fonts/structures
```

`structures` compares every structure with the tables of the OpenType specification, row by row, and names those that are not written yet. It reads Microsoft's pages, which `cargo xtask fetch` brings and which are not in the repository. Microsoft may publish a page again and does not keep the one before, so the pages can be missing on a new machine until newer ones are pinned; the checks say then that they go without this suite. The rest is held to small fonts in bytes, about which the kernel computes every answer: `Fonts.FileTest` for files and metrics, `Fonts.Variations.Test`, `Fonts.TrueType.Test`, `Fonts.Cff.Test`, `Fonts.Cff.OperatorTest`, which has every operator of a charstring, `Fonts.Cff.LimitTest` and `Fonts.Cff.FaultTest`. Each choice in the table above that the code makes has a test, and so has each fault: the code was changed to the other choice, and a test noticed. The examples that the standard itself works out are among them.
