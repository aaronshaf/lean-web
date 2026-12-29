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

## What the texts leave open

Where OpenType, or Adobe's notes on CFF, leave a choice, say nothing or contradict themselves, and what is done then, is in the section "Fonts" of [docs/open-points.md](../../docs/open-points.md).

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

`structures` compares every structure with the tables of the OpenType specification, row by row, and names those that are not written yet. It reads Microsoft's pages, which `cargo xtask fetch` brings and which are not in the repository. Microsoft may publish a page again and does not keep the one before, so the pages can be missing on a new machine until newer ones are pinned; the checks say then that they go without this suite. The rest is held to small fonts in bytes, about which the kernel computes every answer: `Fonts.FileTest` for files and metrics, `Fonts.Variations.Test`, `Fonts.TrueType.Test`, `Fonts.Cff.Test`, `Fonts.Cff.OperatorTest`, which has every operator of a charstring, `Fonts.Cff.LimitTest` and `Fonts.Cff.FaultTest`. Each choice of that page that the code makes has a test, and so has each fault: the code was changed to the other choice, and a test noticed. The examples that the standard itself works out are among them.
