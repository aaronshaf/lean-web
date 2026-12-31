# Where two readers take the text of a page otherwise

`pdf/pages` holds every glyph that the library has on a page to those of `pdf-text`, a reader that has no code in common with it: the same place, and the same text. It looks at up to twelve pages of each of 74 PDFs, which are the files of 71 of this repository's inputs. Not among them are the three PDFs of `cff` and `postscript`, which are encrypted in a way that `pdf-text` doesn't read, so that there is nobody to hold the library to; the texts of ISO that have to be bought; the four PDFs of `khronos-gles`; Adobe's book on Type 1 fonts, which nobody has tried yet; and the PDFs in the sources of engines and in the tests of the web. The files below don't come out. The pages were looked at on Dec 31 2026.

| File | What differs | What ISO 32000-2 says |
|---|---|---|
| `wtls/wtls.pdf` | It isn't read | 7.5.2: the end of the line stands right behind the version ([files that break a rule](files-that-break-a-rule.md)) |
| `fips197/fips197.pdf` | The glyph `fi` is `f` here and `fi` there, and `≠` is `6` | 9.10.2: the map `ToUnicode` of a font comes first, and it says `f` and `6`. `pdf-text` takes the name of the glyph before it |
| `sec1/sec1.pdf`, `sec2/sec2.pdf` | Signs of TeX's fonts have no text here, among them the circle of the copyright sign and the brackets of rounding | 9.10.2: the names of these glyphs, `circlecopyrt` and `ceilingleft` among them, are not in Adobe's list. `pdf-text` has a list of TeX's names of its own |
| `g711/g711.pdf` | Most letters of one of its fonts have no text here | 9.10.2: without a map the name of a glyph gives its character. These glyphs have names such as `G41`, and no list has them. `pdf-text` takes the code for a letter |
| `blake2/blake2.pdf`, `ripemd160/ripemd160.pdf`, `siphash/siphash.pdf` | Letters have no text here | Table 112: a font in the file has the encoding of its program, and these programs are of Type 1, which isn't read yet (spec 070 FR10) |

What counts as the same: `pdf-text` writes letters of mathematics as letters, every space as one, and ligatures as what they join. A character for private use, and one that stands for none, say nothing, so nothing is held against them.
