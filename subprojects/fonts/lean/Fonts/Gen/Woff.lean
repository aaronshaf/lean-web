/-! # Tables of WOFF 2.0

Written by `fonts-tables gen` from what `woff2.txt` has of the text, and not by hand. -/

namespace Fonts.Woff.Two

/-- "Known Table Tags" (WOFF 2.0 §4.1): the tag that each number stands for. 63 says that a tag follows. -/
def knownTags : Array String :=
  #["cmap", "head", "hhea", "hmtx", "maxp", "name", "OS/2", "post", "cvt ", "fpgm", "glyf", "loca",
    "prep", "CFF ", "VORG", "EBDT", "EBLC", "gasp", "hdmx", "kern", "LTSH", "PCLT", "VDMX", "vhea",
    "vmtx", "BASE", "GDEF", "GPOS", "GSUB", "EBSC", "JSTF", "MATH", "CBDT", "CBLC", "COLR", "CPAL",
    "SVG ", "sbix", "acnt", "avar", "bdat", "bloc", "bsln", "cvar", "fdsc", "feat", "fmtx", "fvar",
    "gvar", "hsty", "just", "lcar", "mort", "morx", "opbd", "prop", "trak", "Zapf", "Silf", "Glat",
    "Gloc", "Feat", "Sill", "    "]

/-- "Triplet Encoding" (WOFF 2.0 §5.2): for each number the bytes with those of the flag, the bits of x and of y, what is added to both, and whether they are below 0. A
row without a value has 0 for it. -/
def triplets : Array (Nat × Nat × Nat × Nat × Nat × Bool × Bool) :=
  #[(2, 0, 8, 0, 0, false, true), (2, 0, 8, 0, 0, false, false), (2, 0, 8, 0, 256, false, true), (2, 0, 8, 0, 256, false, false),
    (2, 0, 8, 0, 512, false, true), (2, 0, 8, 0, 512, false, false), (2, 0, 8, 0, 768, false, true), (2, 0, 8, 0, 768, false, false),
    (2, 0, 8, 0, 1024, false, true), (2, 0, 8, 0, 1024, false, false), (2, 8, 0, 0, 0, true, false), (2, 8, 0, 0, 0, false, false),
    (2, 8, 0, 256, 0, true, false), (2, 8, 0, 256, 0, false, false), (2, 8, 0, 512, 0, true, false), (2, 8, 0, 512, 0, false, false),
    (2, 8, 0, 768, 0, true, false), (2, 8, 0, 768, 0, false, false), (2, 8, 0, 1024, 0, true, false), (2, 8, 0, 1024, 0, false, false),
    (2, 4, 4, 1, 1, true, true), (2, 4, 4, 1, 1, false, true), (2, 4, 4, 1, 1, true, false), (2, 4, 4, 1, 1, false, false),
    (2, 4, 4, 1, 17, true, true), (2, 4, 4, 1, 17, false, true), (2, 4, 4, 1, 17, true, false), (2, 4, 4, 1, 17, false, false),
    (2, 4, 4, 1, 33, true, true), (2, 4, 4, 1, 33, false, true), (2, 4, 4, 1, 33, true, false), (2, 4, 4, 1, 33, false, false),
    (2, 4, 4, 1, 49, true, true), (2, 4, 4, 1, 49, false, true), (2, 4, 4, 1, 49, true, false), (2, 4, 4, 1, 49, false, false),
    (2, 4, 4, 17, 1, true, true), (2, 4, 4, 17, 1, false, true), (2, 4, 4, 17, 1, true, false), (2, 4, 4, 17, 1, false, false),
    (2, 4, 4, 17, 17, true, true), (2, 4, 4, 17, 17, false, true), (2, 4, 4, 17, 17, true, false), (2, 4, 4, 17, 17, false, false),
    (2, 4, 4, 17, 33, true, true), (2, 4, 4, 17, 33, false, true), (2, 4, 4, 17, 33, true, false), (2, 4, 4, 17, 33, false, false),
    (2, 4, 4, 17, 49, true, true), (2, 4, 4, 17, 49, false, true), (2, 4, 4, 17, 49, true, false), (2, 4, 4, 17, 49, false, false),
    (2, 4, 4, 33, 1, true, true), (2, 4, 4, 33, 1, false, true), (2, 4, 4, 33, 1, true, false), (2, 4, 4, 33, 1, false, false),
    (2, 4, 4, 33, 17, true, true), (2, 4, 4, 33, 17, false, true), (2, 4, 4, 33, 17, true, false), (2, 4, 4, 33, 17, false, false),
    (2, 4, 4, 33, 33, true, true), (2, 4, 4, 33, 33, false, true), (2, 4, 4, 33, 33, true, false), (2, 4, 4, 33, 33, false, false),
    (2, 4, 4, 33, 49, true, true), (2, 4, 4, 33, 49, false, true), (2, 4, 4, 33, 49, true, false), (2, 4, 4, 33, 49, false, false),
    (2, 4, 4, 49, 1, true, true), (2, 4, 4, 49, 1, false, true), (2, 4, 4, 49, 1, true, false), (2, 4, 4, 49, 1, false, false),
    (2, 4, 4, 49, 17, true, true), (2, 4, 4, 49, 17, false, true), (2, 4, 4, 49, 17, true, false), (2, 4, 4, 49, 17, false, false),
    (2, 4, 4, 49, 33, true, true), (2, 4, 4, 49, 33, false, true), (2, 4, 4, 49, 33, true, false), (2, 4, 4, 49, 33, false, false),
    (2, 4, 4, 49, 49, true, true), (2, 4, 4, 49, 49, false, true), (2, 4, 4, 49, 49, true, false), (2, 4, 4, 49, 49, false, false),
    (3, 8, 8, 1, 1, true, true), (3, 8, 8, 1, 1, false, true), (3, 8, 8, 1, 1, true, false), (3, 8, 8, 1, 1, false, false),
    (3, 8, 8, 1, 257, true, true), (3, 8, 8, 1, 257, false, true), (3, 8, 8, 1, 257, true, false), (3, 8, 8, 1, 257, false, false),
    (3, 8, 8, 1, 513, true, true), (3, 8, 8, 1, 513, false, true), (3, 8, 8, 1, 513, true, false), (3, 8, 8, 1, 513, false, false),
    (3, 8, 8, 257, 1, true, true), (3, 8, 8, 257, 1, false, true), (3, 8, 8, 257, 1, true, false), (3, 8, 8, 257, 1, false, false),
    (3, 8, 8, 257, 257, true, true), (3, 8, 8, 257, 257, false, true), (3, 8, 8, 257, 257, true, false), (3, 8, 8, 257, 257, false, false),
    (3, 8, 8, 257, 513, true, true), (3, 8, 8, 257, 513, false, true), (3, 8, 8, 257, 513, true, false), (3, 8, 8, 257, 513, false, false),
    (3, 8, 8, 513, 1, true, true), (3, 8, 8, 513, 1, false, true), (3, 8, 8, 513, 1, true, false), (3, 8, 8, 513, 1, false, false),
    (3, 8, 8, 513, 257, true, true), (3, 8, 8, 513, 257, false, true), (3, 8, 8, 513, 257, true, false), (3, 8, 8, 513, 257, false, false),
    (3, 8, 8, 513, 513, true, true), (3, 8, 8, 513, 513, false, true), (3, 8, 8, 513, 513, true, false), (3, 8, 8, 513, 513, false, false),
    (4, 12, 12, 0, 0, true, true), (4, 12, 12, 0, 0, false, true), (4, 12, 12, 0, 0, true, false), (4, 12, 12, 0, 0, false, false),
    (5, 16, 16, 0, 0, true, true), (5, 16, 16, 0, 0, false, true), (5, 16, 16, 0, 0, true, false), (5, 16, 16, 0, 0, false, false)]

end Fonts.Woff.Two
