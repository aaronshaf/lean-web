/-! # Tables of Incremental Font Transfer

Written by `fonts-tables gen` from what `ift.txt` has of the text, and not by hand. -/

namespace Fonts.Incremental

/-- "Branch Factor Encoding" (§5.3.3): how many children a node has and how high a tree can be, by the number in the two lowest bits of the header. -/
def branches : List (Nat × Nat) := [(2, 31), (4, 16), (8, 11), (32, 7)]

/-- "Formats Summary" (§6.1): the number of each format, its name, and what its patches invalidate. -/
def formats : List (Nat × String × String) := [(1, "Table Keyed", "Full Invalidation"), (2, "Table Keyed", "Partial Invalidation"), (3, "Glyph Keyed", "No Invalidation")]

/-- "Layout Features used by Default in Shapers" (Appendix A). -/
def shaperFeatures : List String := [
  "abvf", "abvm", "abvs", "akhn", "blwf", "blwm", "blws", "calt", "ccmp", "cfar", "chws", "cjct", "clig", "cswh", "curs", "dist",
  "dnom", "dtls", "fin2", "fin3", "fina", "flac", "frac", "half", "haln", "init", "isol", "jalt", "kern", "liga", "ljmo", "locl",
  "ltra", "ltrm", "mark", "med2", "medi", "mkmk", "mset", "nukt", "numr", "pref", "pres", "pstf", "psts", "rand", "rclt", "rkrf",
  "rlig", "rphf", "rtla", "rtlm", "rvrn", "ssty", "stch", "tjmo", "valt", "vatu", "vchw", "vert", "vjmo", "vkrn", "vpal", "vrt2",
  "vrtr"]

/-- The examples of URL templates (§5.3.4): the template, the identifier as a number or as bytes, and the address that comes out, or that none does. -/
def templateExamples : List (List Nat × (Nat ⊕ List Nat) × Option String) := [
  ([16, 104, 116, 116, 112, 115, 58, 47, 47, 102, 111, 111, 46, 98, 97, 114, 47, 128], .inl 123, some "https://foo.bar/FC"),
  ([8, 102, 111, 111, 63, 98, 97, 114, 61, 128], .inl 123, some "foo?bar=FC"),
  ([10, 47, 47, 102, 111, 111, 46, 98, 97, 114, 47, 128], .inl 0, some "//foo.bar/00"),
  ([5, 47, 102, 111, 111, 47, 129, 1, 47, 130, 1, 47, 128], .inl 478, some "/foo/0/F/07F0"),
  ([5, 47, 102, 111, 111, 47, 129, 1, 47, 130, 1, 47, 131, 1, 47, 128], .inl 123, some "/foo/C/F/_/FC"),
  ([4, 102, 111, 111, 47, 129, 1, 47, 130, 1, 47, 131, 1, 47, 128], .inr [98, 97, 122], some "foo/K/N/G/C9GNK"),
  ([4, 102, 111, 111, 47, 129, 1, 47, 130, 1, 47, 131, 1, 47, 128], .inr [122], some "foo/8/F/_/F8"),
  ([10, 47, 47, 102, 111, 111, 46, 98, 97, 114, 47, 133], .inl 14000000, some "//foo.bar/1Z-A"),
  ([10, 47, 47, 102, 111, 111, 46, 98, 97, 114, 47, 133], .inl 0, some "//foo.bar/AA%3D%3D"),
  ([10, 47, 47, 102, 111, 111, 46, 98, 97, 114, 47, 133], .inl 17000000, some "//foo.bar/AQNmQA%3D%3D"),
  ([10, 47, 47, 102, 111, 111, 46, 98, 97, 114, 47, 133], .inr [195, 160, 98, 99], some "//foo.bar/w6BiYw%3D%3D"),
  ([4, 102, 111, 111, 47, 150], .inl 123, none),
  ([4, 102, 111, 111, 47, 0, 128], .inl 123, none),
  ([10, 102, 111, 111, 47, 128], .inl 123, none),
  ([4, 102, 111, 111, 133, 128], .inl 123, none)]

end Fonts.Incremental
