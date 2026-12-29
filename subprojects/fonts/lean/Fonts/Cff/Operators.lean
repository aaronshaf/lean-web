import Fonts.Gen.Numbers

/-!
# The operators of CFF, by their names

Adobe #5176 has the operators of DICTs, #5177 those of charstrings, and OpenType, "CFF2", its own of both. One with two bytes is
0x0C00 with the second byte. An operator that `CFF2` has kept has the number that it had, most often under another name.
-/

namespace Fonts.Cff

/-- The operators of a Top DICT, a Font DICT and the DICT of a synthetic font in `CFF ` (#5176, Tables 9 and 10). -/
table_of TopDict in "#5176" "Tables 9 and 10" where
  version := 0
  Notice := 1
  FullName := 2
  FamilyName := 3
  Weight := 4
  FontBBox := 5
  UniqueID := 13
  XUID := 14
  charset := 15
  Encoding := 16
  CharStrings := 17
  Private := 18
  Copyright := 0x0C00
  isFixedPitch := 0x0C01
  ItalicAngle := 0x0C02
  UnderlinePosition := 0x0C03
  UnderlineThickness := 0x0C04
  PaintType := 0x0C05
  CharstringType := 0x0C06
  FontMatrix := 0x0C07
  StrokeWidth := 0x0C08
  SyntheticBase := 0x0C14
  PostScript := 0x0C15
  BaseFontName := 0x0C16
  BaseFontBlend := 0x0C17
  ROS := 0x0C1E
  CIDFontVersion := 0x0C1F
  CIDFontRevision := 0x0C20
  CIDFontType := 0x0C21
  CIDCount := 0x0C22
  UIDBase := 0x0C23
  FDArray := 0x0C24
  FDSelect := 0x0C25
  FontName := 0x0C26

/-- The operators of a Private DICT in `CFF ` (#5176, Table 23). -/
table_of PrivateDict in "#5176" "Table 23" where
  BlueValues := 6
  OtherBlues := 7
  FamilyBlues := 8
  FamilyOtherBlues := 9
  StdHW := 10
  StdVW := 11
  Subrs := 19
  defaultWidthX := 20
  nominalWidthX := 21
  BlueScale := 0x0C09
  BlueShift := 0x0C0A
  BlueFuzz := 0x0C0B
  StemSnapH := 0x0C0C
  StemSnapV := 0x0C0D
  ForceBold := 0x0C0E
  LanguageGroup := 0x0C11
  ExpansionFactor := 0x0C12
  initialRandomSeed := 0x0C13

/-- The operators of a charstring in `CFF ` (#5177, Appendix A), but for `dotsection`, which Appendix C has. -/
table_of CharString in "#5177" "Appendix A" where
  hstem := 1
  vstem := 3
  vmoveto := 4
  rlineto := 5
  hlineto := 6
  vlineto := 7
  rrcurveto := 8
  callsubr := 10
  «return» := 11
  /-- The first byte of the operators with two. -/
  escape := 12
  endchar := 14
  hstemhm := 18
  hintmask := 19
  cntrmask := 20
  rmoveto := 21
  hmoveto := 22
  vstemhm := 23
  rcurveline := 24
  rlinecurve := 25
  vvcurveto := 26
  hhcurveto := 27
  /-- The first byte of a number of 16 bits. -/
  shortint := 28
  callgsubr := 29
  vhcurveto := 30
  hvcurveto := 31
  dotsection := 0x0C00
  and := 0x0C03
  or := 0x0C04
  not := 0x0C05
  abs := 0x0C09
  add := 0x0C0A
  sub := 0x0C0B
  div := 0x0C0C
  neg := 0x0C0E
  eq := 0x0C0F
  drop := 0x0C12
  put := 0x0C14
  get := 0x0C15
  ifelse := 0x0C16
  random := 0x0C17
  mul := 0x0C18
  sqrt := 0x0C1A
  dup := 0x0C1B
  exch := 0x0C1C
  index := 0x0C1D
  roll := 0x0C1E
  hflex := 0x0C22
  flex := 0x0C23
  hflex1 := 0x0C24
  flex1 := 0x0C25

/-- The one operator of a FontDICT of `CFF2` (`cff2#fontdict`): the size of its PrivateDICT, and where that is, from the start of the
table; both are 0 for an empty one (`cff2#fontdict:1`). -/
def FontDict2.PrivateDICTOffset : Nat := 0x12

/-- The operators that the DICTs of `CFF2` can have: those of the TopDICT, of a FontDICT and of a PrivateDICT, but for `blend`, which only
changes numbers. -/
def operators2 : List Nat := [
  TopDict2.CharStringINDEXOffset, TopDict2.VariationStoreOffset, TopDict2.FontMatrix, TopDict2.FontDICTINDEXOffset,
  TopDict2.FontDICTSelectOffset, FontDict2.PrivateDICTOffset, PrivateDict2.BlueValues, PrivateDict2.OtherBlues, PrivateDict2.FamilyBlues,
  PrivateDict2.FamilyOtherBlues, PrivateDict2.BlueScale, PrivateDict2.BlueShift, PrivateDict2.BlueFuzz, PrivateDict2.StdHW,
  PrivateDict2.StdVW, PrivateDict2.StemSnapH, PrivateDict2.StemSnapV, PrivateDict2.LanguageGroup, PrivateDict2.ExpansionFactor,
  PrivateDict2.LocalSubrINDEXOffset, PrivateDict2.vsindex]

/-- The numbers of a table. -/
def numbersOf (tables : List Values) : List Nat := tables.flatMap fun t => t.rows.map (·.1.toNat)

-- those of the two summaries without `blend`, and that of a FontDICT
#guard (operators2.filter (· ≠ FontDict2.PrivateDICTOffset)).mergeSort =
  ((numbersOf (TopDict2.tables ++ PrivateDict2.tables)).filter (· ≠ PrivateDict2.blend)).mergeSort

-- what both versions have, they have under one number: the operators that code for both uses
#guard (TopDict.CharStrings, TopDict.Private, TopDict.FontMatrix, TopDict.FDArray, TopDict.FDSelect, PrivateDict.Subrs) =
  (TopDict2.CharStringINDEXOffset, FontDict2.PrivateDICTOffset, TopDict2.FontMatrix, TopDict2.FontDICTINDEXOffset,
    TopDict2.FontDICTSelectOffset, PrivateDict2.LocalSubrINDEXOffset)
#guard CharString2.tables.all fun t => t.rows.all fun (n, _, name) =>
  ["vsindex", "blend"].contains name || CharString.tables.any fun s => s.rows.any fun (m, _, other) => n = m && name = other

-- as many as the two notes have: 34 and 18 of DICTs; 47 of charstrings, `dotsection`, and the two first bytes of something else
#guard ((numbersOf TopDict.tables).length, (numbersOf PrivateDict.tables).length, (numbersOf CharString.tables).length) = (34, 18, 50)

end Fonts.Cff
