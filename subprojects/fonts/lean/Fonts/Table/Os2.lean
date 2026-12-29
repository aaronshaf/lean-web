import Fonts.Sfnt

/-!
# OS/2 and Windows metrics

Each version of the table has the fields of the one before it and some more. A version 0 table can end after `usLastCharIndex`: Apple's
documentation stops there, and how long a table of version 0 is says whether it has the others (`os2#version-0:1`). -/

namespace Fonts

/-- The fields that every version has. -/
record Os2Base in "os2" "Version 0, to usLastCharIndex" where
  version : uint16
  xAvgCharWidth : FWORD
  usWeightClass : uint16
  usWidthClass : uint16
  fsType : uint16
  ySubscriptXSize : FWORD
  ySubscriptYSize : FWORD
  ySubscriptXOffset : FWORD
  ySubscriptYOffset : FWORD
  ySuperscriptXSize : FWORD
  ySuperscriptYSize : FWORD
  ySuperscriptXOffset : FWORD
  ySuperscriptYOffset : FWORD
  yStrikeoutSize : FWORD
  yStrikeoutPosition : FWORD
  sFamilyClass : int16
  panose : uint8[10]
  ulUnicodeRange1 : uint32
  ulUnicodeRange2 : uint32
  ulUnicodeRange3 : uint32
  ulUnicodeRange4 : uint32
  achVendID : Tag
  fsSelection : uint16
  usFirstCharIndex : uint16
  usLastCharIndex : uint16

/-- The metrics of lines: version 0 as Microsoft defined it. -/
record Os2Typo in "os2" "Version 0, from sTypoAscender" where
  sTypoAscender : FWORD
  sTypoDescender : FWORD
  sTypoLineGap : FWORD
  usWinAscent : UFWORD
  usWinDescent : UFWORD

/-- What version 1 added. -/
record Os2CodePages in "os2" "Version 1, from ulCodePageRange1" where
  ulCodePageRange1 : uint32
  ulCodePageRange2 : uint32

/-- What version 2 added. Versions 3 and 4 have the same fields. -/
record Os2Heights in "os2" "Version 4, from sxHeight" where
  sxHeight : FWORD
  sCapHeight : FWORD
  usDefaultChar : uint16
  usBreakChar : uint16
  usMaxContext : uint16

/-- What version 5 added. -/
record Os2OpticalSizes in "os2" "Version 5, from usLowerOpticalPointSize" where
  usLowerOpticalPointSize : uint16
  usUpperOpticalPointSize : uint16

/-- The table, with the fields that its version and its length give it. -/
structure Os2 where
  base : Os2Base
  typo? : Option Os2Typo
  codePages? : Option Os2CodePages
  heights? : Option Os2Heights
  opticalSizes? : Option Os2OpticalSizes

/-- The layouts of the versions as the standard gives them, whole. -/
def Os2.layouts : List Layout :=
  let rows (layouts : List Layout) := layouts.flatMap (·.rows)
  let v0 := rows Os2Base.layouts ++ rows Os2Typo.layouts
  let v1 := v0 ++ rows Os2CodePages.layouts
  let v4 := v1 ++ rows Os2Heights.layouts
  [("Version 0", v0), ("Version 1", v1), ("Version 4", v4), ("Version 5", v4 ++ rows Os2OpticalSizes.layouts)].map
    fun (caption, rows) => { page := "os2", caption, rows, name := "Os2" }

def Os2.read (b : Bytes) : Read Os2 := do
  let (base, offset) ← Os2Base.readThen b
  if base.version = 0 ∧ b.size < offset + 10 then return ⟨base, none, none, none, none⟩
  let (typo, offset) ← Os2Typo.readThen b offset
  if base.version < 1 then return ⟨base, typo, none, none, none⟩
  let (pages, offset) ← Os2CodePages.readThen b offset
  if base.version < 2 then return ⟨base, typo, pages, none, none⟩
  let (heights, offset) ← Os2Heights.readThen b offset
  if base.version < 5 then return ⟨base, typo, pages, heights, none⟩
  return ⟨base, typo, pages, heights, ← Os2OpticalSizes.read b offset⟩

def Font.os2? (f : Font) : Read (Option Os2) := do
  let some b ← f.table? (.of "OS/2") | return none
  return some (← Os2.read b)

end Fonts
