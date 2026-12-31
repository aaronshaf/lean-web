-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `OS/2` and Windows metrics

Each version of the table has the fields of the one before it and some more, so it is read in parts. `Fonts.Table.Os2` puts them
together.
-/

namespace Fonts

/-- How the font looks, in ten numbers that PANOSE defines. The first one says what the others are about. -/
record Panose in "os2" "panose" where
  bFamilyType : uint8
  bSerifStyle : uint8
  bWeight : uint8
  bProportion : uint8
  bContrast : uint8
  bStrokeVariation : uint8
  bArmStyle : uint8
  bLetterform : uint8
  bMidline : uint8
  bXHeight : uint8

/-- The fields that every version has. -/
record Os2Base where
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
record Os2Typo where
  sTypoAscender : FWORD
  sTypoDescender : FWORD
  sTypoLineGap : FWORD
  usWinAscent : UFWORD
  usWinDescent : UFWORD

/-- What version 1 added. -/
record Os2CodePages where
  ulCodePageRange1 : uint32
  ulCodePageRange2 : uint32

/-- What version 2 added. Versions 3 and 4 have the same fields. -/
record Os2Heights where
  sxHeight : FWORD
  sCapHeight : FWORD
  usDefaultChar : uint16
  usBreakChar : uint16
  usMaxContext : uint16

/-- What version 5 added. -/
record Os2OpticalSizes where
  usLowerOpticalPointSize : uint16
  usUpperOpticalPointSize : uint16

end Fonts
