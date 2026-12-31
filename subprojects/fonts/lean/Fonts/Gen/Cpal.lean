-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `CPAL`: palettes

How the table is stored (the page `cpal` of the OpenType specification).
-/

namespace Fonts.Cpal

/-- A color in sRGB. Its alpha is not multiplied into the others. -/
record ColorRecord in "cpal" "ColorRecord" where
  blue : uint8
  green : uint8
  red : uint8
  alpha : uint8

/-- The colors of all palettes. -/
record ColorRecords (numColorRecords : Nat) in "cpal" "Palette entries and color records" where
  colorRecords : ColorRecord[numColorRecords]

/-- What each palette is for (`PaletteType`). -/
record PaletteTypes (numPalettes : Nat) in "cpal" "Palette types array" where
  paletteTypes : uint32[numPalettes]

/-- The names of the palettes, by their number in `name`. 0xFFFF is none. -/
record PaletteLabels (numPalettes : Nat) in "cpal" "Palette labels array" where
  paletteLabels : uint16[numPalettes]

/-- The names of the entries, the same for all palettes. 0xFFFF is none. -/
record PaletteEntryLabels (numPaletteEntries : Nat) in "cpal" "Palette entry label array" where
  paletteEntryLabels : uint16[numPaletteEntries]

/-- The start of the table. A palette is `numPaletteEntries` colors in a row, and two palettes can share some. -/
record Header in "cpal" "CPAL version 0" to colorRecordIndices,
    "cpal" "CPAL version1" where
  version : uint16
  numPaletteEntries : uint16
  numPalettes : uint16
  numColorRecords : uint16
  colorRecordsArrayOffset : Offset32 → ColorRecords(numColorRecords)
  colorRecordIndices : uint16[numPalettes]
  paletteTypesArrayOffset : Offset32 → PaletteTypes(numPalettes) if (version ≥ 1)
  paletteLabelsArrayOffset : Offset32 → PaletteLabels(numPalettes) if (version ≥ 1)
  paletteEntryLabelsArrayOffset : Offset32 → PaletteEntryLabels(numPaletteEntries) if (version ≥ 1)

end Fonts.Cpal
