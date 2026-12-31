-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Gen.Numbers

/-!
# `JSTF`: how lines are made longer or shorter

How the table is stored (the page `jstf` of the OpenType specification). HarfBuzz reads it and does nothing with it.
-/

namespace Fonts.Jstf

/-- Glyphs that make a line longer when they are put between others, such as kashidas. -/
record ExtenderGlyph in "jstf" "ExtenderGlyph table" where
  glyphCount : uint16
  extenderGlyphs : uint16[glyphCount]

/-- Lookups of `GSUB` or `GPOS` that are turned on or off. -/
record JstfModList in "jstf" "JstfModList table" where
  lookupCount : uint16
  lookupIndices : uint16[lookupCount]

/-- Lookups that say by how much glyphs can be moved at most. -/
record JstfMax in "jstf" "JstfMax table" where
  lookupCount : uint16
  lookupOffsets : Offset16[lookupCount] → Common.Lookup

/-- What can be done first, or next, to make a line shorter or longer. -/
record JstfPriority in "jstf" "JstfPriority table" where
  gsubShrinkageEnableOffset : Offset16 → JstfModList
  gsubShrinkageDisableOffset : Offset16 → JstfModList
  gposShrinkageEnableOffset : Offset16 → JstfModList
  gposShrinkageDisableOffset : Offset16 → JstfModList
  shrinkageJstfMaxOffset : Offset16 → JstfMax
  gsubExtensionEnableOffset : Offset16 → JstfModList
  gsubExtensionDisableOffset : Offset16 → JstfModList
  gposExtensionEnableOffset : Offset16 → JstfModList
  gposExtensionDisableOffset : Offset16 → JstfModList
  extensionJstfMaxOffset : Offset16 → JstfMax

/-- What can be done for a language, the most wanted first. -/
record JstfLangSys in "jstf" "JstfLangSys table" where
  jstfPriorityCount : uint16
  jstfPriorityOffsets : Offset16[jstfPriorityCount] → JstfPriority

/-- A language with a way of its own. -/
record JstfLangSysRecord (table : Bytes) in "jstf" "JstfLangSysRecord" where
  jstfLangSysTag : Tag
  jstfLangSysOffset : Offset16 → JstfLangSys from table

/-- What can be done for a script. -/
record JstfScript in "jstf" "JstfScript table" where
  extenderGlyphOffset : Offset16 → ExtenderGlyph
  defJstfLangSysOffset : Offset16 → JstfLangSys
  jstfLangSysCount : uint16
  jstfLangSysRecords : JstfLangSysRecord(here)[jstfLangSysCount]

/-- A script by its tag. -/
record JstfScriptRecord (table : Bytes) in "jstf" "JstfScriptRecord" where
  jstfScriptTag : Tag
  jstfScriptOffset : Offset16 → JstfScript from table

/-- The start of the table. -/
record Header in "jstf" "JSTF header" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  jstfScriptCount : uint16
  jstfScriptRecords : JstfScriptRecord(here)[jstfScriptCount]

end Fonts.Jstf
