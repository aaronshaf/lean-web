import Protocol.Batch
import Fonts.Cff.Table
import Fonts.Table.Head
import Fonts.Table.Os2
import Fonts.TrueType.Glyph
import Fonts.Variations.Metrics
import Fonts.Variations.Space
import Fonts.Variations.Tuple

/-!
# The structures that are written here, for the comparison with the standard's

The suite `fonts/structures` asks for every structure of the OpenType specification by its page and its caption, and
compares the rows (spec 064 FR23). It also asks which of the structures here the specification does not have.
-/

namespace Fonts.Run

open Protocol

/-- The structures, by page. -/
def structures : List Layout :=
  -- otff, head, maxp, hhea, hmtx, vhea, vmtx, vorg, os2
  [TableDirectory.layout, TableRecord.layout, TTCHeader.layout, TTCHeader2.layout,
   Head.layout, Maxp05.layout, Maxp.layout, Hhea.layout, Hmtx.layout, LongHorMetric.layout,
   Vhea10.layout, Vhea.layout, LongVerMetric.layout, TopSideBearings.layout,
   VertOriginYMetrics.layout, Vorg.layout]
  ++ Os2.layouts
  -- fvar, avar, otvarcommonformats, cvar, gvar, hvar, vvar, mvar
  ++ [Fvar.layout, FvarArrays.layout, VariationAxisRecord.layout, UserTuple.layout, InstanceRecord.layout,
    Avar.layout, SegmentMaps.layout, AxisValueMap.layout,
    Tuple.layout, TupleVariationHeader.layout, GlyphVariationData.layout, Cvar.layout, Gvar.layout, SharedTuples.layout,
    -- two that the standard has on a second page, one of them with another name
    { Cvar.layout with page := "otvarcommonformats" },
    { GlyphVariationData.layout with
      page := "gvar"
      rows := GlyphVariationData.layout.rows.dropLast ++ [("TupleVariationHeader", "tupleVariationHeaders[tupleCount]")] },
    RegionAxisCoordinates.layout, VariationRegion.layout, VariationRegionList.layout, ItemVariationStore.layout,
    ItemVariationData.layout, DeltaSet.layout, DeltaSetIndexMapFormat0.layout, DeltaSetIndexMapFormat1.layout,
    Hvar.layout, Vvar.layout, Mvar.layout, ValueRecord.layout]
  -- loca, glyf
  ++ [LocaShort.layout, LocaLong.layout, GlyphHeader.layout, TrueType.SimpleGlyph.layout, TrueType.Component.layout]
  -- cff2
  ++ [Cff2Header.layout, Cff.Index.layout, FontDICTSelectFormat0.layout, FontDICTSelectFormat3.layout, Range3.layout,
    FontDICTSelectFormat4.layout, Range4.layout, Cff2VariationStore.layout]

/-- Pages with structures that no browser needs to show text, and why. -/
def notRead : List (String × String) :=
  [("dsig", "browsers do not look at signatures"),
   ("merg", "about joining glyph images, which no browser does"),
   ("pclt", "about printers")]

/-- The answer to `{"structure": [<page>, <caption>]}`: the rows, each with a type and a name. -/
def rowsOf (page caption : String) : Json :=
  match structures.find? fun s => s.page = page ∧ s.caption = caption with
  | some s => .obj [("rows", .arr (s.rows.map fun (type, name) => .arr [.str type, .str name]))]
  | none => match notRead.lookup page with
    | some why => Protocol.unsupported s!"not read: {why}"
    | none => Protocol.unsupported "not written yet"

/-- The answer to `{"structures": [[<page>, <caption>], …]}`, which are all of the standard's: the ones here that are
none of them. -/
def unknownStructures (standard : List (String × String)) : Json :=
  let unknown := structures.filter fun s => !standard.contains (s.page, s.caption)
  .obj [("unknown", .arr (unknown.map fun s => .arr [.str s.page, .str s.caption]))]

end Fonts.Run
