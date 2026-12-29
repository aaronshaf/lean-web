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
def structures : List Layout := List.flatten (
  -- otff, head, maxp, hhea, hmtx, vhea, vmtx, vorg, os2
  [TableDirectory.layouts, TableRecord.layouts, TTCHeader.layouts, TTCHeader2.layouts,
   Head.layouts, Maxp05.layouts, Maxp.layouts, Hhea.layouts, Hmtx.layouts, LongHorMetric.layouts,
   Vhea10.layouts, Vhea.layouts, LongVerMetric.layouts, TopSideBearings.layouts,
   VertOriginYMetrics.layouts, Vorg.layouts]
  ++ [Os2.layouts]
  -- fvar, avar, otvarcommonformats, cvar, gvar, hvar, vvar, mvar
  ++ [Fvar.layouts, FvarArrays.layouts, VariationAxisRecord.layouts, UserTuple.layouts, InstanceRecord.layouts,
    Avar.layouts, SegmentMaps.layouts, AxisValueMap.layouts,
    Tuple.layouts, TupleVariationHeader.layouts, GlyphVariationData.layouts, Cvar.layouts, Gvar.layouts, SharedTuples.layouts,
    -- two that the standard has on a second page, one of them with another name
    Cvar.layouts.map ({ · with page := "otvarcommonformats" }),
    GlyphVariationData.layouts.map fun l => { l with
      page := "gvar"
      rows := l.rows.dropLast ++ [("TupleVariationHeader", "tupleVariationHeaders[tupleCount]")] },
    RegionAxisCoordinates.layouts, VariationRegion.layouts, VariationRegionList.layouts, ItemVariationStore.layouts,
    ItemVariationData.layouts, DeltaSet.layouts, DeltaSetIndexMapFormat0.layouts, DeltaSetIndexMapFormat1.layouts,
    Hvar.layouts, Vvar.layouts, Mvar.layouts, ValueRecord.layouts]
  -- loca, glyf
  ++ [LocaShort.layouts, LocaLong.layouts, GlyphHeader.layouts, TrueType.SimpleGlyph.layouts, TrueType.Component.layouts]
  -- cff2
  ++ [Cff2Header.layouts, Cff.Index.layouts, FontDICTSelectFormat0.layouts, FontDICTSelectFormat3.layouts, Range3.layouts,
    FontDICTSelectFormat4.layouts, Range4.layouts, Cff2VariationStore.layouts])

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
