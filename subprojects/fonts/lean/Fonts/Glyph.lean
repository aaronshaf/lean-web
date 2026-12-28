import Fonts.TrueType.Exact
import Fonts.Variations.Space

/-!
# The outline of a glyph

What a font says a glyph is: closed contours on rational numbers, in units of the font, y upwards, and the glyph's origin at
(0, 0). No engine's roundings are in it. So far this is for fonts with TrueType outlines.
-/

namespace Fonts

/-- An instance of a font: a normalized coordinate for each axis, in 1/16384. None of them is the default. -/
abbrev Coordinates := Array Int

/-- The instance for some values of axes, each in 1/65536; an axis without a value has its default. A font that is not
variable has only the default. -/
def Font.instance (f : Font) (values : List (Tag × Int)) : Read Coordinates := do
  match ← f.variationSpace? with
  | none => return #[]
  | some space => normalize space (← f.avar?) values

/-- Where the outlines of a font are, at an instance. -/
inductive Outlines where
  | trueType (s : TrueType.Source)
  /-- A font of bitmaps or drawings only: every glyph is empty. -/
  | none (numGlyphs : Nat)

/-- The tables that say what a glyph is and that are not read yet. OpenType 1.9.1 has neither. They are in the proposals of
HarfBuzz's authors for the next Open Font Format (github.com/harfbuzz/boring-expansion-spec), each in a page of its own. -/
def notYet : List (String × String) := [("GLYF", "beyond-64k.md"), ("VARC", "VARC.md")]

/-- The outlines of a font at an instance. A font can have several kinds; its version says which one counts: 'OTTO' is
for `CFF ` and `CFF2` ("Organization of an OpenType Font"). -/
def Font.outlines (f : Font) (instance_ : Coordinates := #[]) : Read Outlines := do
  if let some (tag, page) := notYet.find? fun (tag, _) => f.tables.any (·.tableTag = .of tag) then
    unsupported s!"the table {tag} (boring-expansion-spec, {page})"
  let isCff := f.sfntVersion = (Tag.of "OTTO").code
  if !isCff then
    if let some glyphs ← f.glyphs? then
      return .trueType {
        glyphs, horizontal := ← f.horizontalMetrics, vertical? := ← f.verticalMetrics?
        variations? := ← f.glyphVariations?, instance_ }
  if ["CFF ", "CFF2"].any fun tag => f.tables.any (·.tableTag = .of tag) then
    unsupported "CFF outlines (Adobe #5176 and #5177, OpenType's CFF2)"
  if ["CBDT", "EBDT", "sbix", "SVG "].any fun tag => f.tables.any (·.tableTag = .of tag) then return .none (← f.numGlyphs)
  else throw "a font without outlines and bitmaps"

/-- What an outline depends on beside the font, the instance and the glyph: limits, for fonts that ask for more than anybody waits
for (spec 064, Annex G). -/
structure OutlineOptions where
  /-- How many points and components a glyph can have, those of its components among them. -/
  mostPoints : Nat := 1000000
  /-- How many glyphs can be inside of each other. "There is no minimum nesting depth that must be supported." -/
  mostNesting : Nat := 100

/-- The outline of a glyph. Nothing here fits it to a grid: neither its instructions nor ROUND_XY_TO_GRID do anything. -/
def Outlines.get (o : Outlines) (glyph : Nat) (options : OutlineOptions := {}) : Read (Outline Rat) := do
  match o with
  | .trueType s =>
    let (g, _) ← s.glyph options.mostNesting [] glyph options.mostPoints
    let origin := g.phantoms[0]!.1
    return g.outline.map fun x y => (x - origin, y)
  | .none numGlyphs => if glyph < numGlyphs then return {} else throw "no glyph with this number"

/-- The outline of a glyph at an instance. -/
def Font.outline (f : Font) (instance_ : Coordinates) (glyph : Nat) (options : OutlineOptions := {}) : Read (Outline Rat) := do
  (← f.outlines instance_).get glyph options

end Fonts
