import Fonts.Table.Head
import Fonts.Outline

/-!
# Glyph descriptions

`loca` says where the description of each glyph is in `glyf`. A description is a header, and then either contours
("Simple glyph description") or other glyphs to put together ("Composite glyph description").
-/

namespace Fonts

/-- The locations of the glyphs, short form: an offset is stored divided by 2. -/
record LocaShort (numGlyphs : Nat) in "loca" "Short format" where
  offsets : Offset16[numGlyphs + 1]

/-- The locations of the glyphs, long form. -/
record LocaLong (numGlyphs : Nat) in "loca" "Long format" where
  offsets : Offset32[numGlyphs + 1]

/-- The start of every description. Zero contours or more: a simple glyph; less than zero: a composite one. -/
record GlyphHeader in "glyf" "Glyph Header" where
  numberOfContours : int16
  xMin : int16
  yMin : int16
  xMax : int16
  yMax : int16

namespace TrueType

/-- A point as a simple glyph gives it, in font design units. -/
structure GlyphPoint where
  x : Int
  y : Int
  onCurve : Bool
deriving Repr, DecidableEq, Inhabited

/-- "Simple glyph description". -/
structure SimpleGlyph where
  /-- For each contour the index of its last point. -/
  endPtsOfContours : Array Nat
  instructions : Bytes
  points : Array GlyphPoint
  /-- OVERLAP_SIMPLE on the first flag. -/
  overlap : Bool
deriving Inhabited

/-- What the standard says a simple glyph is made of. How long its last three arrays are, only reading them tells. -/
def SimpleGlyph.layouts : List Layout := [{ page := "glyf", caption := "Simple Glyph table", name := "Simple", rows :=
  [("uint16", "endPtsOfContours[numberOfContours]"), ("uint16", "instructionLength"),
   ("uint8", "instructions[instructionLength]"), ("uint8", "flags[variable]"),
   ("uint8 or int16", "xCoordinates[variable]"), ("uint8 or int16", "yCoordinates[variable]")] }]

/-- Where a component goes ("argument1 and argument2"). -/
inductive Placement where
  /-- ARGS_ARE_XY_VALUES: an offset vector. -/
  | offset (x y : Int)
  /-- A point of the parent and a point of the component that come to the same place. -/
  | points (parent child : Nat)
deriving Repr, DecidableEq, Inhabited

/-- One component of a composite glyph. The matrix is in units of 1/16384. -/
structure Component where
  flags : Nat
  glyph : Nat
  placement : Placement
  xscale : Int := 0x4000
  scale01 : Int := 0
  scale10 : Int := 0
  yscale : Int := 0x4000
deriving Repr, Inhabited

namespace Component

/-- What the standard says a component is made of. Its flags say of what type the arguments are, and what follows. -/
def layouts : List Layout := [{ page := "glyf", caption := "Component Glyph record", name := "Component", rows :=
  [("uint16", "flags"), ("uint16", "glyphIndex"), ("uint8, int8, uint16 or int16", "argument1"),
   ("uint8, int8, uint16 or int16", "argument2"), ("[transform data]", "")] }]

/-- Whether a component has a flag. -/
def has (c : Component) (mask : Nat) : Bool := c.flags &&& mask ≠ 0

/-- ROUND_XY_TO_GRID -/
def roundXYToGrid (c : Component) : Bool := c.has 0x0004
/-- WE_HAVE_A_SCALE, WE_HAVE_AN_X_AND_Y_SCALE or WE_HAVE_A_TWO_BY_TWO -/
def hasTransform (c : Component) : Bool := c.has 0x00C8
/-- USE_MY_METRICS -/
def useMyMetrics (c : Component) : Bool := c.has 0x0200
/-- OVERLAP_COMPOUND -/
def overlapCompound (c : Component) : Bool := c.has 0x0400
/-- SCALED_COMPONENT_OFFSET -/
def scaledComponentOffset (c : Component) : Bool := c.has 0x0800
/-- UNSCALED_COMPONENT_OFFSET -/
def unscaledComponentOffset (c : Component) : Bool := c.has 0x1000

end Component

/-- "Composite glyph description". -/
structure CompositeGlyph where
  components : Array Component
  instructions : Bytes
deriving Inhabited

/-- What a description says. -/
inductive GlyphShape where
  | simple (g : SimpleGlyph)
  | composite (g : CompositeGlyph)
deriving Inhabited

/-- The description of a glyph. A glyph can have none: a space, which has the same offset in `loca` as the glyph after it. -/
structure GlyphDescription where
  header : GlyphHeader
  shape : GlyphShape

/-! ## Simple glyphs -/

/-- The flags of `n` points from an offset, and the offset after them. A flag can stand for up to 256 points. -/
def readFlags (b : Bytes) (n : Nat) (offset : Nat) : Read (Array Nat × Nat) := do
  let (flags, offset) ← go n #[] offset
  if flags.size = n then return (flags, offset) else throw "flags for more points than there are"
where
  -- each step has a flag for one point at least, so there are `n` after `n` steps
  go : Nat → Array Nat → Nat → Read (Array Nat × Nat)
    | 0, flags, offset => .ok (flags, offset)
    | fuel + 1, flags, offset =>
      if flags.size ≥ n then .ok (flags, offset)
      else do
        let flag ← b.u8 offset
        if flag &&& 0x08 ≠ 0 then  -- REPEAT_FLAG
          let more ← b.u8 (offset + 1)
          go fuel (more.repeat (·.push flag) (flags.push flag)) (offset + 2)
        else go fuel (flags.push flag) (offset + 1)

/-- One coordinate of every point, from the flags: `short` says that it has one byte, `same` that it is the one before
it, or that the byte is positive. -/
def readCoordinates (b : Bytes) (flags : Array Nat) (short same : Nat) (offset : Nat) : Read (Array Int × Nat) := do
  let mut coordinates := Array.emptyWithCapacity flags.size
  let mut value : Int := 0
  let mut offset := offset
  for flag in flags do
    if flag &&& short ≠ 0 then
      let d ← b.u8 offset
      value := if flag &&& same ≠ 0 then value + d else value - d
      offset := offset + 1
    else if flag &&& same = 0 then
      value := value + (← b.i16 offset)
      offset := offset + 2
    coordinates := coordinates.push value
  return (coordinates, offset)

/-- The simple glyph with a number of contours, from the offset after its header. -/
def readSimpleGlyph (b : Bytes) (numberOfContours offset : Nat) : Read SimpleGlyph := do
  let ends ← (← Elems.of uint16 b offset numberOfContours).toArray
  let mut numPoints := 0
  for last in ends do
    if last < numPoints then throw "a contour ends before it begins"
    numPoints := last + 1
  let offset := offset + 2 * numberOfContours
  let instructionLength ← b.u16 offset
  let instructions ← b.sub (offset + 2) instructionLength
  let (flags, offset) ← readFlags b numPoints (offset + 2 + instructionLength)
  let (xs, offset) ← readCoordinates b flags 0x02 0x10 offset
  let (ys, _) ← readCoordinates b flags 0x04 0x20 offset
  let mut points := Array.emptyWithCapacity numPoints
  for flag in flags, x in xs, y in ys do
    points := points.push { x, y, onCurve := flag &&& 0x01 ≠ 0 }
  return { endPtsOfContours := ends, instructions, points, overlap := flags[0]?.any (· &&& 0x40 ≠ 0) }

/-! ## Composite glyphs -/

/-- One component from an offset, and the offset after it. -/
def readComponent (b : Bytes) (offset : Nat) : Read (Component × Nat) := do
  let flags ← b.u16 offset
  let glyph ← b.u16 (offset + 2)
  let offset := offset + 4
  let words := flags &&& 0x0001 ≠ 0  -- ARG_1_AND_2_ARE_WORDS
  let placement ←
    if flags &&& 0x0002 ≠ 0 then  -- ARGS_ARE_XY_VALUES
      if words then pure (Placement.offset (← b.i16 offset) (← b.i16 (offset + 2)))
      else pure (Placement.offset (← b.i8 offset) (← b.i8 (offset + 1)))
    else if words then pure (Placement.points (← b.u16 offset) (← b.u16 (offset + 2)))
    else pure (Placement.points (← b.u8 offset) (← b.u8 (offset + 1)))
  let offset := offset + if words then 4 else 2
  let c : Component := { flags, glyph, placement }
  if flags &&& 0x0008 ≠ 0 then  -- WE_HAVE_A_SCALE
    let scale ← b.i16 offset
    return ({ c with xscale := scale, yscale := scale }, offset + 2)
  else if flags &&& 0x0040 ≠ 0 then  -- WE_HAVE_AN_X_AND_Y_SCALE
    return ({ c with xscale := ← b.i16 offset, yscale := ← b.i16 (offset + 2) }, offset + 4)
  else if flags &&& 0x0080 ≠ 0 then  -- WE_HAVE_A_TWO_BY_TWO
    return ({ c with
      xscale := ← b.i16 offset, scale01 := ← b.i16 (offset + 2)
      scale10 := ← b.i16 (offset + 4), yscale := ← b.i16 (offset + 6) }, offset + 8)
  else return (c, offset)

/-- The components from an offset, as long as MORE_COMPONENTS is set, and the offset after them. A component takes 6
bytes or more, so what comes after `b.size` of them is beyond the end. -/
def readComponents (b : Bytes) (offset : Nat) : Read (Array Component × Nat) := go b.size #[] offset
where
  go : Nat → Array Component → Nat → Read (Array Component × Nat)
    | 0, _, _ => Bytes.beyond
    | fuel + 1, components, offset => do
      let (c, offset) ← readComponent b offset
      if c.has 0x0020 then go fuel (components.push c) offset else return (components.push c, offset)

/-- The components from an offset, and the instructions after them, if the last component says that there are any (WE_HAVE_INSTRUCTIONS).
The prose says that they follow the last one when any of them has the flag; the pseudo-code tests the flags of the last one, as is done
here. -/
def readCompositeGlyph (b : Bytes) (offset : Nat) : Read CompositeGlyph := do
  let (components, offset) ← readComponents b offset
  if components.back?.any (·.has 0x0100) then
    let length ← b.u16 offset
    return { components, instructions := ← b.sub (offset + 2) length }
  else return { components, instructions := .empty }

/-- The glyph that some bytes describe; none for no bytes. -/
def readGlyph (b : Bytes) : Read (Option GlyphDescription) := do
  if b.size = 0 then return none
  let (header, offset) ← GlyphHeader.readThen b
  if header.numberOfContours ≥ 0 then
    if header.numberOfContours = 0 ∧ b.size ≤ offset + 1 then
      -- a glyph without contours can end after its header (`glyf#simple-glyph-description:1`)
      return some { header, shape := .simple { (default : SimpleGlyph) with endPtsOfContours := #[] } }
    return some { header, shape := .simple (← readSimpleGlyph b header.numberOfContours.toNat offset) }
  else return some { header, shape := .composite (← readCompositeGlyph b offset) }

/-! ## The tables -/

/-- `glyf` and what is needed to read it. -/
structure Glyphs where
  glyf : Bytes
  numGlyphs : Nat
  long : Bool
  offsets : Elems Nat
deriving Inhabited

/-- Where the description of a glyph is in `glyf`. -/
def Glyphs.location (g : Glyphs) (glyph : Nat) : Read (Nat × Nat) := do
  let first ← g.offsets.get glyph
  let last ← g.offsets.get (glyph + 1)
  if last < first then throw "the locations of glyphs are not in order"
  return if g.long then (first, last - first) else (2 * first, 2 * (last - first))

/-- The bytes of a glyph's description. -/
def Glyphs.bytes (g : Glyphs) (glyph : Nat) : Read Bytes := do
  let (offset, size) ← g.location glyph
  g.glyf.sub offset size

/-- The description of a glyph. -/
def Glyphs.get (g : Glyphs) (glyph : Nat) : Read (Option GlyphDescription) := do
  readGlyph (← g.bytes glyph)

end TrueType

/-- The TrueType outlines of a font, if it has any. -/
def Font.glyphs? (f : Font) : Read (Option TrueType.Glyphs) := do
  let some glyf ← f.table? (.of "glyf") | return none
  let loca ← f.table (.of "loca")
  let numGlyphs ← f.numGlyphs
  match (← f.head).indexToLocFormat with
  | 0 => return some ⟨glyf, numGlyphs, false, (← LocaShort.read numGlyphs loca).offsets⟩
  | 1 => return some ⟨glyf, numGlyphs, true, (← LocaLong.read numGlyphs loca).offsets⟩
  | _ => throw "an unknown format of loca"

end Fonts
