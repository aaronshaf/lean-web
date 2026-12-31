import Pdf.Graphics.Content
import Pdf.Graphics.Device
import Pdf.Graphics.Region

/-!
# Marks with all that they need (ISO 32000-2, 11.6)

A soft mask and the cell of a pattern are content streams, too. Here each is read once, before anybody asks for the color of a point.
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- A look whose functions are read. One that is wrong says so to whoever asks it for a number: many are for devices with ink only. -/
structure LayerLook extends Look where
  /-- The paths of its clip. -/
  regions : List Region := clip.map fun (rule, path) => .ofClip rule path
  blackTone : Option Tone := none
  undercolorTone : Option Tone := none
  /-- One for all components, or one for each. -/
  transferTones : Option (List Tone) := none

/-- A function that a value of the graphics state is. A name is `Identity` (table 57, 0xa41b90b8). -/
def Look.toneOf (place : Place) (limits : Limits) (object : Object) : Tone :=
  match place.follow object with
  | .name _ => Except.ok
  | own => match Function.read place own limits with
    | .ok function => function.single
    | .error stop => fun _ => .error (.wrong stop)

def Look.read (look : Look) (place : Place) (limits : Limits) : LayerLook :=
  { toLook := look, blackTone := look.blackGeneration.map (toneOf place limits)
    undercolorTone := look.undercolorRemoval.map (toneOf place limits)
    transferTones := look.transfer.map fun object => match place.follow object with
      | .array items => items.map (toneOf place limits)
      | own => [toneOf place limits own] }

mutual

/-- A mark whose masks, patterns and functions are read, and whose curves are cut. -/
inductive Layer where
  | object (shape : Placed) (source : Source) (look : LayerLook) (mask : Option Masking)
  | group (isIsolated isKnockout : Bool) (space : Option ColorSpace) (layers : List Layer) (look : LayerLook) (mask : Option Masking)

/-- Where the color of an object comes from (11.6.2, 0xc74b5723). -/
inductive Source where
  | color (space : ColorSpace) (values : List Rat)
  /-- The cell at the origin of its pattern space, in the space of the device. -/
  | tiling (cell : TilingPattern) (matrix : Transform) (layers : List Layer)
  | shading (shading : Shading) (matrix : Transform) (intent : Intent) (blackPoint : String)
  /-- From the image or the shading itself. -/
  | own

/-- A soft mask (11.6.5.1; table 142: 0xd8b9c116, 0xa94d271f, 0xef7ac079, 0x1a73d955, 0x48708c42, 0x0da0e292, 0x16dda665): a group, the
space that its colors are mixed in, and the function at the end. -/
inductive Masking where
  | mk (kind : MaskKind) (space : Option ColorSpace) (isIsolated isKnockout : Bool) (layers : List Layer) (transfer : Option Function)

end

/-- How much of a stroke is adjusted (10.7.5: 0x8a74c705, 0xb4478d60, 0x39a52f62, 0x725cbac1): with it a line is as wide as the nearest
whole number of pixels, and never less than one. Its place on the grid of pixels is left to whoever draws (`docs/open-points.md`). -/
def Look.adjusted (look : Look) (pen : Pen) (matrix : Transform) : Pen :=
  if !look.adjustsStrokes then pen
  else
    let area := matrix.a * matrix.d - matrix.b * matrix.c
    let scale := Function.root (if area < 0 then -area else area)
    if scale = 0 then pen else { pen with width := max 1 (pen.width * scale + 1 / 2).floor / scale }

/-- A shape with what asking it takes. -/
def Shape.placed (look : Look) : Shape → Placed
  | .fill rule path => .fill (.ofFill rule path)
  | .stroke pen matrix path => .stroke (Stroked.of? (look.adjusted pen matrix) matrix path)
  | .image own matrix => .image own matrix
  | .stencil own matrix => .stencil own matrix
  | .shading own matrix => .shading own matrix

namespace Layer


def wrong : Stop := .wrong ⟨0, .softMask⟩

/-- The space of a pattern's cells on the device (table 74): cells of the types 1 and 3 are a whole number of pixels from each other, for
which the steps and with them the cells become larger or smaller by less than a pixel (0xd6697dde, 0xe832b286, 0x917128ad), and those of
type 2 stay as they are (0x4a657816). Steps that would come to nothing stay as well. -/
def cellMatrix (cell : TilingPattern) (first : GraphicsState) : Transform :=
  let matrix := Matrix.concatenated cell.matrix first.matrix
  if cell.tilingType = 2 then matrix
  else
    let whole (x : Rat) : Rat := (x + 1 / 2).floor
    let own : Transform := { matrix with a := whole (matrix.a * cell.xStep) / cell.xStep, b := whole (matrix.b * cell.xStep) / cell.xStep
                                         c := whole (matrix.c * cell.yStep) / cell.yStep, d := whole (matrix.d * cell.yStep) / cell.yStep }
    if (Matrix.inverse? own).isSome then own else matrix

/-- The marks of the cell of a pattern (8.7.3.1, 0xabe2651c; 11.6.7: 0x32423eaa, 0xfe3ed464, 0xd74c49c2, 0x4cfa0318; 8.7.3.3, 0xd05441dc):
its content with the state that its parent stream began with, clipped to its box. One without colors of its own gets the one that came with
it. -/
def cellMarks (context : Context) (depth budget : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) : Except Stop (List Mark × Nat) :=
  let matrix := cellMatrix cell first
  let state := { first.forGroup with matrix, clip := [(.nonzero, cell.box.path matrix)] }
  let state := match color with
    | some (space, values) => { state with stroking := { space, values }, nonstroking := { space, values } }
    | none => state
  Machine.runStream { context with resources := cell.resources, first := state } depth budget state color.isSome cell.content

/-- The group of a soft mask: a form with a group, in the space that was there when the mask was set (11.6.5.1, 0x7613daee). -/
def maskGroup (context : Context) (depth budget : Nat) (mask : SoftMask)
    : Except Stop ((Bool × Bool × Option ColorSpace × List Mark) × Nat) := do
  let some own := Gen.SoftMask.get context.place mask.entries Gen.SoftMask.G | throw wrong
  let .stream entries data := context.place.follow own | throw wrong
  let (machine, left) ← Machine.paintForm context depth budget { state := { context.atPage with matrix := mask.matrix, clip := [] } }
      entries data
  match machine.marks with
  | [.group isIsolated isKnockout space marks _] => return ((isIsolated, isKnockout, space, marks), left)
  | _ => throw wrong

/-- What a soft mask is beside its group: which part of that counts, and the function at the end (table 142, 0xba0bbf32 in 11.6.5.1). A
group for its light has to say its space itself (table 145, 0x0237e84a). -/
def maskKind (context : Context) (mask : SoftMask) (space : Option ColorSpace) : Except Stop (MaskKind × Option Function) := do
  let get := Gen.SoftMask.get context.place mask.entries
  let transfer ← match get Gen.SoftMask.TR with
    | none | some (.name _) => pure none
    | some own => (Function.read context.place own context.limits).map some
  if transfer.any fun function => function.domain.length ≠ 1 || function.outputs? != some 1 then throw wrong
  match get Gen.SoftMask.S, space with
  | some (.name "Alpha"), _ => return (.alpha, transfer)
  | some (.name "Luminosity"), some space =>
    let color := ((get Gen.SoftMask.BC).bind (Function.numbers? context.place)).getD space.initial
    if color.length = space.size then return (.luminosity (space.nearest color), transfer) else throw wrong
  | _, _ => throw wrong

mutual

/-- Read what some marks need, and put their layers on those before them, the last first. `depth` says how many cells of patterns and soft
masks can be in each other: each of these is a content stream, and the marks that are there already are only gone through. -/
def onto (context : Context) (depth budget : Nat) (before : List Layer) : List Mark → Except Stop (List Layer × Nat)
  | [] => .ok (before, budget)
  | .part _ isVisible marks :: rest => do
    let (before, budget) ← if isVisible then onto context depth budget before marks else pure (before, budget)
    onto context depth budget before rest
  | .object shape paint look :: rest => do
    let (source, budget) ← sourceOf context depth budget paint
    let (mask, budget) ← maskOf context depth budget look
    onto context depth budget (.object (shape.placed look) source (look.read context.place context.limits) mask :: before) rest
  | .group isIsolated isKnockout space marks look :: rest => do
    let (layers, budget) ← onto context depth budget [] marks
    let (mask, budget) ← maskOf context depth budget look
    onto context depth budget
      (.group isIsolated isKnockout space layers.reverse (look.read context.place context.limits) mask :: before) rest
termination_by marks => (depth, sizeOf marks)

/-- Where a color comes from. The cell of a pattern is a content stream of its own. -/
def sourceOf (context : Context) : (depth budget : Nat) → Paint → Except Stop (Source × Nat)
  | _, budget, .color space values => .ok (.color space values, budget)
  | _, budget, .own => .ok (.own, budget)
  | _, budget, .shading shading matrix intent blackPoint => .ok (.shading shading matrix intent blackPoint, budget)
  | 0, _, .tiling .. => .error (.limit "content streams in each other")
  | depth + 1, budget, .tiling cell first color => do
    let (marks, budget) ← cellMarks context context.limits.depth budget cell first color
    let (layers, budget) ← onto context depth budget [] marks
    return (.tiling cell (cellMatrix cell first) layers.reverse, budget)
termination_by depth _ _ => (depth, 0)

/-- The soft mask of a look, if it has one. -/
def maskOf (context : Context) : (depth budget : Nat) → Look → Except Stop (Option Masking × Nat)
  | 0, budget, look => if look.softMask.isSome then .error (.limit "content streams in each other") else .ok (none, budget)
  | depth + 1, budget, look => do
    let some mask := look.softMask | return (none, budget)
    let ((isIsolated, isKnockout, space, marks), budget) ← maskGroup context context.limits.depth budget mask
    let (kind, transfer) ← maskKind context mask space
    let (layers, budget) ← onto context depth budget [] marks
    return (some (.mk kind space isIsolated isKnockout layers.reverse transfer), budget)
termination_by depth _ _ => (depth, 0)

end

/-- The layers of some marks, and how many operators remain in the budget of their page. -/
def ofMarks (context : Context) (depth budget : Nat) (marks : List Mark) : Except Stop (List Layer × Nat) :=
  (onto context depth budget [] marks).map fun (layers, left) => (layers.reverse, left)

end Layer

end Pdf
