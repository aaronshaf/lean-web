import Pdf.Graphics.Content
import Pdf.Graphics.Device

/-!
# Marks with all that they need (ISO 32000-2, 11.6)

A soft mask and the cell of a pattern are content streams, too. Here each is read once, before anybody asks for the color of a point.
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- A look whose functions are read. One that is wrong says so to whoever asks it for a number: many are for devices with ink only. -/
structure LayerLook extends Look where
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

/-- A mark whose masks, patterns and functions are read. -/
inductive Layer where
  | object (shape : Shape) (source : Source) (look : LayerLook) (mask : Option Masking)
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

namespace Layer

def wrong : Stop := .wrong ⟨0, .softMask⟩

/-- The space of a pattern's cells on the device (table 74): cells of the types 1 and 3 are a whole number of pixels from each other, for
which the steps and with them the cells become larger or smaller by less than a pixel (0xd6697dde, 0xe832b286, 0x917128ad), and those of type
2 stay as they are (0x4a657816). Steps that would come to nothing stay as well. -/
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
def cellMarks (context : Context) (depth : Nat) (cell : TilingPattern) (first : GraphicsState) (color : Option (ColorSpace × List Rat))
    : Except Stop (List Mark) :=
  let matrix := cellMatrix cell first
  let state := { first.forGroup with matrix, clip := [(.nonzero, cell.box.path matrix)] }
  let state := match color with
    | some (space, values) => { state with stroking := { space, values }, nonstroking := { space, values } }
    | none => state
  Machine.runStream { context with resources := cell.resources, first := state } depth state color.isSome cell.content

/-- The group of a soft mask: a form with a group, in the space that was there when the mask was set (11.6.5.1, 0x7613daee). -/
def maskGroup (context : Context) (depth : Nat) (mask : SoftMask) : Except Stop (Bool × Bool × Option ColorSpace × List Mark) := do
  let some own := Gen.SoftMask.get context.place mask.entries Gen.SoftMask.G | throw wrong
  let .stream entries data := context.place.follow own | throw wrong
  let machine ← Machine.paintForm context depth { state := { context.atPage with matrix := mask.matrix, clip := [] } } entries data
  match machine.marks with
  | [.group isIsolated isKnockout space marks _] => return (isIsolated, isKnockout, space, marks)
  | _ => throw wrong

mutual

/-- Read what a mark needs. -/
def ofMark (context : Context) : (depth : Nat) → Mark → Except Stop Layer
  | 0, _ => .error (.limit "content streams in each other")
  | depth + 1, .object shape paint look => do
    let source ← match paint with
      | .color space values => pure (.color space values)
      | .own => pure .own
      | .shading shading matrix intent blackPoint => pure (.shading shading matrix intent blackPoint)
      | .tiling cell first color => do
        let layers ← ofMarks context depth (← cellMarks context context.limits.depth cell first color)
        pure (.tiling cell (cellMatrix cell first) layers)
    return .object shape source (look.read context.place context.limits) (← maskOf context depth look)
  | depth + 1, .group isIsolated isKnockout space marks look => do
    return .group isIsolated isKnockout space (← ofMarks context depth marks) (look.read context.place context.limits)
      (← maskOf context depth look)
  | _ + 1, .part .. => .error wrong

def ofMarks (context : Context) : (depth : Nat) → List Mark → Except Stop (List Layer)
  | 0, _ => .error (.limit "content streams in each other")
  | _ + 1, [] => .ok []
  | depth + 1, .part _ isVisible marks :: rest => do
    let own ← if isVisible then ofMarks context depth marks else pure []
    return own ++ (← ofMarks context depth rest)
  | depth + 1, mark :: rest => do return (← ofMark context depth mark) :: (← ofMarks context depth rest)

/-- The soft mask of a look, if it has one (table 142, 0xba0bbf32 in 11.6.5.1). A group for its light has to say its space itself (table
145, 0x0237e84a). -/
def maskOf (context : Context) : (depth : Nat) → Look → Except Stop (Option Masking)
  | 0, _ => .error (.limit "content streams in each other")
  | depth + 1, look => do
    let some mask := look.softMask | return none
    let get := Gen.SoftMask.get context.place mask.entries
    let (isIsolated, isKnockout, space, marks) ← maskGroup context context.limits.depth mask
    let transfer ← match get Gen.SoftMask.TR with
      | none | some (.name _) => pure none
      | some own => (Function.read context.place own context.limits).map some
    if transfer.any fun function => function.domain.length ≠ 1 || function.outputs? != some 1 then throw wrong
    let kind ← match get Gen.SoftMask.S, space with
      | some (.name "Alpha"), _ => pure .alpha
      | some (.name "Luminosity"), some space =>
        let color := ((get Gen.SoftMask.BC).bind (Function.numbers? context.place)).getD space.initial
        if color.length = space.size then pure (.luminosity (space.nearest color)) else throw wrong
      | _, _ => throw wrong
    return some (.mk kind space isIsolated isKnockout (← ofMarks context depth marks) transfer)

end

end Layer

end Pdf
